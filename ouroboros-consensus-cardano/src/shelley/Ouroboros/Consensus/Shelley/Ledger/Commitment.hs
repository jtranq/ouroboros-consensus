{-# LANGUAGE CPP #-}
{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Private Conway networks only. A producer cannot select the rule in a header.
module Ouroboros.Consensus.Shelley.Ledger.Commitment
  ( Cache
  , Root
  , derive
  , prepare
  , promote
  , timed
  ) where

import Cardano.Crypto.Hash (Hash, hashFromBytes, hashToBytes)
import Cardano.Ledger.BaseTypes.NonZero (unNonZero)
import Cardano.Ledger.Coin (unCoin, unCompactCoin)
import qualified Cardano.Ledger.Commitment as C
import qualified Cardano.Ledger.Commitment.Pair as Pair
import Cardano.Ledger.Conway (ConwayEra)
import qualified Cardano.Ledger.Core as Core
import Cardano.Ledger.Hashes (HASH)
import Cardano.Ledger.Keys (KeyHash (..))
import Cardano.Ledger.Shelley.LedgerState
  ( EpochState (esSnapshots)
  , NewEpochState (nesEL, nesEs, nesPd)
  )
import Cardano.Ledger.State
  ( IndividualPoolStake (..)
  , PoolDistr (..)
  , SnapShots (ssStakeMarkPoolDistr)
  )
import Cardano.Protocol.Praos.BlockHeader (CommitmentRoot)
import Cardano.Slotting.Slot (EpochNo (..), SlotNo (..))
import qualified Data.ByteString as BS
import Data.Foldable (foldl', toList)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Data.MemPack (packByteString)
import Data.Proxy (Proxy (..))
import Data.Typeable (typeRep)
import Data.Word (Word32, Word64)
#ifdef COMMITMENT_TRACE
import Debug.Trace (traceEvent)
import GHC.Exts (lazy)
#endif
import GHC.Generics (Generic)
import Lens.Micro ((^.))
import NoThunks.Class (NoThunks)
import Ouroboros.Consensus.Shelley.Eras (ShelleyBasedEra)

type Root = Hash HASH CommitmentRoot

-- No map or ledger thunk survives inside a cache. Each applied block owns
-- its own prefix, so restoring an ancestor also restores its exact progress.
data Cache = Cache !EpochNo !C.Digest !Preparation
  deriving (Show, Generic, NoThunks)

data Preparation = Pending !C.PoolAccumulator | Ready !C.Digest | Unavailable
  deriving (Show, Generic, NoThunks)

-- The clock is supplied by the RTS eventlog. Disable these events in the
-- acceptance build to keep event formatting outside the timed path.
timed :: String -> SlotNo -> a -> a
#ifdef COMMITMENT_TRACE
{-# NOINLINE timed #-}
timed label (SlotNo slot) x =
  traceEvent ("cc begin " ++ name) (result `seq` traceEvent ("cc end " ++ name) result)
 where
  -- Suppress demand analysis that could evaluate the argument before the
  -- first marker. Both markers use the same shared result.
  result = lazy x
  name = label ++ " " ++ show slot
#else
{-# INLINE timed #-}
timed _ _ x = x
#endif

-- A forecast, skipped transition or cold snapshot cannot supply this root.
promote :: EpochNo -> EpochNo -> Maybe Cache -> Maybe Cache
promote previous current (Just (Cache source _ (Ready digest)))
  | source == previous, current > previous, current == succ previous =
      Just $! Cache current digest (Pending C.startPools)
promote _ _ _ = Nothing

total :: PoolDistr -> Word64
total = fromInteger . unCoin . unNonZero . pdTotalActiveStake

-- Conway NEWEPOCH assigns the outgoing mark distribution to nesPd. Spend
-- a bounded amount of work after validation, never during speculative ticks.
prepare :: SlotNo -> NewEpochState era -> Maybe Cache -> Maybe Cache
prepare sn state (Just (Cache epoch active (Pending acc)))
  | epoch == nesEL state = Just $! timed label sn (Cache epoch active step)
 where
  pd = ssStakeMarkPoolDistr (esSnapshots (nesEs state))
  pools = unPoolDistr pd
  start = fromIntegral (C.poolCount acc)
  budget = 16
  batch = Map.take budget (Map.drop start pools)
  prefix = foldl' C.addPool acc
    [ (hashToBytes k, unCompactCoin (individualTotalPoolStake p))
    | (KeyHash k, p) <- Map.toAscList batch
    ]
  done = start + budget >= Map.size pools
  label = if done then "prepare.complete" else "prepare.partial"
  step
    -- A zero active stake uses a nonzero denominator in the ledger.
    -- Never reject a valid current block because a future root is unavailable.
    | done = maybe Unavailable Ready (C.finishPools (total pd) prefix)
    | otherwise = Pending prefix
prepare _ _ cached = cached

derive ::
  forall era.
  ShelleyBasedEra era =>
  String ->
  Word32 ->
  SlotNo ->
  NewEpochState era ->
  Core.BlockBody era ->
  Maybe Cache ->
  (Maybe Root, Maybe Cache)
derive role magic sn@(SlotNo slot) state body cached
  | magic `notElem` [20261224, 20261226, 20261227] = (Nothing, Nothing)
  | typeRep (Proxy @era) /= typeRep (Proxy @ConwayEra) = (Nothing, Nothing)
  | otherwise = (Just root, if useStake then Just cache else Nothing)
 where
  -- Single-subtree controls bind the same context and header width. A
  -- missing subtree has a fixed zero digest only on its experimental network.
  useStake = magic /= 20261226
  zero = BS.replicate 32 0
  current@(EpochNo epoch) = nesEL state
  measure part = timed (role ++ "." ++ part) sn
  txs = map (packByteString . Core.txIdTx) (toList (body ^. Core.txSeqBlockBodyL))
  tx
    | magic == 20261227 = zero
    | otherwise = measure "tx" (Pair.transactionRoot txs)
  cache = case cached of
    Just c@(Cache e _ _) | e == current -> measure "hit" c
    _ -> measure "miss" (Cache current (distribution (nesPd state)) (Pending C.startPools))
  stake
    | useStake = case cache of Cache _ d _ -> d
    | otherwise = zero
  digest =
    tx `seq` stake `seq`
      measure "combine" (Pair.combine (C.Context (fromIntegral magic) slot epoch) tx stake)
  root = fromMaybe (error "BLAKE2b-256 digest width") (hashFromBytes digest)
  distribution pd =
    C.poolRoot (total pd)
      [ (hashToBytes k, unCompactCoin (individualTotalPoolStake p))
      | (KeyHash k, p) <- Map.toAscList (unPoolDistr pd)
      ]
