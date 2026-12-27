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
  , prime
  , timed
  , promote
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
import Debug.Trace (traceEvent)
import GHC.Exts (lazy)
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

-- The benchmark reads these markers and GC boundaries on the same RTS
-- clock. Delay demand until the first marker and share the forced result.
{-# NOINLINE timed #-}
timed :: String -> SlotNo -> a -> a
timed label (SlotNo slot) x =
  traceEvent ("cc begin " ++ name) (result `seq` traceEvent ("cc end " ++ name) result)
 where
  result = lazy x
  name = label ++ " " ++ show slot

-- Only a complete prefix for the immediate successor can cross a boundary.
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

-- Bootstrap and recovery must use the actual branch's active distribution.
-- Empty transitional states need no digest until the ledger can elect a pool.
prime :: forall era. ShelleyBasedEra era => Word32 -> NewEpochState era -> Maybe Cache
prime magic state
  | magic `notElem` [20261224, 20261227] = Nothing
  | typeRep (Proxy @era) /= typeRep (Proxy @ConwayEra) = Nothing
  | otherwise = activeCache state

activeCache :: NewEpochState era -> Maybe Cache
activeCache state = do
  let pd = nesPd state
      add acc (KeyHash k) p =
        C.addPool acc (hashToBytes k, unCompactCoin (individualTotalPoolStake p))
  digest <- C.finishPools (total pd) (Map.foldlWithKey' add C.startPools (unPoolDistr pd))
  Just $! Cache (nesEL state) digest (Pending C.startPools)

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
  -- The two component controls have separate private genesis configurations.
  -- They retain header width and the same parent computation.
  useStake = magic /= 20261226
  zero = BS.replicate 32 0
  measure part = timed (role ++ "." ++ part) sn
  current@(EpochNo epoch) = nesEL state
  txs = map (packByteString . Core.txIdTx) (toList (body ^. Core.txSeqBlockBodyL))
  tx
    | magic == 20261227 = zero
    | otherwise = measure "tx" (Pair.transactionRoot txs)
  cache = case cached of
    Just c@(Cache e _ _) | e == current -> measure "hit" c
    _ -> measure "miss" (fromMaybe (error "inconsistent active stake") (activeCache state))
  stake
    | useStake = case cache of Cache _ d _ -> d
    | otherwise = zero
  digest =
    tx `seq` stake `seq`
      measure "combine" (Pair.combine (C.Context (fromIntegral magic) slot epoch) tx stake)
  root = fromMaybe (error "BLAKE2b-256 digest width") (hashFromBytes digest)
