{-# LANGUAGE DataKinds #-}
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
  , promote
  ) where

import Cardano.Crypto.Hash (Hash, hashFromBytes, hashToBytes, hashToBytesShort)
import Cardano.Ledger.BaseTypes.NonZero (unNonZero)
import Cardano.Ledger.Coin (unCoin, unCompactCoin)
import qualified Cardano.Ledger.Commitment as C
import qualified Cardano.Ledger.Commitment.Pair as Pair
import Cardano.Ledger.Conway (ConwayEra)
import qualified Cardano.Ledger.Core as Core
import Cardano.Ledger.Hashes (HASH, extractHash)
import Cardano.Ledger.Keys (KeyHash (..), KeyRole (StakePool))
import Cardano.Ledger.Shelley.LedgerState
  ( EpochState (esSnapshots)
  , NewEpochState (nesEL, nesEs, nesPd)
  )
import Cardano.Ledger.State
  ( IndividualPoolStake (..)
  , PoolDistr (..)
  , SnapShots (ssStakeMarkPoolDistr)
  )
import Cardano.Ledger.TxIn (TxId (..))
import Cardano.Protocol.Praos.BlockHeader (CommitmentRoot)
import Cardano.Slotting.Slot (EpochNo (..), SlotNo (..))
import Data.Foldable (toList)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Data.Proxy (Proxy (..))
import Data.Typeable (typeRep)
import Data.Word (Word32, Word64)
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

-- Only a complete prefix for the immediate successor can cross a boundary.
promote :: EpochNo -> EpochNo -> Maybe Cache -> Maybe Cache
promote previous current (Just (Cache source _ (Ready digest)))
  | source == previous, current > previous, current == succ previous =
      Just $! Cache current digest (Pending C.startPools)
promote _ _ _ = Nothing

total :: PoolDistr -> Word64
total = fromInteger . unCoin . unNonZero . pdTotalActiveStake

-- A pool ID is already a ledger hash. Keep it compact through the
-- accumulator instead of unpacking it and immediately copying it back.
addWeight :: C.PoolAccumulator -> KeyHash StakePool -> IndividualPoolStake -> C.PoolAccumulator
addWeight acc (KeyHash k) p =
  C.addPoolShort acc (hashToBytesShort k) (unCompactCoin (individualTotalPoolStake p))

-- Conway NEWEPOCH assigns the outgoing mark distribution to nesPd. Spend
-- a bounded amount of work after validation, never during speculative ticks.
prepare :: NewEpochState era -> Maybe Cache -> Maybe Cache
prepare state (Just (Cache epoch active (Pending acc)))
  | epoch == nesEL state = Just $! Cache epoch active step
 where
  pd = ssStakeMarkPoolDistr (esSnapshots (nesEs state))
  pools = unPoolDistr pd
  start = fromIntegral (C.poolCount acc)
  budget = 16
  batch = Map.take budget (Map.drop start pools)
  prefix = Map.foldlWithKey' addWeight acc batch
  done = start + budget >= Map.size pools
  step
    -- A zero active stake uses a nonzero denominator in the ledger.
    -- Never reject a valid current block because a future root is unavailable.
    | done = maybe Unavailable Ready (C.finishPools (total pd) prefix)
    | otherwise = Pending prefix
prepare _ cached = cached

-- Bootstrap and recovery must use the actual branch's active distribution.
-- Empty transitional states need no digest until the ledger can elect a pool.
prime :: forall era. ShelleyBasedEra era => Word32 -> NewEpochState era -> Maybe Cache
prime magic state
  | magic /= 20261224 = Nothing
  | typeRep (Proxy @era) /= typeRep (Proxy @ConwayEra) = Nothing
  | otherwise = activeCache state

activeCache :: NewEpochState era -> Maybe Cache
activeCache state = do
  let pd = nesPd state
  digest <- C.finishPools (total pd) (Map.foldlWithKey' addWeight C.startPools (unPoolDistr pd))
  Just $! Cache (nesEL state) digest (Pending C.startPools)

derive ::
  forall era.
  ShelleyBasedEra era =>
  Word32 ->
  SlotNo ->
  NewEpochState era ->
  Core.BlockBody era ->
  Maybe Cache ->
  (Maybe Root, Maybe Cache)
derive magic (SlotNo slot) state body cached
  | magic /= 20261224 = (Nothing, Nothing)
  | typeRep (Proxy @era) /= typeRep (Proxy @ConwayEra) = (Nothing, Nothing)
  | otherwise = (Just root, Just cache)
 where
  current@(EpochNo epoch) = nesEL state
  txs = map (hashToBytes . extractHash . unTxId . Core.txIdTx) (toList (body ^. Core.txSeqBlockBodyL))
  tx = Pair.transactionRoot txs
  cache = case cached of
    Just c@(Cache e _ _) | e == current -> c
    _ -> fromMaybe (error "inconsistent active stake") (activeCache state)
  Cache _ stake _ = cache
  digest = Pair.combine (C.Context (fromIntegral magic) slot epoch) tx stake
  root = fromMaybe (error "BLAKE2b-256 digest width") (hashFromBytes digest)
