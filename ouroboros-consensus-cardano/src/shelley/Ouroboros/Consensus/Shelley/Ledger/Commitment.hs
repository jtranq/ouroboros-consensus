{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Private Conway and Dijkstra networks only. A producer cannot select the rule in a header.
module Ouroboros.Consensus.Shelley.Ledger.Commitment
  ( Cache
  , Root
  , derive
  , prepare
  , prime
  , resumedPools
  , promote
  ) where

import Cardano.Crypto.Hash (Hash, hashFromBytes, hashToBytes, hashToBytesShort)
import Cardano.Ledger.BaseTypes.NonZero (unNonZero)
import Cardano.Ledger.Coin (unCoin, unCompactCoin)
import qualified Cardano.Ledger.Commitment as C
import qualified Cardano.Ledger.Commitment.Pair as Pair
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
import Ouroboros.Consensus.Shelley.Eras (ConwayEra, DijkstraEra, ShelleyBasedEra)

type Root = Hash HASH CommitmentRoot

-- No map or ledger thunk survives inside a cache. Each applied block owns
-- its own prefix, so restoring an ancestor also restores its exact progress.
data Cache
  = Cache !EpochNo !C.Digest !Preparation
  | Completing !EpochNo !C.PoolAccumulator
  deriving (Show, Generic, NoThunks)

data Preparation = Pending !C.PoolAccumulator | Ready !C.Digest | Unavailable
  deriving (Show, Generic, NoThunks)

-- Conway rotates this branch's mark into the successor's active distribution.
-- Carry only the accumulator through speculative ticks. A suffix is folded
-- only if a block actually needs the new root.
promote :: EpochNo -> EpochNo -> Maybe Cache -> Maybe Cache
promote previous current (Just (Cache source _ preparation))
  | source == previous, current > previous, current == succ previous =
      case preparation of
        Ready digest -> Just $! Cache current digest (Pending C.startPools)
        Pending acc | C.poolCount acc > 0 -> Just $! Completing current acc
        _ -> Nothing
promote _ _ _ = Nothing

-- | Number of leaves available for completion in a ticked state.
resumedPools :: Cache -> Word64
resumedPools (Completing _ acc) = C.poolCount acc
resumedPools _ = 0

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
    -- Never reject a valid current block because a future root is unavailable.
    | done = maybe Unavailable Ready (C.finishLedgerPools (total pd) prefix)
    | otherwise = Pending prefix
prepare _ cached = cached

-- The private fork activates in Conway. Its successor inherits v1 with
-- top-level transaction IDs. No header field selects the format.
enabled :: forall era. ShelleyBasedEra era => Word32 -> Proxy era -> Bool
enabled magic era =
  magic == 20261224
    && (typeRep era == typeRep (Proxy @ConwayEra) || typeRep era == typeRep (Proxy @DijkstraEra))

-- Bootstrap and recovery must use the actual branch's active distribution.
-- An empty map has its own digest even when no pool can lead.
prime :: forall era. ShelleyBasedEra era => Word32 -> NewEpochState era -> Maybe Cache
prime magic state
  | not (enabled magic (Proxy @era)) = Nothing
  | otherwise = activeCache state

activeCache :: NewEpochState era -> Maybe Cache
activeCache state = do
  digest <- finishActive C.startPools (nesPd state)
  Just $! Cache (nesEL state) digest (Pending C.startPools)

finishActive :: C.PoolAccumulator -> PoolDistr -> Maybe C.Digest
finishActive acc pd
  | count > fromIntegral (Map.size pools) = Nothing
  | otherwise = C.finishLedgerPools (total pd) (Map.foldlWithKey' addWeight acc remaining)
 where
  pools = unPoolDistr pd
  count = C.poolCount acc
  remaining = Map.drop (fromIntegral count) pools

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
  | not (enabled magic (Proxy @era)) = (Nothing, Nothing)
  | otherwise = (Just root, Just cache)
 where
  current@(EpochNo epoch) = nesEL state
  txs = map (hashToBytes . extractHash . unTxId . Core.txIdTx) (toList (body ^. Core.txSeqBlockBodyL))
  tx = Pair.transactionRoot txs
  activate d = (d, Cache current d (Pending C.startPools))
  cold = fromMaybe (error "inconsistent active stake") (finishActive C.startPools (nesPd state))
  (stake, cache) = case cached of
    Just c@(Cache e d _) | e == current -> (d, c)
    Just (Completing e acc) | e == current ->
      activate (fromMaybe cold (finishActive acc (nesPd state)))
    _ -> activate cold
  digest = Pair.combine (C.Context (fromIntegral magic) slot epoch) tx stake
  root = fromMaybe (error "BLAKE2b-256 digest width") (hashFromBytes digest)
