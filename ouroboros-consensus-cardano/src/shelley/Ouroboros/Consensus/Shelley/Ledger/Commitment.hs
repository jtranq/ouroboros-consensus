{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Private Conway network only. A header cannot opt out of the rule by
-- advertising a different protocol version or omitting the last field.
module Ouroboros.Consensus.Shelley.Ledger.Commitment
  ( Root
  , derive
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
import Cardano.Ledger.Shelley.LedgerState (NewEpochState (nesEL, nesPd))
import Cardano.Ledger.State (IndividualPoolStake (..), PoolDistr (..))
import Cardano.Protocol.Praos.BlockHeader (CommitmentRoot)
import Cardano.Slotting.Slot (EpochNo (..), SlotNo (..))
import Data.Foldable (toList)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Data.MemPack (packByteString)
import Data.Proxy (Proxy (..))
import Data.Typeable (typeRep)
import Data.Word (Word32)
import Lens.Micro ((^.))
import Ouroboros.Consensus.Shelley.Eras (ShelleyBasedEra)

type Root = Hash HASH CommitmentRoot

-- The cache belongs to this ledger version. The transition code invalidates
-- it at epoch boundaries and the snapshot decoder always starts cold.
derive ::
  forall era.
  ShelleyBasedEra era =>
  Word32 ->
  SlotNo ->
  NewEpochState era ->
  Core.BlockBody era ->
  Maybe C.Digest ->
  (Maybe Root, Maybe C.Digest)
derive magic (SlotNo slot) state body cached
  | magic /= 20261224 || typeRep (Proxy @era) /= typeRep (Proxy @ConwayEra) = (Nothing, Nothing)
  | otherwise = (Just root, Just stake)
 where
  EpochNo epoch = nesEL state
  txs = map (packByteString . Core.txIdTx) (toList (body ^. Core.txSeqBlockBodyL))
  tx = Pair.txRoot (Pair.transactions txs)
  stake = fromMaybe (distribution epoch (nesPd state)) cached
  digest = Pair.combine (C.Context (fromIntegral magic) slot epoch) tx stake
  root = fromMaybe (error "BLAKE2b-256 digest width") (hashFromBytes digest)
  distribution e pd =
    let total = fromInteger $ unCoin $ unNonZero $ pdTotalActiveStake pd
        pools =
          [ (hashToBytes k, unCompactCoin $ individualTotalPoolStake p)
          | (KeyHash k, p) <- Map.toAscList (unPoolDistr pd)
          ]
     in Pair.stakeRoot (Pair.stake e (total, pools))
