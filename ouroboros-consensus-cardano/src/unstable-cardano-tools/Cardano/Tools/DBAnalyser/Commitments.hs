{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Off-chain measurements only. This code never participates in block
-- production, validation, chain selection or the network protocol.
module Cardano.Tools.DBAnalyser.Commitments (withCommitments) where

#ifdef DISABLE_COMMITMENT_BENCH
import Ouroboros.Consensus.Block (BlockConfig)
import Ouroboros.Consensus.Ledger.Abstract (DiffMK, LedgerState)
import qualified Ouroboros.Consensus.Storage.LedgerDB as DB
import System.Environment (lookupEnv)

withCommitments ::
  BlockConfig blk -> DB.LedgerDB' IO blk ->
  ((blk -> LedgerState blk DiffMK -> IO ()) -> IO a) -> IO a
withCommitments _ _ run = do
  mode <- lookupEnv "CARDANO_COMMITMENT_BENCH"
  case mode of
    Nothing -> run (\_ _ -> pure ())
    Just _ -> fail "rebuild db-analyser with -fcommitment-bench"
#else
import Cardano.Crypto.Hash (hashToBytes)
import Cardano.Ledger.BaseTypes (unNonZero)
import Cardano.Ledger.Coin (unCoin, unCompactCoin)
import qualified Cardano.Ledger.Commitment as C
import qualified Cardano.Ledger.Commitment.Pair as Pair
import qualified Cardano.Ledger.Core as Core
import Cardano.Ledger.Keys (KeyHash (..))
import qualified Cardano.Ledger.Shelley.API as SL
import Cardano.Ledger.Shelley.LedgerState (nesEL, nesPd)
import Cardano.Ledger.State (IndividualPoolStake (..), PoolDistr (..))
import Control.Exception (evaluate)
import Control.Monad (unless)
import qualified Data.ByteString as B
import Data.ByteString (ByteString)
import qualified Data.ByteString.Builder as Builder
import Data.Foldable (toList)
import Data.IORef
import qualified Data.Map.Strict as M
import Data.MemPack (packByteString)
import Data.Typeable (Typeable, eqT)
import Data.Word (Word64)
import GHC.Clock (getMonotonicTimeNSec)
import Lens.Micro ((^.))
import Ouroboros.Consensus.Block
import Ouroboros.Consensus.Cardano.Block
import Ouroboros.Consensus.Cardano.Node ()
import Ouroboros.Consensus.Config.SupportsNode (getNetworkMagic)
import Ouroboros.Consensus.Ledger.Abstract
import Ouroboros.Consensus.Ledger.Extended (ledgerState)
import qualified Ouroboros.Consensus.Shelley.Ledger as Shelley
import Ouroboros.Consensus.Shelley.HFEras ()
import Ouroboros.Consensus.Shelley.Ledger.SupportsProtocol ()
import qualified Ouroboros.Consensus.Storage.LedgerDB as DB
import qualified Ouroboros.Consensus.Util.IOLike as IO
import Ouroboros.Network.Magic (NetworkMagic (..))
import System.Environment (getEnv, lookupEnv)
import System.IO (IOMode (WriteMode), hPutStrLn, stderr, withBinaryFile)

type Block = CardanoBlock StandardCrypto
type Step blk = blk -> LedgerState blk DiffMK -> IO ()

withCommitments ::
  forall blk a. Typeable blk =>
  BlockConfig blk -> DB.LedgerDB' IO blk -> (Step blk -> IO a) -> IO a
withCommitments cfg db run = do
  mode <- lookupEnv "CARDANO_COMMITMENT_BENCH"
  case mode of
    Nothing -> run (\_ _ -> pure ())
    Just name -> case eqT @blk @Block of
      Nothing -> fail "commitment replay requires Cardano blocks"
      Just Refl -> do
        let NetworkMagic magic = getNetworkMagic cfg
        benchmark (fromIntegral magic) name db run

active :: LedgerState Block mk -> (Word64, PoolDistr)
active (LedgerStateConway st) =
  let nes = Shelley.shelleyLedgerState st
      EpochNo e = nesEL nes
   in (e, nesPd nes)
active _ = error "commitment replay requires a Conway state"

weights :: PoolDistr -> (Word64, [(ByteString, Word64)])
weights pd =
  ( fromInteger $ unCoin $ unNonZero $ pdTotalActiveStake pd
  , [(hashToBytes k, unCompactCoin $ individualTotalPoolStake p)
    | (KeyHash k, p) <- M.toAscList (unPoolDistr pd)]
  )

txIds :: Block -> [ByteString]
txIds (BlockConway b) = case Shelley.shelleyBlockRaw b of
  SL.Block _ body -> map (packByteString . Core.txIdTx) (toList (body ^. Core.txSeqBlockBodyL))
txIds _ = error "commitment replay requires Conway blocks"

timed :: String -> IO a -> IO a
timed label action = do
  t <- getMonotonicTimeNSec
  !result <- action
  end <- getMonotonicTimeNSec
  hPutStrLn stderr $ label ++ "_ns=" ++ show (end-t)
  pure result

-- This experiment never projects ledger tables. Keep the timer separate
-- from CSV encoding and avoid retaining transaction bodies across blocks.
pairReplay :: Word64 -> String -> LedgerState Block mk -> (Step Block -> IO a) -> IO a
pairReplay network mode start run = do
  csv <- getEnv "CARDANO_COMMITMENT_CSV"
  let useStake = mode /= "pair-tx"
      useTx = mode /= "pair-stake"
      (e0,pd0) = active start
  initial <- if useStake
    then Just <$> timed "initial_stake" (evaluate (Pair.stake e0 (weights pd0)))
    else pure Nothing
  cache <- newIORef initial
  withBinaryFile csv WriteMode $ \h -> do
    B.hPut h "slot,epoch,ns,root,txRoot,stakeRoot\n"
    run $ \blk st -> do
      let SlotNo slotNo = blockSlot blk
          (e,pd) = active st
          ctx = C.Context network slotNo e
      begin <- getMonotonicTimeNSec
      !tx <- if useTx then evaluate (Pair.txRoot (Pair.transactions (txIds blk))) else pure B.empty
      !stakeHash <- if useStake then do
        previous <- readIORef cache
        case previous of
          Nothing -> fail "missing stake cache"
          Just old -> do
            let !current = Pair.advance old e (weights pd)
            writeIORef cache (Just current)
            pure $! Pair.stakeRoot current
        else pure B.empty
      let !digest = case mode of
            "pair-tx" -> tx
            "pair-stake" -> stakeHash
            _ -> Pair.combine ctx tx stakeHash
      end <- getMonotonicTimeNSec
      let field x = x <> Builder.char8 ','
      Builder.hPutBuilder h $
        field (Builder.word64Dec slotNo) <> field (Builder.word64Dec e)
        <> field (Builder.word64Dec (end-begin)) <> field (Builder.byteStringHex digest)
        <> field (Builder.byteStringHex tx) <> Builder.byteStringHex stakeHash <> Builder.char8 '\n'

benchmark :: Word64 -> String -> DB.LedgerDB' IO Block -> (Step Block -> IO a) -> IO a
benchmark network mode db run = do
  unless (mode `elem` ["pair-tx","pair-stake","pair-both"]) (fail "unsupported benchmark")
  tip <- IO.atomically $ DB.getVolatileTip db
  pairReplay network mode (ledgerState tip) run
#endif
