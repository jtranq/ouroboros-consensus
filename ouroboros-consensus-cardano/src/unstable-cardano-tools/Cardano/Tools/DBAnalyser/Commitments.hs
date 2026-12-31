{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Off-chain measurements only. This code never participates in block
-- production, validation, chain selection or the network protocol.
module Cardano.Tools.DBAnalyser.Commitments (withCommitments, aggregateMode) where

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
import Cardano.Crypto.Hash (hashToBytes, hashToBytesShort)
import Cardano.Ledger.BaseTypes (unNonZero)
import Cardano.Ledger.Coin (unCoin, unCompactCoin)
import qualified Cardano.Ledger.Commitment as C
import qualified Cardano.Ledger.Commitment.Pair as Pair
import qualified Cardano.Ledger.Core as Core
import Cardano.Ledger.Hashes (extractHash)
import Cardano.Ledger.TxIn (TxId (..))
import Cardano.Ledger.Keys (KeyHash (..), KeyRole (StakePool))
import qualified Cardano.Ledger.Shelley.API as SL
import Cardano.Ledger.Shelley.LedgerState (esSnapshots, nesEL, nesEs, nesPd)
import Cardano.Ledger.State (IndividualPoolStake (..), PoolDistr (..), SnapShots (ssStakeMarkPoolDistr))
import Control.Exception (evaluate)
import Control.Monad (unless, when)
import qualified Data.ByteString as B
import Data.ByteString (ByteString)
import qualified Data.ByteString.Builder as Builder
import Data.Foldable (toList)
import Data.IORef
import qualified Data.Map.Strict as M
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
  SL.Block _ body -> map (hashToBytes . extractHash . unTxId . Core.txIdTx) (toList (body ^. Core.txSeqBlockBodyL))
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

data Replay = Disabled | Tree ([ByteString] -> ByteString) | Encoder

-- A replay visits a single chain. As in the private node, promote the
-- outgoing mark only when the ledger advances exactly one epoch.
data Cache = Cache !Word64 !C.Digest !Preparation
data Preparation = Pending !C.PoolAccumulator | Ready !C.Digest | Unavailable

prepare :: LedgerState Block mk -> Preparation -> Preparation
prepare (LedgerStateConway st) (Pending acc)
  | start + budget >= M.size pools = maybe Unavailable Ready (C.finishLedgerPools total prefix)
  | otherwise = Pending prefix
 where
  pd = ssStakeMarkPoolDistr (esSnapshots (nesEs (Shelley.shelleyLedgerState st)))
  pools = unPoolDistr pd
  total = fromInteger (unCoin (unNonZero (pdTotalActiveStake pd)))
  start = fromIntegral (C.poolCount acc)
  budget = 16
  batch = M.take budget (M.drop start pools)
  prefix = M.foldlWithKey' addWeight acc batch
prepare _ cached = cached

-- Mirror the private validator's fold while keeping the historical
-- snapshot decoder and validation path unchanged.
addWeight :: C.PoolAccumulator -> KeyHash StakePool -> IndividualPoolStake -> C.PoolAccumulator
addWeight acc (KeyHash k) p =
  C.addPoolShort acc (hashToBytesShort k) (unCompactCoin (individualTotalPoolStake p))

activeRoot :: C.PoolAccumulator -> PoolDistr -> C.Digest
activeRoot prefix pd =
  case C.finishLedgerPools total (M.foldlWithKey' addWeight prefix remaining) of
    Just digest -> digest
    Nothing -> error "invalid active pool distribution"
 where
  total = fromInteger (unCoin (unNonZero (pdTotalActiveStake pd)))
  remaining = M.drop (fromIntegral (C.poolCount prefix)) (unPoolDistr pd)

encodeStake :: LedgerState Block mk -> Word64 -> PoolDistr -> Maybe Cache -> Cache
encodeStake st epoch pd previous = case previous of
  Just (Cache e current future) | epoch == e ->
    Cache e current (prepare st future)
  Just (Cache e _ future) | epoch > e && epoch == e + 1 ->
    case future of
      Ready next -> start next
      Pending prefix -> start (activeRoot prefix pd)
      Unavailable -> cold
  _ -> cold
 where
  cold = start (activeRoot C.startPools pd)
  start digest = Cache epoch digest (prepare st (Pending C.startPools))

-- Both arms write one fixed-width record per block and the same stake
-- inputs per epoch. Changing the volume of instrumentation between arms
-- would add filesystem costs to the measured effect of the commitment.
readiness :: Word64 -> Replay -> (Step Block -> IO a) -> IO a
readiness network mode run = do
  prefix <- getEnv "CARDANO_COMMITMENT_OUTPUT"
  cache <- newIORef Nothing
  encoder <- newIORef Nothing
  lastEpoch <- newIORef Nothing
  let !zero = B.replicate 32 0
  withBinaryFile (prefix <> ".pools") WriteMode $ \pools ->
    withBinaryFile (prefix <> ".samples") WriteMode $ \samples ->
      timed "replay" $
        run $ \blk st -> do
          let SlotNo slot = blockSlot blk
              (epoch,pd) = active st
              context = C.Context network slot epoch
          begin <- getMonotonicTimeNSec
          (!tx,!stake,!root) <- case mode of
            Disabled -> pure (zero,zero,zero)
            Encoder -> do
              !tx <- evaluate (Pair.transactionRoot (txIds blk))
              previous <- readIORef encoder
              let current@(Cache _ stake _) = encodeStake st epoch pd previous
                  !root = Pair.combine context tx stake
              writeIORef encoder (Just current)
              pure (tx,stake,root)
            Tree compute -> do
              !tx <- evaluate (compute (txIds blk))
              previous <- readIORef cache
              let !current = case previous of
                    Nothing -> Pair.stake epoch (weights pd)
                    Just old -> Pair.advance old epoch (weights pd)
                  !stake = Pair.stakeRoot current
                  !root = Pair.combine context tx stake
              writeIORef cache (Just current)
              pure (tx,stake,root)
          end <- getMonotonicTimeNSec
          Builder.hPutBuilder samples $
            Builder.word64BE slot <> Builder.word64BE epoch <> Builder.word64BE (end-begin)
              <> Builder.byteString tx <> Builder.byteString stake <> Builder.byteString root
          prev <- readIORef lastEpoch
          when (prev /= Just epoch) $ do
            writeIORef lastEpoch (Just epoch)
            let (total,rows) = weights pd
                row (key,amount) = Builder.byteString key <> Builder.word64BE amount
            Builder.hPutBuilder pools $
              Builder.word64BE epoch <> Builder.word64BE total
                <> Builder.word32BE (fromIntegral (length rows)) <> foldMap row rows

-- Force every result and bind its position while retaining just one digest.
-- The disabled control pays for the same audit fold over zero roots.
aggregate :: Word64 -> Bool -> (Step Block -> IO a) -> IO a
aggregate network enabled run = do
  let !zero = B.replicate 32 0
  cache <- newIORef Nothing
  audit <- newIORef (0 :: Word64, zero)
  answer <- timed "replay" $ run $ \blk st -> do
    let SlotNo slot = blockSlot blk
        (epoch,pd) = active st
    !root <- if enabled then do
        previous <- readIORef cache
        let next@(Cache _ stake _) = encodeStake st epoch pd previous
            !tx = Pair.transactionRoot (txIds blk)
        writeIORef cache (Just next)
        pure $! Pair.combine (C.Context network slot epoch) tx stake
      else pure zero
    (count, digest) <- readIORef audit
    let !nextDigest = C.hashBytes (digest <> C.u64 slot <> root)
        !nextCount = count + 1
    writeIORef audit (nextCount, nextDigest)
  (count, digest) <- readIORef audit
  Builder.hPutBuilder stderr $
    "aggregate_blocks=" <> Builder.word64Dec count
      <> " digest=" <> Builder.byteStringHex digest <> Builder.char8 '\n'
  pure answer

benchmark :: Word64 -> String -> DB.LedgerDB' IO Block -> (Step Block -> IO a) -> IO a
benchmark network "aggregate-off" _ run = aggregate network False run
benchmark network "aggregate-encoder" _ run = aggregate network True run
benchmark network "readiness-off" _ run = readiness network Disabled run
benchmark network "readiness-on" _ run = readiness network (Tree (Pair.txRoot . Pair.transactions)) run
benchmark network "readiness-root" _ run = readiness network (Tree Pair.transactionRoot) run
benchmark network "readiness-encoder" _ run = readiness network Encoder run
benchmark network mode db run = do
  unless (mode `elem` ["pair-tx","pair-stake","pair-both"]) (fail "unsupported benchmark")
  tip <- IO.atomically $ DB.getVolatileTip db
  pairReplay network mode (ledgerState tip) run
#endif


-- Keep the ledger operations identical in both aggregate modes. The only
-- output is the process summary, even when an output path was supplied.
aggregateMode :: IO Bool
aggregateMode = do
  mode <- lookupEnv "CARDANO_COMMITMENT_BENCH"
  pure (mode == Just "aggregate-off" || mode == Just "aggregate-encoder")
