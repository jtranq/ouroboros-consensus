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
  BlockConfig blk -> DB.LedgerDB IO blk ->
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
import qualified Cardano.Ledger.Core as Core
import Cardano.Ledger.Keys (KeyHash (..))
import qualified Cardano.Ledger.Shelley.API as SL
import Cardano.Ledger.Shelley.LedgerState (nesEL, nesStakePoolDistrG)
import Cardano.Ledger.State (IndividualPoolStake (..), PoolDistr (..))
import Control.Exception (evaluate)
import Control.Monad (unless, when)
import Data.Aeson ((.=))
import qualified Data.Aeson as JSON
import qualified Data.ByteString as B
import Data.ByteString (ByteString)
import qualified Data.ByteString.Builder as Builder
import Data.Foldable (toList)
import Data.IORef
import Data.List (intercalate)
import qualified Data.Map.Strict as M
import Data.MemPack (packByteString)
import Data.Typeable (Typeable, eqT)
import Data.Word (Word64)
import GHC.Clock (getMonotonicTimeNSec)
import Lens.Micro ((^.))
import Numeric (showHex)
import Ouroboros.Consensus.Block
import Ouroboros.Consensus.Cardano.Block
import Ouroboros.Consensus.Cardano.Ledger (CardanoTxOut, eliminateCardanoTxOut)
import Ouroboros.Consensus.Cardano.Node ()
import Ouroboros.Consensus.Config.SupportsNode (getNetworkMagic)
import Ouroboros.Consensus.Ledger.Abstract
import Ouroboros.Consensus.Ledger.Extended (ledgerState)
import Ouroboros.Consensus.Ledger.Tables.Diff (Delta (..), Diff (..))
import qualified Ouroboros.Consensus.Shelley.Ledger as Shelley
import Ouroboros.Consensus.Shelley.HFEras ()
import Ouroboros.Consensus.Shelley.Ledger.SupportsProtocol ()
import qualified Ouroboros.Consensus.Storage.LedgerDB as DB
import qualified Ouroboros.Consensus.Util.IOLike as IO
import Ouroboros.Network.Magic (NetworkMagic (..))
import System.Environment (getEnv, lookupEnv)
import System.FilePath ((</>))
import System.IO (IOMode (WriteMode), hPutStrLn, stderr, withBinaryFile)

type Block = CardanoBlock StandardCrypto
type Step blk = blk -> LedgerState blk DiffMK -> IO ()
type Changes = M.Map ByteString (Maybe ByteString)

withCommitments ::
  forall blk a. Typeable blk =>
  BlockConfig blk -> DB.LedgerDB IO blk -> (Step blk -> IO a) -> IO a
withCommitments cfg db run = do
  mode <- lookupEnv "CARDANO_COMMITMENT_BENCH"
  case mode of
    Nothing -> run (\_ _ -> pure ())
    Just name -> case eqT @blk @Block of
      Nothing -> fail "commitment replay requires Cardano blocks"
      Just Refl -> do
        let NetworkMagic magic = getNetworkMagic cfg
        benchmark (fromIntegral magic) name db run

-- The pinned ledger's compact encoding is an experiment parameter. It is
-- not a portable consensus serialization.
output :: CardanoTxOut StandardCrypto -> ByteString
output = eliminateCardanoTxOut (const packByteString)

changes :: LedgerState Block DiffMK -> Changes
changes st =
  let LedgerTables (DiffMK (Diff m)) = projectLedgerTables st
      encode Delete = Nothing
      encode (Insert v) = Just (output v)
   in M.fromList [(packByteString k, encode d) | (k,d) <- M.toList m]

rebuild :: DB.LedgerDB IO Block -> IO C.UTxO
rebuild db = DB.withTipForker db $ \frk -> do
  let go !tree prev = do
        (LedgerTables (ValuesMK m), next) <- DB.forkerRangeReadTables frk prev
        let batch = [(packByteString k, output v) | (k,v) <- M.toAscList m]
        updated <- either fail pure (C.insertBatch tree batch)
        case next of
          Nothing -> pure updated
          Just k -> go updated (DB.PreviousQueryWasUpTo k)
  go C.empty DB.NoPreviousQuery

active :: LedgerState Block mk -> (Word64, PoolDistr)
active (LedgerStateConway st) =
  let nes = Shelley.shelleyLedgerState st
      EpochNo e = nesEL nes
   in (e, nes ^. nesStakePoolDistrG)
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

data Cache = Cache !C.UTxO !Word64 !C.Rows
data Sample = Sample
  !Word64 !Word64 !Word64 !Int !ByteString
  !Word64 !Word64 !Word64 !Word64
  !ByteString !ByteString !ByteString

timed :: String -> IO a -> IO a
timed label action = do
  t <- getMonotonicTimeNSec
  !result <- action
  end <- getMonotonicTimeNSec
  hPutStrLn stderr $ label ++ "_ns=" ++ show (end-t)
  pure result

hex :: ByteString -> String
hex = concatMap (\w -> if w < 16 then '0' : showHex w "" else showHex w "") . B.unpack

benchmark :: Word64 -> String -> DB.LedgerDB IO Block -> (Step Block -> IO a) -> IO a
-- Capture the ledger's net changes once to compare index implementations
-- without including validation, deserialization or the node heap in each run.
benchmark _ "trace" _ run = do
  path <- getEnv "CARDANO_COMMITMENT_TRACE"
  let record (k,v) = Builder.byteString k <> case v of
        Nothing -> Builder.word32BE 0
        Just b -> Builder.word32BE (fromIntegral (B.length b)) <> Builder.byteString b
  withBinaryFile path WriteMode $ \h -> do
    B.hPut h "UTXOv0"
    run $ \blk st -> do
      let SlotNo slot = blockSlot blk
          delta = changes st
      Builder.hPutBuilder h $
        Builder.word64BE slot <> Builder.word32BE (fromIntegral (M.size delta))
        <> foldMap record (M.toAscList delta)
benchmark network mode db run = do
  unless (mode `elem` ["transactions","utxo","stake","combined"]) $
    fail "unknown CARDANO_COMMITMENT_BENCH mode"
  stats <- lookupEnv "CARDANO_COMMITMENT_CSV"
  auditDir <- lookupEnv "CARDANO_COMMITMENT_AUDIT"
  when (auditDir /= Nothing && mode /= "combined") $ fail "audit requires combined mode"
  let enabled component = mode == "combined" || mode == component
      stake pd = if enabled "stake" then uncurry C.pools (weights pd) else C.transactions []
  tip <- IO.atomically $ DB.getVolatileTip db
  let (epoch0,pd0) = active (ledgerState tip)
  tree0 <- if enabled "utxo" then timed "initial_index" (rebuild db) else pure C.empty
  initial <- timed "initial_cache" $ evaluate (Cache tree0 epoch0 (stake pd0))
  hPutStrLn stderr $ "initial_entries=" ++ show (C.count tree0)
  cache <- newIORef initial
  samples <- newIORef []
  audit <- newIORef (fail "audit needs a block with at least one live output")
  result <- run $ \blk st -> do
    start <- getMonotonicTimeNSec
    Cache previous epoch cached <- readIORef cache
    let (e,pd) = active st
        SlotNo slot = blockSlot blk
        ctx = C.Context network slot e
        !poolRows = if e == epoch then cached else stake pd
    afterStake <- getMonotonicTimeNSec
    let ids = if enabled "transactions" then txIds blk else []
        !tx = C.transactions ids
    afterTx <- getMonotonicTimeNSec
    let delta = if enabled "utxo" then changes st else M.empty
    !tree <- either fail pure (C.apply previous delta)
    afterIndex <- getMonotonicTimeNSec
    let !digest = case mode of
          "transactions" -> C.rowsRoot tx
          "utxo" -> C.root tree
          "stake" -> C.rowsRoot poolRows
          _ -> C.combine ctx (C.rowsRoot tx) (C.root tree) (C.rowsRoot poolRows)
    writeIORef cache $! Cache tree e poolRows
    end <- getMonotonicTimeNSec
    let !sample = Sample slot e (end-start) (M.size delta) digest
                    (afterStake-start) (afterTx-afterStake) (afterIndex-afterTx) (end-afterIndex)
                    (C.rowsRoot poolRows) (C.rowsRoot tx) (C.root tree)
    modifyIORef' samples (sample:)
    case auditDir of
      Just dir -> do
        unless (C.rowsRoot poolRows == C.rowsRoot (uncurry C.pools (weights pd))) $
          fail "cached stake differs from ledger view"
        case [(key,v) | (key,Just v) <- M.toList delta] of
          kv:_ | not (null ids) ->
            writeIORef audit (check dir ctx ids tx pd poolRows kv previous delta tree digest)
          _ -> pure ()
      Nothing -> pure ()
  Cache final _ _ <- readIORef cache
  hPutStrLn stderr $ "final_entries=" ++ show (C.count final)
  case stats of
    Nothing -> pure ()
    Just path -> do
      xs <- reverse <$> readIORef samples
      let row (Sample slot e ns n h sn tn un cn sr tr ur) = intercalate ","
            [show slot, show e, show ns, show n, hex h, show sn, show tn, show un, show cn, hex sr, hex tr, hex ur]
          header = "slot,epoch,ns,changes,root,stakeNs,txNs,utxoNs,combineNs,stakeRoot,txRoot,utxoRoot"
      writeFile path $ unlines (header : map row xs)
  case auditDir of
    Nothing -> pure ()
    Just dir -> do
      readIORef audit >>= id
      timed "export" $ withBinaryFile (dir </> "index.bin") WriteMode (\h -> C.writeIndex h final)
      rebuilt <- timed "final_rebuild" (rebuild db)
      unless (C.root rebuilt == C.root final && C.count rebuilt == C.count final) $
        fail "incremental index differs from ledger tables"
      hPutStrLn stderr "full_rebuild_match=true"
  pure result

-- Keep the last suitable block for proof and rollback checks outside the
-- replay timings. A persistent tree can roll back by reusing its old root.
check ::
  FilePath -> C.Context -> [ByteString] -> C.Rows -> PoolDistr -> C.Rows ->
  (ByteString,ByteString) -> C.UTxO -> Changes -> C.UTxO -> ByteString -> IO ()
check dir (C.Context network slot epoch) ids tx pd stake (k,v) previous delta tree digest = do
  again <- timed "reapply" $ either fail pure (C.apply previous delta)
  unless (C.root again == C.root tree) $ fail "reapply mismatch"
  let (total,pairs) = weights pd
      i = length ids `div` 2
      j = length pairs `div` 2
      txid = ids !! i
      (pool,amount) = pairs !! j
      proof label ok bytes = do
        p <- timed (label ++ "_generate") $ do
          b <- maybe (fail label) pure bytes
          _ <- evaluate (B.length b)
          pure b
        valid <- timed (label ++ "_verify") $ evaluate (ok p)
        unless valid $ fail ("failed to verify " ++ label)
        pure (hex p)
  t <- proof "tx" (C.verifyRow (C.rowsRoot tx) 0 (fromIntegral i) txid) (C.opening tx (fromIntegral i))
  s <- proof "pool" (C.verifyRow (C.rowsRoot stake) total (fromIntegral j) (pool <> C.u64 amount))
    (C.opening stake (fromIntegral j))
  u <- proof "output" (C.verifyOutput (C.root tree) k v) (C.bucketProof tree k)
  JSON.encodeFile (dir </> "example.json") $ JSON.object
    [ "network" .= network, "slot" .= slot, "epoch" .= epoch, "root" .= hex digest
    , "transactions" .= hex (C.rowsRoot tx), "utxo" .= hex (C.root tree), "stake" .= hex (C.rowsRoot stake)
    , "txId" .= hex txid, "txIndex" .= i, "txProof" .= t
    , "poolId" .= hex pool, "stakeIndex" .= j, "lovelace" .= amount, "total" .= total, "stakeProof" .= s
    , "key" .= hex k, "output" .= hex v, "outputProof" .= u
    ]
#endif
