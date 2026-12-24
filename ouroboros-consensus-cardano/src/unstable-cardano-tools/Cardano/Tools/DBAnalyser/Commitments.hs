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
import qualified Cardano.Ledger.Commitment.Storage as Disk
import qualified Cardano.Ledger.Commitment.Pair as Pair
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
import Data.Char (digitToInt, isHexDigit)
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
rebuild db = scanTables db C.empty (\tree batch -> either fail pure $ C.insertBatch tree batch)

scanTables :: DB.LedgerDB IO Block -> t -> (t -> [(ByteString,ByteString)] -> IO t) -> IO t
scanTables db initial insert = DB.withTipForker db $ \frk -> do
  let go !tree prev = do
        (LedgerTables (ValuesMK m), next) <- DB.forkerRangeReadTables frk prev
        let batch = [(packByteString k, output v) | (k,v) <- M.toAscList m]
        updated <- insert tree batch
        case next of
          Nothing -> pure updated
          Just k -> go updated (DB.PreviousQueryWasUpTo k)
  go initial DB.NoPreviousQuery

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

data Policy = Immediate | Incremental

data Index = Memory !C.UTxO | Persistent !Policy !Disk.Store !Disk.Point !Int !C.Digest

indexRoot :: Index -> C.Digest
indexRoot (Memory t) = C.root t
indexRoot (Persistent _ _ _ _ r) = r

indexCount :: Index -> IO Int
indexCount (Memory t) = pure (C.count t)
indexCount (Persistent _ store _ _ _) = Disk.entries store

-- Flush after a busy block or a long gap between checkpoints. The stale
-- budget is deliberately small enough to exercise rotation on the fixture.
save :: Policy -> Disk.Store -> Disk.Point -> Int -> IO ()
save policy store pt@(Disk.Point _ slotNo hash) blocks = do
  pending <- Disk.pendingBytes store
  start <- getMonotonicTimeNSec
  let commit = case policy of
        Immediate -> Disk.checkpoint
        Incremental -> Disk.incrementalCheckpoint
  stats <- commit store pt (128 * 1024 * 1024)
  end <- getMonotonicTimeNSec
  root <- Disk.currentRoot store
  hPutStrLn stderr $ intercalate "," ["checkpoint",show slotNo,hex hash,hex root,show blocks,
    show pending,show (Disk.appended stats),show (Disk.activeBytes stats),
    show (Disk.retainedBytes stats),show (Disk.peakBytes stats),
    show (Disk.compacted stats),show (end-start)]

advance :: Index -> Block -> Changes -> IO Index
advance (Memory t) _ delta = Memory <$> either fail pure (C.apply t delta)
advance (Persistent policy store (Disk.Point network _ _) n _) blk delta = do
  let SlotNo slotNo = blockSlot blk
      pt = Disk.Point network slotNo (toRawHash (Proxy @Block) (blockHash blk))
  Disk.stage store delta
  pending <- Disk.pendingBytes store
  let due = n+1 >= 1024 || pending >= 32 * 1024 * 1024
  when due $ save policy store pt (n+1)
  Persistent policy store pt (if due then 0 else n+1) <$> Disk.currentRoot store

finish :: Index -> IO ()
finish (Persistent policy store point n _) | n > 0 = save policy store point n
finish _ = pure ()

rootFromHex :: String -> IO ByteString
rootFromHex s
  | length s == 64 && all isHexDigit s = pure (B.pack (go s))
  | otherwise = fail "expected a 32-byte UTxO root in hexadecimal"
  where
    go (a:b:xs) = fromIntegral (16 * digitToInt a + digitToInt b) : go xs
    go _ = []

data Cache = Cache !Index !Word64 !C.Rows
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
benchmark network mode db run | mode `elem` ["pair-tx","pair-stake","pair-both"] = do
  tip <- IO.atomically $ DB.getVolatileTip db
  pairReplay network mode (ledgerState tip) run
benchmark network mode db run | mode `elem` ["persistent","incremental"] = do
  let policy = if mode == "incremental" then Incremental else Immediate
  directory <- getEnv "CARDANO_COMMITMENT_STORE"
  resume <- lookupEnv "CARDANO_COMMITMENT_RESUME"
  tip <- IO.atomically $ DB.currentPoint db
  pt <- case tip of
    BlockPoint (SlotNo slotNo) hash -> pure $ Disk.Point network slotNo (toRawHash (Proxy @Block) hash)
    _ -> fail "persistent replay needs a non-genesis starting point"
  let start store = do
        r <- Disk.currentRoot store
        replay network "combined" db run (Persistent policy store pt 0 r)
  case resume of
    Nothing -> Disk.withNew directory $ \store -> do
      timed "initial_index" $ scanTables db () (\() -> Disk.seed store)
      save policy store pt 0
      start store
    Just value -> do
      expected <- rootFromHex value
      begin <- getMonotonicTimeNSec
      Disk.withRecovered directory pt expected $ \store -> do
        end <- getMonotonicTimeNSec
        hPutStrLn stderr $ "recovery_ns=" ++ show (end-begin)
        start store
benchmark network mode db run = do
  unless (mode `elem` ["transactions","utxo","stake","combined"]) $
    fail "unknown CARDANO_COMMITMENT_BENCH mode"
  initial <- if mode `elem` ["combined","utxo"] then timed "initial_index" (rebuild db) else pure C.empty
  replay network mode db run (Memory initial)

replay :: Word64 -> String -> DB.LedgerDB IO Block -> (Step Block -> IO a) -> Index -> IO a
replay network mode db run tree0 = do
  stats <- lookupEnv "CARDANO_COMMITMENT_CSV"
  auditDir <- lookupEnv "CARDANO_COMMITMENT_AUDIT"
  when (auditDir /= Nothing && mode /= "combined") $ fail "audit requires combined mode"
  let enabled component = mode == "combined" || mode == component
      stake pd = if enabled "stake" then uncurry C.pools (weights pd) else C.transactions []
  tip <- IO.atomically $ DB.getVolatileTip db
  let (epoch0,pd0) = active (ledgerState tip)
  case (auditDir,tree0) of
    (Just _,Persistent {}) -> fail "audit requires the in-memory index"
    _ -> pure ()
  initial <- timed "initial_cache" $ evaluate (Cache tree0 epoch0 (stake pd0))
  n0 <- indexCount tree0
  hPutStrLn stderr $ "initial_entries=" ++ show n0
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
    !tree <- advance previous blk delta
    afterIndex <- getMonotonicTimeNSec
    let !digest = case mode of
          "transactions" -> C.rowsRoot tx
          "utxo" -> indexRoot tree
          "stake" -> C.rowsRoot poolRows
          _ -> C.combine ctx (C.rowsRoot tx) (indexRoot tree) (C.rowsRoot poolRows)
    writeIORef cache $! Cache tree e poolRows
    end <- getMonotonicTimeNSec
    let !sample = Sample slot e (end-start) (M.size delta) digest
                    (afterStake-start) (afterTx-afterStake) (afterIndex-afterTx) (end-afterIndex)
                    (C.rowsRoot poolRows) (C.rowsRoot tx) (indexRoot tree)
    modifyIORef' samples (sample:)
    case (auditDir,previous,tree) of
      (Just dir,Memory prev,Memory next) -> do
        unless (C.rowsRoot poolRows == C.rowsRoot (uncurry C.pools (weights pd))) $
          fail "cached stake differs from ledger view"
        case [(key,v) | (key,Just v) <- M.toList delta] of
          kv:_ | not (null ids) ->
            writeIORef audit (check dir ctx ids tx pd poolRows kv prev delta next digest)
          _ -> pure ()
      _ -> pure ()
  Cache final _ _ <- readIORef cache
  finish final
  finalCount <- indexCount final
  hPutStrLn stderr $ "final_entries=" ++ show finalCount
  case stats of
    Nothing -> pure ()
    Just path -> do
      xs <- reverse <$> readIORef samples
      let row (Sample slot e ns n h sn tn un cn sr tr ur) = intercalate ","
            [show slot, show e, show ns, show n, hex h, show sn, show tn, show un, show cn, hex sr, hex tr, hex ur]
          header = "slot,epoch,ns,changes,root,stakeNs,txNs,utxoNs,combineNs,stakeRoot,txRoot,utxoRoot"
      writeFile path $ unlines (header : map row xs)
  case (auditDir,final) of
    (Just dir,Memory t) -> do
      readIORef audit >>= id
      timed "export" $ withBinaryFile (dir </> "index.bin") WriteMode (\h -> C.writeIndex h t)
      rebuilt <- timed "final_rebuild" (rebuild db)
      unless (C.root rebuilt == C.root t && C.count rebuilt == C.count t) $
        fail "incremental index differs from ledger tables"
      hPutStrLn stderr "full_rebuild_match=true"
    _ -> pure ()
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
