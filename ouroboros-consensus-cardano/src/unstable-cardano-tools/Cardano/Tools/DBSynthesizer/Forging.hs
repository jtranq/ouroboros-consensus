{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

module Cardano.Tools.DBSynthesizer.Forging
  ( GenTxs
  , runForge
  ) where

import Cardano.Tools.DBSynthesizer.Types
  ( ForgeLimit (..)
  , ForgeResult (..)
  )
import Control.Exception (evaluate)
import Control.Monad (when)
import Control.Monad.Except (runExcept)
import Control.Monad.IO.Class (liftIO)
import qualified Control.Monad.Trans.Class as Trans
import Control.Monad.Trans.Except (ExceptT (..), runExceptT, throwE)
import Control.Tracer as Trace (nullTracer)
import Data.Either (isRight)
import Data.List (intercalate)
import Data.Maybe (fromJust, isJust)
import Data.Proxy
import Data.Word (Word64)
import GHC.Clock (getMonotonicTimeNSec)
import GHC.Conc (getAllocationCounter)
import GHC.Stats
import Ouroboros.Consensus.Block.Abstract as Block
import Ouroboros.Consensus.Block.Forging as Block
  ( BlockForging (..)
  , ForgeBlockArgs (..)
  , ShouldForge (..)
  , checkShouldForge
  )
import Ouroboros.Consensus.Config
  ( TopLevelConfig
  , configConsensus
  , configLedger
  )
import Ouroboros.Consensus.Forecast (forecastFor)
import Ouroboros.Consensus.HeaderValidation
  ( BasicEnvelopeValidation (..)
  , HeaderState (..)
  )
import Ouroboros.Consensus.Ledger.Abstract
import Ouroboros.Consensus.Ledger.Extended
import Ouroboros.Consensus.Ledger.SupportsMempool (GenTx)
import Ouroboros.Consensus.Ledger.SupportsProtocol
import Ouroboros.Consensus.Ledger.Tables.Utils (forgetLedgerTables)
import Ouroboros.Consensus.Protocol.Abstract
  ( ChainDepState
  , tickChainDepState
  )
import Ouroboros.Consensus.Storage.ChainDB.API as ChainDB
  ( AddBlockResult (..)
  , ChainDB
  , addBlockAsync
  , blockProcessed
  , getCurrentChain
  , getPastLedger
  , withReadOnlyForkerAtPoint
  )
import qualified Ouroboros.Consensus.Storage.ChainDB.API.Types.InvalidBlockPunishment as InvalidBlockPunishment
  ( noPunishment
  )
import Ouroboros.Consensus.Storage.LedgerDB
import Ouroboros.Consensus.Util.EarlyExit
  ( withEarlyExit
  )
import Ouroboros.Consensus.Util.IOLike (atomically)
import Ouroboros.Network.AnchoredFragment as AF
  ( Anchor (..)
  , AnchoredFragment
  , AnchoredSeq (..)
  , headPoint
  )
import Ouroboros.Network.Protocol.LocalStateQuery.Type
import System.Mem (performMajorGC)

data ForgeState
  = ForgeState
  { currentSlot :: !SlotNo
  , forged :: !Word64
  , currentEpoch :: !Word64
  , processed :: !SlotNo
  }

initialForgeState :: ForgeState
initialForgeState = ForgeState 0 0 0 0

-- | An action to generate transactions for a given block
type GenTxs blk =
  SlotNo ->
  ReadOnlyForker' IO blk ->
  TickedLedgerState blk DiffMK ->
  IO [Validated (GenTx blk)]

-- DUPLICATE: runForge mirrors forging loop from ouroboros-consensus/src/Ouroboros/Consensus/NodeKernel.hs
-- For an extensive commentary of the forging loop, see there.

runForge ::
  forall blk.
  LedgerSupportsProtocol blk =>
  EpochSize ->
  SlotNo ->
  ForgeLimit ->
  ChainDB IO blk ->
  [BlockForging IO blk] ->
  TopLevelConfig blk ->
  GenTxs blk ->
  IO ForgeResult
runForge epochSize_ nextSlot opts chainDB blockForging cfg genTxs = do
  putStrLn $ "--> epoch size: " ++ show epochSize_
  putStrLn $ "--> will process until: " ++ show opts
  endState <- go initialForgeState{currentSlot = nextSlot}
  putStrLn $
    "--> forged and adopted "
      ++ show (forged endState)
      ++ " blocks; reached "
      ++ show (currentSlot endState)
  pure $ ForgeResult $ fromIntegral $ forged endState
 where
  epochSize = unEpochSize epochSize_

  forgingDone :: ForgeState -> Bool
  forgingDone = case opts of
    ForgeLimitSlot s -> (s ==) . processed
    ForgeLimitBlock b -> (b ==) . forged
    ForgeLimitEpoch e -> (e ==) . currentEpoch
    ForgeLimitSchedule _ n _ -> (n ==) . forged

  go :: ForgeState -> IO ForgeState
  go forgeState
    | forgingDone forgeState = pure forgeState
    | ForgeLimitSchedule{} <- opts = do
        result <- runExceptT (goSlot $ currentSlot forgeState)
        either fail (const $ go (nextForgeState forgeState True)) result
    | otherwise =
        go . nextForgeState forgeState . isRight
          =<< runExceptT (goSlot $ currentSlot forgeState)

  nextForgeState :: ForgeState -> Bool -> ForgeState
  nextForgeState ForgeState{currentSlot, forged, currentEpoch, processed} didForge =
    ForgeState
      { currentSlot = currentSlot + case opts of
          ForgeLimitSchedule{} -> 42
          _ -> 1
      , forged = forged + if didForge then 1 else 0
      , currentEpoch = epoch'
      , processed = processed'
      }
   where
    processed' = processed + 1
    epoch' = currentEpoch + if unSlotNo processed' `rem` epochSize == 0 then 1 else 0

  -- just some shims; in this ported code, we use ExceptT instead of WithEarlyExit
  exitEarly' = throwE
  lift = liftIO

  goSlot :: SlotNo -> ExceptT String IO ()
  goSlot currentSlot = do
    -- Figure out which block to connect to
    BlockContext{bcBlockNo, bcPrevPoint} <- do
      eBlkCtx <-
        lift $
          atomically $
            mkCurrentBlockContext currentSlot
              <$> ChainDB.getCurrentChain chainDB
      case eBlkCtx of
        Right blkCtx -> return blkCtx
        Left{} -> exitEarly' "no block context"

    -- Get corresponding ledger state, ledgder view and ticked 'ChainDepState'
    unticked <- do
      mExtLedger <- lift $ atomically $ ChainDB.getPastLedger chainDB bcPrevPoint
      case mExtLedger of
        Just l -> return l
        Nothing -> exitEarly' "no ledger state"

    ledgerView <-
      case runExcept $
        forecastFor
          ( ledgerViewForecastAt
              (configLedger cfg)
              (ledgerState unticked)
          )
          currentSlot of
        Left err -> exitEarly' $ "no ledger view: " ++ show err
        Right lv -> return lv

    let tickedChainDepState :: Ticked (ChainDepState (BlockProtocol blk))
        tickedChainDepState =
          tickChainDepState
            (configConsensus cfg)
            ledgerView
            currentSlot
            (headerStateChainDep (headerState unticked))

    -- Check if any forger is slot leader
    let
      checkShouldForge' f =
        checkShouldForge f nullTracer cfg currentSlot tickedChainDepState

    checks <- zip blockForging <$> liftIO (mapM checkShouldForge' blockForging)

    (blockForging', proof) <- case [(f, p) | (f, ShouldForge p) <- checks] of
      x : _ -> pure x
      _ -> exitEarly' "NoLeader"

    -- Tick the ledger state for the 'SlotNo' we're producing a block for
    let tickedLedgerState :: Ticked LedgerState blk DiffMK
        tickedLedgerState =
          applyChainTick
            OmitLedgerEvents
            (configLedger cfg)
            currentSlot
            (ledgerState unticked)

    -- Let the caller generate transactions
    let withReadOnlyForkerAtPoint' cdb tgt k =
          -- type legos just to reuse the same Forker combinator as
          -- the node's forging loop
          ExceptT . fmap (Right . fromJust) . withEarlyExit $
            withReadOnlyForkerAtPoint cdb tgt (Trans.lift . k)
    txs <- withReadOnlyForkerAtPoint'
      chainDB
      (SpecificPoint bcPrevPoint)
      $ \case
        Left{} -> error "Impossible: we are forging on top of a block that the ChainDB cannot create forkers on!"
        Right frk ->
          genTxs
            currentSlot
            frk
            tickedLedgerState

    let clock = case opts of
          ForgeLimitSchedule{} -> liftIO getMonotonicTimeNSec
          _ -> pure 0
    -- The per-thread counter includes allocations since the most recent GC.
    -- RTS collection counts cover the whole process over a slightly wider interval.
    before <- case opts of
      ForgeLimitSchedule{} -> liftIO $ Just <$> ((,) <$> getRTSStats <*> getAllocationCounter)
      _ -> pure Nothing
    start <- clock
    newBlock <-
      lift $
        Block.forgeBlock
          blockForging'
          Block.ForgeBlockArgs
            { Block.fbConfig = cfg
            , Block.fbCurrentBlockNo = bcBlockNo
            , Block.fbCurrentSlotNo = currentSlot
            , Block.fbPerasCert = Nothing -- DBSynthesizer does not include Peras certs in blocks for now
            , Block.fbCurrentTickedLedgerState = forgetLedgerTables tickedLedgerState
            , Block.fbTxs = txs
            , Block.fbIsLeader = proof
            }

    -- Force the signed header hash before charging time to ChainDB.
    case opts of
      ForgeLimitSchedule{} -> liftIO $ evaluate (blockHash newBlock) >> pure ()
      _ -> pure ()
    signed <- clock
    interval <- case before of
      Nothing -> pure []
      Just (stats0, budget) -> liftIO $ do
        remaining <- getAllocationCounter
        stats1 <- getRTSStats
        pure
          [ fromIntegral (budget - remaining)
          , fromIntegral (gcs stats1 - gcs stats0)
          , fromIntegral (major_gcs stats1 - major_gcs stats0)
          , fromIntegral (gc_elapsed_ns stats1 - gc_elapsed_ns stats0)
          ]

    -- Add the block to the chain DB (synchronously) and verify adoption
    let noPunish = InvalidBlockPunishment.noPunishment
    result <- lift $ ChainDB.addBlockAsync chainDB noPunish newBlock
    mbCurTip <- lift $ atomically $ ChainDB.blockProcessed result

    when (mbCurTip /= SuccesfullyAddedBlock (blockPoint newBlock)) $
      exitEarly' "block not adopted"

    case opts of
      ForgeLimitSchedule _ total sample -> liftIO $ do
        end <- getMonotonicTimeNSec
        let height = unSlotNo currentSlot `div` 42
            collect = sample && ((height + 1) `mod` 100 == 0 || height + 1 == total)
        when collect performMajorGC
        stats <- getRTSStats
        putStrLn $ intercalate "," $
          "forge-stats" : map show (height : interval)
        putStrLn $ intercalate "," $
          "scheduled" : map show
            [ height, unSlotNo currentSlot, fromIntegral (length txs)
            , signed - start, end - signed, fromIntegral (gcs stats)
            , fromIntegral (major_gcs stats), fromIntegral (gc_elapsed_ns stats)
            , allocated_bytes stats
            , if collect then gcdetails_live_bytes (gc stats) else 0
            , if collect then gcdetails_mem_in_use_bytes (gc stats) else 0
            , if collect then gcdetails_large_objects_bytes (gc stats) else 0
            , if collect then gcdetails_slop_bytes (gc stats) else 0
            , if collect then gcdetails_block_fragmentation_bytes (gc stats) else 0
            ]
      _ -> pure ()

-- | Context required to forge a block
data BlockContext blk = BlockContext
  { bcBlockNo :: !BlockNo
  , bcPrevPoint :: !(Point blk)
  }

-- | Create the 'BlockContext' from the header of the previous block
blockContextFromPrevHeader ::
  HasHeader (Header blk) =>
  Header blk ->
  BlockContext blk
blockContextFromPrevHeader hdr =
  BlockContext (succ (blockNo hdr)) (headerPoint hdr)

-- | Determine the 'BlockContext' for a block about to be forged from the
-- current slot, ChainDB chain fragment, and ChainDB tip block number
mkCurrentBlockContext ::
  forall blk.
  ( GetHeader blk
  , BasicEnvelopeValidation blk
  ) =>
  SlotNo ->
  AnchoredFragment (Header blk) ->
  Either () (BlockContext blk)
mkCurrentBlockContext currentSlot c = case c of
  Empty AF.AnchorGenesis ->
    Right $ BlockContext (expectedFirstBlockNo (Proxy @blk)) GenesisPoint
  Empty (AF.Anchor anchorSlot anchorHash anchorBlockNo) ->
    let p :: Point blk = BlockPoint anchorSlot anchorHash
     in if anchorSlot < currentSlot
          then Right $ BlockContext (succ anchorBlockNo) p
          else Left ()
  c' :> hdr -> case blockSlot hdr `compare` currentSlot of
    LT -> Right $ blockContextFromPrevHeader hdr
    GT -> Left ()
    EQ ->
      Right $
        if isJust (headerIsEBB hdr)
          then blockContextFromPrevHeader hdr
          else BlockContext (blockNo hdr) $ castPoint $ AF.headPoint c'
