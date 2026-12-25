{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}

module Cardano.Tools.DBSynthesizer.Run
  ( CardanoProtocol
  , initialize
  , synthesize
  ) where

import qualified Cardano.Configuration as Cfg
import qualified Cardano.Configuration.CliArgs as CLI
import qualified Cardano.Ledger.Binary.Plain as Plain
import Cardano.Tools.Config
  ( mkHardForkTriggers
  , mkInitialNonce
  , mkProtocolVersion
  , mkTransitionConfig
  , reportConfigWarnings
  , resolveNodeConfigurationWith
  , throwConfigError
  )
import Cardano.Tools.Credentials (LeaderCredentials)
import qualified Cardano.Tools.Credentials as Creds
import Cardano.Tools.DBSynthesizer.Forging
import Cardano.Tools.DBSynthesizer.Types
import qualified Codec.CBOR.Read as CBOR
import qualified Codec.CBOR.Write as CBOR
import Control.Concurrent (myThreadId)
import Control.Monad (filterM, foldM, forM_, unless, when)
import Control.Monad.Except (runExcept)
import Control.ResourceRegistry
import Control.Tracer
import Data.Bool (bool)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as BL
import Data.Functor (($>))
import Data.IORef
import qualified Data.Set as Set
import Data.Word (Word64)
import Debug.Trace (traceEventIO)
import GHC.Clock (getMonotonicTimeNSec)
import GHC.Conc (getAllocationCounter)
import GHC.Stats (getRTSStatsEnabled)
import qualified Ouroboros.Consensus.Block.Forging as BlockForging
import Ouroboros.Consensus.Block.RealPoint (realPointSlot, realPointToPoint)
import Ouroboros.Consensus.Cardano
  ( ProtocolParamsByron (..)
  , ProtocolParamsShelleyBased (..)
  , defaultByronProtocolVersion
  , defaultByronSoftwareVersion
  )
import Ouroboros.Consensus.Cardano.Block
import Ouroboros.Consensus.Cardano.Node
  ( CardanoHardForkTriggers
  , CardanoProtocolParams (..)
  , protocolInfoCardano
  )
import Ouroboros.Consensus.Config
  ( TopLevelConfig
  , configCodec
  , configLedger
  , configStorage
  , emptyCheckpointsMap
  )
import Ouroboros.Consensus.Ledger.SupportsMempool
  ( LedgerSupportsMempool (..)
  , WhetherToIntervene (DoNotIntervene)
  )
import qualified Ouroboros.Consensus.Node as Node (stdMkChainDbHasFS)
import qualified Ouroboros.Consensus.Node.InitStorage as Node
  ( nodeImmutableDbChunkInfo
  )
import Ouroboros.Consensus.Node.ProtocolInfo (ProtocolInfo (..))
import Ouroboros.Consensus.Protocol.Praos.AgentClient (KESAgentClientTrace)
import Ouroboros.Consensus.Shelley.Ledger.SupportsProtocol ()
import Ouroboros.Consensus.Shelley.Node
  ( ShelleyGenesis (..)
  , validateGenesis
  )
import qualified Ouroboros.Consensus.Storage.ChainDB as ChainDB (getTipPoint)
import qualified Ouroboros.Consensus.Storage.ChainDB.API as API
import qualified Ouroboros.Consensus.Storage.ChainDB.API.Types.InvalidBlockPunishment as Invalid
import qualified Ouroboros.Consensus.Storage.ChainDB.Impl as ChainDB
import qualified Ouroboros.Consensus.Storage.ChainDB.Impl.Args as ChainDB
import qualified Ouroboros.Consensus.Storage.LedgerDB as LedgerDB
import qualified Ouroboros.Consensus.Storage.LedgerDB.Forker as Forker
import Ouroboros.Consensus.Storage.LedgerDB.V2.Backend
import Ouroboros.Consensus.Storage.LedgerDB.V2.InMemory
import Ouroboros.Consensus.Storage.Serialisation (decodeDisk, encodeDisk)
import Ouroboros.Consensus.Util.IOLike (atomically)
import qualified Ouroboros.Network.AnchoredFragment as AF
import Ouroboros.Network.Block hiding (GenesisHash)
import Ouroboros.Network.Point (WithOrigin (..))
import System.Directory
import System.FilePath ((</>))
import System.Random (newStdGen)
import Text.Read (readMaybe)

-- | A Cardano protocol ready to forge with: the 'ProtocolInfo' and the block
-- forgers that 'protocolInfoCardano' produces alongside it.
type CardanoProtocol =
  ( ProtocolInfo (CardanoBlock StandardCrypto)
  , Tracer IO KESAgentClientTrace ->
    IO [BlockForging.MkBlockForging IO (CardanoBlock StandardCrypto)]
  )

-- | Build the protocol to forge with from a node configuration file and the
-- forging credentials named on the command line.
--
-- The reading is done elsewhere: @cardano-config@ resolves the configuration and
-- loads every era's genesis, and "Cardano.Tools.Credentials" decodes the
-- credentials. What is left here is the mapping onto the consensus types.
--
-- A problem with either is thrown as a 'Cardano.Tools.Config.ConfigError', as in
-- the other tools, so the user gets a message rather than a backtrace.
--
-- The Shelley genesis comes back too because 'synthesize' needs its epoch
-- length.
initialize ::
  -- | The node configuration file.
  FilePath ->
  -- | The credential files, as named on the command line.
  Cfg.Credentials ->
  IO (ShelleyGenesis, CardanoProtocol)
initialize configFile creds = do
  (nc, warns) <- resolveNodeConfigurationWith cliArgs
  reportConfigWarnings warns

  triggers <- either throwConfigError pure $ mkHardForkTriggers (Cfg.testingConfiguration nc)
  let shelleyGenesis = Cfg.shelleyGenesisConfig nc
  either throwConfigError pure $ validateGenesis shelleyGenesis
  leaderCredentials <-
    either throwConfigError pure
      =<< Creds.readLeaderCredentials (Cfg.byronGenesisConfig nc) (Cfg.credentials nc)

  -- The filesystem cardano-config names for the genesis initial-data injection
  -- files, rooted at the Shelley genesis' directory rather than the
  -- configuration file's. db-analyser mounts the same one.
  protocol <-
    protocolInfoCardano
      (Cfg.nodeConfigurationInjectionFS nc)
      (protocolParams nc triggers leaderCredentials)
  pure (shelleyGenesis, protocol)
 where
  -- db-synthesizer has no node command line of its own beyond the credentials,
  -- so everything else in the configuration comes from the file.
  cliArgs = (CLI.defaultCliArgs configFile){CLI.credentials = creds}

protocolParams ::
  Cfg.NodeConfiguration ->
  CardanoHardForkTriggers ->
  LeaderCredentials ->
  CardanoProtocolParams StandardCrypto
protocolParams nc triggers leaderCredentials =
  CardanoProtocolParams
    ProtocolParamsByron
      { byronGenesis = Cfg.byronGenesisConfig nc
      , -- cardano-config removed the PBftSignatureThreshold key, so there is
        -- nothing to read: 'Nothing' makes 'protocolInfoByron' use consensus'
        -- own 'defaultPBftSignatureThreshold' of 0.22.
        byronPbftSignatureThreshold = Nothing
      , -- What a forged Byron block announces about itself; see their haddocks.
        byronProtocolVersion = defaultByronProtocolVersion
      , byronSoftwareVersion = defaultByronSoftwareVersion
      , byronLeaderCredentials = Creds.byronLeaderCredentials leaderCredentials
      }
    ProtocolParamsShelleyBased
      { shelleyBasedInitialNonce = mkInitialNonce nc
      , shelleyBasedLeaderCredentials = Creds.shelleyLeaderCredentials leaderCredentials
      }
    triggers
    (mkTransitionConfig nc)
    emptyCheckpointsMap
    -- db-analyser derives this from the configuration the same way, so that it
    -- can validate what we forge.
    (mkProtocolVersion nc)

-- | Forge a ChainDB from a ready-made Cardano 'ProtocolInfo' and its block
-- forgers (as produced by 'initialize'). Constructing the protocol from a node
-- configuration is the caller's responsibility, keeping this function free of
-- any configuration machinery. In particular, the caller is also responsible
-- for having validated the genesis (see
-- 'Ouroboros.Consensus.Shelley.Node.validateGenesis').
synthesize ::
  ( TopLevelConfig (CardanoBlock StandardCrypto) ->
    GenTxs (CardanoBlock StandardCrypto)
  ) ->
  DBSynthesizerOptions ->
  -- | The protocol genesis supplies the epoch length and private network identifier.
  ShelleyGenesis ->
  -- | The directory of the ChainDB to forge into.
  FilePath ->
  CardanoProtocol ->
  IO ForgeResult
synthesize genTxs confOptions shelleyGenesis confDbDir (ProtocolInfo{pInfoConfig, pInfoInitLedger}, mkForgers) =
  withRegistry $ \registry -> do
    snapshotDelayRng <- newStdGen
    let
      epochSize = sgEpochLength shelleyGenesis
      chunkInfo = Node.nodeImmutableDbChunkInfo (configStorage pInfoConfig)
      flavargs = LedgerDB.LedgerDbBackendArgsV2 $ SomeBackendArgs InMemArgs
      dbArgs =
        ChainDB.completeChainDbArgs
          registry
          pInfoConfig
          pInfoInitLedger
          chunkInfo
          (const True)
          (Node.stdMkChainDbHasFS confDbDir)
          (Node.stdMkChainDbHasFS confDbDir)
          snapshotDelayRng
          flavargs
          $ ChainDB.defaultArgs

    -- The KES agent client only reports a failure to connect by tracing it, so
    -- without this an unreachable agent would just forge nothing.
    mbfs <- mkForgers $ (("--> KES agent: " <>) . show) >$< stdoutTracer
    allocatedForgers <-
      traverse
        (\mbf -> allocate registry (const (BlockForging.mkBlockForging mbf)) BlockForging.finalize)
        mbfs
    let forgers = snd <$> allocatedForgers
    transactions <- case synthLimit of
      ForgeLimitSchedule dir count _ output -> do
        enabled <- getRTSStatsEnabled
        unless enabled $ fail "scheduled measurements require +RTS -T"
        unless
          ( synthOpenMode == OpenCreate
              && count > 0 && count <= maxBound `div` 42
              && sgNetworkMagic shelleyGenesis `elem` [20261224, 20261225, 20261226, 20261227]
              && length forgers == 1
          ) $
          fail "expected one private commitment forger and a new scheduled chain"
        forM_ output createDirectory
        pure (scheduled dir pInfoConfig)
      ReplayForks{} -> do
        unless (synthOpenMode == OpenCreate && null forgers &&
                sgNetworkMagic shelleyGenesis `elem` [20261224, 20261225]) $
          fail "expected an empty private database and no signing keys"
        pure (genTxs pInfoConfig)
      _ -> pure (genTxs pInfoConfig)
    let fCount = length forgers
    putStrLn $ "--> forger count: " ++ show fCount
    r <-
      if fCount > 0 || replay
        then do
          putStrLn $ "--> opening ChainDB on file system with mode: " ++ show synthOpenMode
          preOpenChainDB synthOpenMode confDbDir
          dbTracer <- case synthLimit of
            ForgeLimitSchedule{} -> validationTracer
            ReplayForks{} -> pure replayTracer
            _ -> pure nullTracer
          ChainDB.withDB (ChainDB.updateTracer dbTracer dbArgs) $ \chainDB -> do
            slotNo <- do
              tip <- atomically (ChainDB.getTipPoint chainDB)
              pure $ case pointSlot tip of
                Origin -> 0
                At s -> succ s

            putStrLn $ "--> starting at: " ++ show slotNo
            let exportBlock :: CardanoBlock StandardCrypto -> IO ()
                exportBlock blk = case synthLimit of
                  ForgeLimitSchedule _ _ _ (Just dir) ->
                    BL.writeFile (blockPath dir (unSlotNo (blockSlot blk))) $
                      CBOR.toLazyByteString (encodeDisk (configCodec pInfoConfig) blk)
                  _ -> pure ()
            case synthLimit of
              ReplayForks dir -> replayBlocks dir pInfoConfig chainDB
              _ -> runForge epochSize slotNo synthLimit chainDB forgers pInfoConfig transactions exportBlock
        else do
          putStrLn "--> no forgers found; leaving possibly existing ChainDB untouched"
          pure $ ForgeResult 0
    mapM_ (release . fst) allocatedForgers $> r
 where
  replay = case synthLimit of
    ReplayForks{} -> True
    _ -> False
  DBSynthesizerOptions
    { synthOpenMode
    , synthLimit
    } = confOptions

preOpenChainDB :: DBSynthesizerOpenMode -> FilePath -> IO ()
preOpenChainDB mode db =
  doesDirectoryExist db >>= bool create checkMode
 where
  checkIsDB ls = Set.fromList ls `Set.isSubsetOf` chainDBDirs
  chainDBDirs = Set.fromList ["immutable", "ledger", "volatile", "gsm"]
  loc = "preOpenChainDB: '" ++ db ++ "'"
  create = createDirectoryIfMissing True db
  checkMode = do
    isChainDB <- checkIsDB <$> listSubdirectories db
    case mode of
      OpenCreate ->
        throwConfigError $ loc ++ " already exists. Use -f to overwrite or -a to append."
      OpenAppend
        | isChainDB ->
            pure ()
      OpenCreateForce
        | isChainDB ->
            removePathForcibly db >> create
      _ ->
        throwConfigError $
          loc
            ++ " is non-empty and does not look like a ChainDB"
              <> " (i.e. it contains directories other than"
              <> " 'immutable'/'ledger'/'volatile'/'gsm'). Aborting."

  listSubdirectories path = filterM isDir =<< listDirectory path
   where
    isDir p = doesDirectoryExist (path </> p)

-- Each file is a list of CBOR-in-CBOR Conway transactions. Validate in
-- order against the previous block and the accumulated intra-block diffs.
scheduled ::
  FilePath ->
  TopLevelConfig (CardanoBlock StandardCrypto) ->
  GenTxs (CardanoBlock StandardCrypto)
scheduled dir cfg slot frk initial = do
  raw <- BS.readFile (dir </> show (unSlotNo slot) ++ ".cbor")
  batch <- either (fail . show) pure (Plain.decodeFull' raw)
  let apply (state, acc) tx = do
        let keys = getTransactionKeySets tx
        values <- Forker.roforkerReadTables frk keys
        let input = applyMempoolDiffs values keys state
        (diff, valid) <- either (fail . show) pure $
          runExcept (applyTx (configLedger cfg) DoNotIntervene slot tx input)
        let next = prependMempoolDiffs state diff
        next `seq` pure (next, valid : acc)
  reverse . snd <$> foldM apply (initial, []) (map GenTxConway batch)

-- The synthesizer waits for adoption before adding the next block. A
-- multi-block candidate or a missing trace would invalidate this interval.
validationTracer :: IO (Tracer IO (ChainDB.TraceEvent (CardanoBlock StandardCrypto)))
validationTracer = do
  pending <- newIORef Nothing
  let observe (ChainDB.TraceAddBlockEvent (ChainDB.AddBlockValidation event)) =
        case event of
          ChainDB.UpdateLedgerDbTraceEvent
            (Forker.StartedPushingBlockToTheLedgerDb _ _ (Forker.Pushing point)) -> do
              previous <- readIORef pending
              case previous of
                Just{} -> fail "overlapping scheduled validation events"
                Nothing -> do
                  start <- getMonotonicTimeNSec
                  writeIORef pending (Just (point, start))
          ChainDB.ValidCandidate fragment -> do
            end <- getMonotonicTimeNSec
            sample <- readIORef pending
            case sample of
              Just (point, start)
                | realPointToPoint point == castPoint (AF.headPoint fragment) -> do
                    writeIORef pending Nothing
                    putStrLn $
                      "validated," ++ show (unSlotNo (realPointSlot point)) ++ "," ++ show (end - start)
              _ -> fail "unmatched scheduled validation event"
          _ -> pure ()
      observe _ = pure ()
  pure (mkTracer observe)

blockPath :: FilePath -> Word64 -> FilePath
blockPath dir slot = dir </> show slot ++ ".block"

-- | Every input has a unique slot. A child can arrive before its parent,
-- so the expected selected tip need not be the input just submitted.
replayBlocks ::
  FilePath ->
  TopLevelConfig (CardanoBlock StandardCrypto) ->
  API.ChainDB IO (CardanoBlock StandardCrypto) ->
  IO ForgeResult
replayBlocks dir cfg db = do
  plan <- lines <$> readFile (dir </> "arrivals")
  when (null plan) $ fail "empty fork schedule"
  forM_ plan $ \line -> do
    (slot, expected) <- case traverse readMaybe (words line) of
      Just [input, tip] -> pure (input, tip)
      _ -> fail "expected a block slot and resulting tip slot"
    bytes <- BL.readFile (blockPath dir slot)
    blk <- case CBOR.deserialiseFromBytes (decodeDisk (configCodec cfg)) bytes of
      Right (rest, decode) | BL.null rest ->
        either (fail . show) pure (decode bytes :: Either Plain.DecoderError (CardanoBlock StandardCrypto))
      _ -> fail "invalid scheduled block"
    unless (unSlotNo (blockSlot blk) == slot) $ fail "wrong slot"
    traceEventIO $ "fork submit " ++ show slot
    result <- API.addBlock db Invalid.noPunishment blk
    case result of
      API.SuccesfullyAddedBlock pt | pointSlot pt == At (SlotNo expected) ->
        traceEventIO $ "fork done " ++ show expected
      _ -> fail $ "unexpected adoption after slot " ++ show slot
  pure (ForgeResult 0)

-- Chain selection runs on a dedicated thread. Record its allocation
-- counter with its id so the reader can reject cross-thread differences.
replayTracer :: Tracer IO (ChainDB.TraceEvent (CardanoBlock StandardCrypto))
replayTracer = mkTracer observe
 where
  mark label slot = do
    thread <- myThreadId
    remaining <- getAllocationCounter
    traceEventIO $
      unwords ["fork", label, show (unSlotNo slot), show remaining, show thread]
  tip label pt = case pointSlot pt of
    Origin -> fail "selection returned to genesis"
    At slot -> mark label slot
  observe :: ChainDB.TraceEvent (CardanoBlock StandardCrypto) -> IO ()
  observe (ChainDB.TraceAddBlockEvent event) = case event of
    ChainDB.AddBlockValidation (ChainDB.UpdateLedgerDbTraceEvent
        (Forker.StartedPushingBlockToTheLedgerDb _ _ (Forker.Pushing pt))) ->
      mark "push" (realPointSlot pt)
    ChainDB.ChangingSelection pt -> tip "changing" pt
    ChainDB.SwitchedToAFork _ _ _ fragment _ -> tip "switch" (AF.headPoint fragment)
    ChainDB.AddedToCurrentChain _ _ _ fragment _ -> tip "extend" (AF.headPoint fragment)
    ChainDB.AddBlockValidation (ChainDB.ValidCandidate fragment) ->
      tip "valid" (AF.headPoint fragment)
    _ -> pure ()
  observe _ = pure ()
