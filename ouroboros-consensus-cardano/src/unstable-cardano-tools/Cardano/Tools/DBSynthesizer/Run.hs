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
import Control.Monad (filterM, foldM, unless)
import Control.Monad.Except (runExcept)
import Control.ResourceRegistry
import Control.Tracer
import Data.Bool (bool)
import qualified Data.ByteString as BS
import Data.Functor (($>))
import Data.IORef
import qualified Data.Set as Set
import GHC.Clock (getMonotonicTimeNSec)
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
import qualified Ouroboros.Consensus.Storage.ChainDB.Impl as ChainDB
import qualified Ouroboros.Consensus.Storage.ChainDB.Impl.Args as ChainDB
import qualified Ouroboros.Consensus.Storage.LedgerDB as LedgerDB
import qualified Ouroboros.Consensus.Storage.LedgerDB.Forker as Forker
import Ouroboros.Consensus.Storage.LedgerDB.V2.Backend
import Ouroboros.Consensus.Storage.LedgerDB.V2.InMemory
import Ouroboros.Consensus.Util.IOLike (atomically)
import qualified Ouroboros.Network.AnchoredFragment as AF
import Ouroboros.Network.Block hiding (GenesisHash)
import Ouroboros.Network.Point (WithOrigin (..))
import System.Directory
import System.FilePath ((</>))
import System.Random (newStdGen)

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
      ForgeLimitSchedule dir count _ -> do
        enabled <- getRTSStatsEnabled
        unless enabled $ fail "scheduled measurements require +RTS -T"
        unless
          ( synthOpenMode == OpenCreate
              && count > 0 && count <= maxBound `div` 42
              && sgNetworkMagic shelleyGenesis `elem` [20261224, 20261225, 20261226, 20261227]
              && length forgers == 1
          ) $
          fail "expected one private commitment forger and a new scheduled chain"
        pure (scheduled dir pInfoConfig)
      _ -> pure (genTxs pInfoConfig)
    let fCount = length forgers
    putStrLn $ "--> forger count: " ++ show fCount
    r <-
      if fCount > 0
        then do
          putStrLn $ "--> opening ChainDB on file system with mode: " ++ show synthOpenMode
          preOpenChainDB synthOpenMode confDbDir
          dbTracer <- case synthLimit of
            ForgeLimitSchedule{} -> validationTracer
            _ -> pure nullTracer
          ChainDB.withDB (ChainDB.updateTracer dbTracer dbArgs) $ \chainDB -> do
            slotNo <- do
              tip <- atomically (ChainDB.getTipPoint chainDB)
              pure $ case pointSlot tip of
                Origin -> 0
                At s -> succ s

            putStrLn $ "--> starting at: " ++ show slotNo
            runForge epochSize slotNo synthLimit chainDB forgers pInfoConfig transactions
        else do
          putStrLn "--> no forgers found; leaving possibly existing ChainDB untouched"
          pure $ ForgeResult 0
    mapM_ (release . fst) allocatedForgers $> r
 where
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
