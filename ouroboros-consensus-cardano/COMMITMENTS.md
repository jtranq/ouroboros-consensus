# Offline commitment measurements

A transaction ID or pool weight can be checked against a Merkle root. Cardano headers do not currently authenticate the combined root used by this experiment. This branch measures what it would cost to compute it.

Use the [research repository](https://github.com/jtranq/cardano-consensus-commitments) for the paired ledger package, fixture, verification scripts and protocol assumptions. Add `experimental/commitments` from the ledger fork as a local Cabal package in the consensus project. Enable the manual `commitment-bench` flag when building `exe:db-analyser`. The default build needs no additional package.

Use `--benchmark-ledger-ops` on an in-memory Conway database. Leave `CARDANO_COMMITMENT_BENCH` unset for the baseline. Set it to `transactions`, `utxo`, `stake` or `combined` to enable the corresponding measurement. Set `CARDANO_COMMITMENT_CSV` to a separate trace path. The ledger timer stops before the hook. The separate trace measures each component and excludes the initial ledger scan.

For an additional correctness run set `CARDANO_COMMITMENT_AUDIT` to an existing output directory in combined mode. This rebuilds the final UTxO commitment, checks stake on each block, reapplies a sample update and writes `index.bin` and `example.json`. Allow 66 bytes per live output on disk. Audit work affects process memory and elapsed time.

Use the release-compatible research branch for the published node 11.2.4 snapshot. The upstream-based research branch follows the newer ledger state format.

To isolate UTxO updates set `CARDANO_COMMITMENT_BENCH=trace` and `CARDANO_COMMITMENT_TRACE` to a new file path. This mode records only net ledger changes. It skips building the index. Replay from the same checkpoint with `commitment-index` to compare different storage implementations on identical input.

The trace begins with ASCII `UTXOv0`. Each block carries its slot (8 bytes) and change count (4 bytes). Each change carries a packed input (34 bytes) followed by the packed output length (4 bytes) and output bytes. A zero length denotes deletion. Integers use big endian. Inputs are sorted within each block. This is local benchmark data. It contains no authentication or rollback information.

The POSIX storage experiment adds two combined modes. Set `CARDANO_COMMITMENT_STORE` to a new directory and `CARDANO_COMMITMENT_BENCH` to `persistent` for synchronous compaction or `incremental` to copy a range of buckets per block. Both compute the same commitment as `combined`. A checkpoint is written after 1,024 blocks or 32 MiB of staged bucket writes, whichever comes first. A short final interval is flushed outside the last block timer. The log records the point, root, interval, file sizes and duration of each checkpoint.

For a restart, use the same directory and set `CARDANO_COMMITMENT_RESUME` to the known hexadecimal UTxO root at the exact ledger point selected by `--analyse-from`. The index checks the network, slot and block hash and recomputes the UTxO root. Recovery only restores the commitment index. The analyser still needs the underlying Cardano ledger state. The two most recent checkpoints are retained for rollback. The caller must rebuild from a matching ledger state when neither checkpoint applies.

These modes are for offline tests with a dedicated directory. They do not modify block processing in a running node or authenticate a root for a light client.

## Transaction and active stake experiment

Use `--benchmark-ledger-ops` with the in-memory Conway fixture. Leave `CARDANO_COMMITMENT_BENCH` unset for the control. Set it to `pair-tx`, `pair-stake` or `pair-both` and set `CARDANO_COMMITMENT_CSV` to a separate output path to record the enabled components. Each row contains the slot, epoch, elapsed nanoseconds, selected root and the two component roots. Disabled components are blank. Only `pair-both` computes the tagged parent.

The analyser runs the hook after block application and outside the ledger timer. It uses the ledger's ordered transaction IDs and active pool distribution. It builds the first stake tree from the starting tip and replaces it at an epoch change. The hook timer excludes startup and CSV formatting. This forward-only measurement never scans UTxOs. A node that switches forks would also need to restore the stake cache at the intersection.
