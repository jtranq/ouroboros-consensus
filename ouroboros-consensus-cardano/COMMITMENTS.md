# Offline commitment measurements

A transaction ID or pool weight can be checked against a Merkle root. Cardano headers do not currently authenticate the combined root used by this experiment. This branch measures what it would cost to compute it.

Use the [research repository](https://github.com/jtranq/cardano-consensus-commitments) for the paired ledger package, fixture, verification scripts and protocol assumptions. Add `experimental/commitments` from the ledger fork as a local Cabal package in the consensus project. Enable the manual `commitment-bench` flag when building `exe:db-analyser`. The default build needs no additional package.

Use `--benchmark-ledger-ops` on an in-memory Conway database. Leave `CARDANO_COMMITMENT_BENCH` unset for the baseline. Set it to `transactions`, `utxo`, `stake` or `combined` to enable the corresponding measurement. Set `CARDANO_COMMITMENT_CSV` to a separate trace path. The ledger timer stops before the hook. The separate trace measures each component and excludes the initial ledger scan.

For an additional correctness run set `CARDANO_COMMITMENT_AUDIT` to an existing output directory in combined mode. This rebuilds the final UTxO commitment, checks stake on each block, reapplies a sample update and writes `index.bin` and `example.json`. Allow 66 bytes per live output on disk. Audit work affects process memory and elapsed time.

Use the release-compatible research branch for the published node 11.2.4 snapshot. The upstream-based research branch follows the newer ledger state format.

To isolate UTxO updates set `CARDANO_COMMITMENT_BENCH=trace` and `CARDANO_COMMITMENT_TRACE` to a new file path. This mode records only net ledger changes. It skips building the index. Replay from the same checkpoint with `commitment-index` to compare different storage implementations on identical input.

The trace begins with ASCII `UTXOv0`. Each block carries its slot (8 bytes) and change count (4 bytes). Each change carries a packed input (34 bytes) followed by the packed output length (4 bytes) and output bytes. A zero length denotes deletion. Integers use big endian. Inputs are sorted within each block. This is local benchmark data. It contains no authentication or rollback information.
