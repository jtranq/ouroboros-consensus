# Offline commitment measurements

The first mainnet checkpoint of the [two-subtree experiment](https://github.com/jtranq/cardano-consensus-commitments/blob/main/PAIR.md) uses the older four-field Shelley ledger state. This branch runs the same experiment on Consensus 4.1 so the analyser can load that checkpoint with its original decoder. Ledger rules, headers, block production and validation are unchanged.

Include the ledger fork's `experimental/commitments` as a local Cabal package. Build `exe:db-analyser` with the manual `commitment-bench` flag. The default build has no extra dependency.

## Transaction and active stake experiment

Use `--benchmark-ledger-ops` with the in-memory Conway fixture. Leave `CARDANO_COMMITMENT_BENCH` unset for the control. Set it to `pair-tx`, `pair-stake` or `pair-both` and set `CARDANO_COMMITMENT_CSV` to a separate output path to record the enabled components. Each row contains the slot, epoch, elapsed nanoseconds, selected root and the two component roots. Disabled components are blank. Only `pair-both` computes the tagged parent.

The analyser runs the hook after block application and outside the ledger timer. It uses the ledger's ordered transaction IDs and active pool distribution. It builds the first stake tree from the starting tip and replaces it at an epoch change. The hook timer excludes startup and CSV formatting. This forward-only measurement never scans UTxOs. A node that switches forks would also need to restore the stake cache at the intersection.

For paired full ledger replays use `readiness-off` and `readiness-on` with
`CARDANO_COMMITMENT_OUTPUT` set to a new file prefix. Both runs write
`.samples` records containing three unsigned 64-bit big-endian integers
(slot, epoch and elapsed nanoseconds) followed by the transaction, stake and
combined digests. The control writes 96 zero bytes in place of the digests.
The first block starts with an empty cache.

Both runs also write `.pools` with the first active distribution in each
epoch. Each record has a 64-bit epoch, a 64-bit total, a 32-bit count and
that many sorted pairs of raw 28-byte pool ID and 64-bit stake, all big-endian.
Keep zero balances. The timer `replay_ns` covers the complete block loop
including the same diagnostic outputs in both arms. Snapshot loading is
outside the loop. Mainnet blocks have no field to validate. Use these
measurements alongside the separate signed-header experiments.

The `readiness-root` mode uses the same samples, clock and stake cache as
`readiness-on`. It computes the same transaction digest without constructing
a trie for opening proofs. Build with the [root-only ledger
library](https://github.com/jtranq/cardano-ledger/commit/a8b7fab0d7562ef4df1800e7222a1d5aa86bd1ee).
The `readiness-off` control remains available in the same executable.
