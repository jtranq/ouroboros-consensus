# Offline commitment measurements

The first mainnet checkpoint of the [two-subtree experiment](https://github.com/jtranq/cardano-consensus-commitments/blob/main/PAIR.md) uses the older four-field Shelley ledger state. This branch runs the same experiment on Consensus 4.1 so the analyser can load that checkpoint with its original decoder. Ledger rules, headers, block production and validation are unchanged.

Include the ledger fork's `experimental/commitments` as a local Cabal package. Build `exe:db-analyser` with the manual `commitment-bench` flag. The default build has no extra dependency.

## Transaction and active stake experiment

Use `--benchmark-ledger-ops` with the in-memory Conway fixture. Leave `CARDANO_COMMITMENT_BENCH` unset for the control. Set it to `pair-tx`, `pair-stake` or `pair-both` and set `CARDANO_COMMITMENT_CSV` to a separate output path to record the enabled components. Each row contains the slot, epoch, elapsed nanoseconds, selected root and the two component roots. Disabled components are blank. Only `pair-both` computes the tagged parent.

The analyser runs the hook after block application and outside the ledger timer. It uses the ledger's ordered transaction IDs and active pool distribution. It builds the first stake tree from the starting tip and replaces it at an epoch change. The hook timer excludes startup and CSV formatting. This forward-only measurement never scans UTxOs. A node that switches forks would also need to restore the stake cache at the intersection.
