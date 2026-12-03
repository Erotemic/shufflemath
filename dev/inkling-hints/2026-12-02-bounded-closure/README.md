# Bounded closure assistance (473850d)

Read `docs/planning/proof-strategies/2026-12-02-bounded-closure-after-473850d.md`.
This additive package does not modify existing Lean code, goal state, or planning files.
The guide supersedes the execution order of the previous closure hints only for the
five already-agreed closure deliverables. It is not a new acceptance contract.

From the repository root:

```bash
python dev/inkling-hints/2026-12-02-bounded-closure/check_mixed_exchange.py
python dev/inkling-hints/2026-12-02-bounded-closure/check_mixed_exchange.py --per-card 1 --full 10
```

Uses stdlib and the existing literature_model_checks/optimizer_report modules.
Costs are nonnegative hypothetical integer units. The default search is all ordered
exchange lists of length 0..4 over sizes 24,25,26 and terminal counts 16..23 each.
121 x 64 = 7744 candidates; 6888 pass the sufficient TV certificate, of which
1704 have three exchanges and 5184 four. All-start operational and executable
Lean bridges for the generalized mixed family are still to be proved.

The two runs passed 758 literal subset-row comparisons and 231 mixed-run
shell-uniformity/TV comparisons, checked the compact product TV against the
existing oracle, pinned the existing q3, and verified the six-card scalar.
These are independent exact computations, not compiled Lean theorems.

The repository test directory passed 84 tests and 2564 subtests in the review.
An unscoped pytest run also collects tests of the vendored aiq-lean-formalization-tools
submodule, which require separately installed packages; those are outside this check.
Lean/Lake were unavailable in the review environment. Use the project's actual
Lean build and semantic/axiom audit before accepting completion.
