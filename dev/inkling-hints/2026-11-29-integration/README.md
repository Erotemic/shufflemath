# Integration hints for snapshot 8eea1f7913b4

Read `docs/planning/proof-strategies/2026-11-29-integration-after-8eea1f7.md`.
This is an additive focused supplement to the current closure guide and acceptance
matrix. It is not a new goal. No Lean code or harness state is overwritten.

Run from repository root:

```
python dev/inkling-hints/2026-11-29-integration/check_physical_cut_assembly.py
```

The checker independently verifies exact small-deck cases for the proposed
integration: 855 positive-mass label words, 71,291 priority samples, 100 prefix
laws, 384 physical protocols, 11,034 selected-pair identities. These checks are
not compiled Lean evidence. They include unequal piles and nonidentity starts,
endpoint handling, biased pullback orientation, and terminal reset TV identity.
The existing 99-card scalar certificate is already in `Optimizer.lean`.
