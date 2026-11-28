# November 28 executable proof seeds

These are uncompiled Lean candidates, separate from the production import graph. Follow the master completion plan. Run `lake env lean dev/inkling-hints/2026-11-28/<file>.lean` one file at a time. If a name or simp form changed, inspect the pinned Mathlib and existing code. A candidate is not a theorem until the local toolchain checks it. Do not import the entire seed directory into the library.

- ProfileCountSeeds: first three inverse/cardinality lemmas for C1. Use them to finish the constant-type finite family count; see companion A.
- OperationalSeeds: generic schedule append, powers, distinct actual kernel costs (C4).
- ScheduleAlgebraSeeds: arbitrary mixed exchange/local schedule square and reset absorption (C3).
- IndexedObservationSeeds: heterogeneous square for C6, only when the square is valid; ordered draw alone is not lumpable.
- check_math.py: independent exact reference and counterexample checks; no repo imports required. Run with Python 3. These do not certify Lean proofs.

Read `docs/planning/proof-strategies/2026-11-28-master-completion-plan.md` for C0–C8, R1–R5 and exact acceptance. The separate A/B/C companions contain mathematical derivations and fallback routes. Preserve previous reviews and avoid overwriting already completed proofs.
