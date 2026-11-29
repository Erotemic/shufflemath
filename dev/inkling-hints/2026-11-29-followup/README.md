# Proof assistance after 0fd514bf637d

Read `docs/planning/proof-strategies/2026-11-29-followup-after-0fd514b.md`.

Run from repo root:

```sh
python dev/inkling-hints/2026-11-29-followup/check_boundary_and_optimizer.py
```

Uses the existing `dev/inkling-hints/2026-11-28-literature/check_new_math.py` scalar evaluator. All other dependencies are Python standard library. Independent exact checks, not Lean proofs. The new boundary-block bound improves the previous certificate's budget but the minimum riffle count remains 66 in the stated bounded one-cut family. The guide also gives concrete proof paths for the general operational exact-TV bound, verified optimizer, literal random-size cut mixture, forward GSR, biased labels, and remaining nondeferred G0–G8 gates. Does not modify production Lean files or harness state.
