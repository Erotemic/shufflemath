# Acceptance checks for the 2026-12-10 operator rejection (fail-first)

Per the operator's binding directive: *"Before attempting the repairs, convert
the operator's counterexamples and outstanding obligations into executable
acceptance checks and typed Lean consumers wherever applicable. Demonstrate
that the new checks fail against the current implementation."*

**Status at HEAD `f5a96e8`: every contract check in this directory FAILS by
design.** The captured output is in `fail_first_evidence.txt` and analyzed in
`docs/planning/reviews/2026-12-10-operator-rejection-acceptance-checks.md`.
These checks are the acceptance gate for the repair: the two Python runners
exit 0 only when the repaired production code satisfies the contract below.
The checks are never weakened to accommodate the implementation; the
implementation must satisfy them.

## Files

| File | Role |
|---|---|
| `driver_current.lean` | One-shot demonstration of the defect against the CURRENT production predicate/fold (`wFeasible` with the externally supplied shared budget `wHistTVBudget`, `gBest` over `witnessDomain`). Emits a `CURDEF` schema. Retires (non-gating) once the repair replaces the defective API. |
| `consumers/optimizer_repair.lean` | Typed consumer + executable driver for the repaired arbitrary-pile optimizer contract (C1–C6, P1–P5 below). References the production module `Shufflemath.FiniteDeck.GeneralOptimizer` (to be created by the repair); fails to compile until then. |
| `consumers/biased_histories.lean` | Typed consumer for obligation O1 (biased independent-history composition + collision proofs). |
| `consumers/correlated_cut_first.lean` | Typed consumer for obligation O2 (actual correlated cut-first physical kernel with forced tails). |
| `consumers/positive_minorization.lean` | Typed consumer for obligation O3 (positive-component minorization). |
| `consumers/robust_certificates.lean` | Typed consumer for obligation O4 (instantiated robust operational certificates; N=4 control). |
| `consumers/periodic_control.lean` | Typed consumer for obligation O5 (compiled balanced periodic control). |
| `check_witness_optimizer.py` | Executable acceptance check: runs the (repaired) optimizer driver, computes ACTUAL histogram TVs with the production evaluator `experiments/histogram_protocol.py`, asserts P1–P5. Exits non-zero against the current implementation. |
| `check_obligations.py` | Executable acceptance check: computes the exact rational pins for O1–O5 from independent first-principles implementations, then requires each typed consumer to COMPILE. Exits non-zero while any consumer fails to compile. |

## Contract properties (optimizer repair) — `check_witness_optimizer.py`

The operator's counterexample: the empty exchange sequence with riffle counts
`(13,13,14)` passes the current `wFeasible` at cost 40 although its actual
histogram TV is `89/90`; because feasibility does not depend on the exchange
sequence, the minimum-cost selection necessarily contains zero exchanges.

- **P1** The zero-exchange candidate `{seq := [], r := (13,13,14)}` is **not**
  feasible under the production predicate.
- **P2** Every candidate accepted by the production fold has **actual**
  histogram TV `< 1/1000` (at the enumerable cutoff `(0,1,14)` this forces
  `acceptedCount = 0`, since every candidate there has actual TV `89/90`).
- **P3** The selected candidate (production fold) has actual histogram TV
  `< 1/1000`; at the operational cutoffs the selection theorem is the typed
  consumer `c_selected_sound` (compiled, not evaluated).
- **P4** The witness candidate remains feasible, with certified budget
  `10351/11796480 < 1/1000`, cost `54`, and actual histogram TV
  `8191/11796480` (the operator-confirmed pin).
- **P5** The production budget is **candidate-specific**: it is computed from
  each candidate's actual ordered exchange sequence. Two candidates with the
  same riffle counts but different exchange sequences receive different
  certified budgets, each equal to `telescope + actualHistTV(seq)` exactly.
  No externally supplied budget is accepted anywhere.

## Obligation pins (O1–O5) — `check_obligations.py`

Exact rational values computed independently (not read from the oracle script)
and pinned; each is paired with a typed Lean consumer that must compile:

- **O1** biased independent histories: collision probability
  `∏_t Σ_a p_t(a)²` (including zero-probability labels) and
  `TV ≤ min(1, choose(N,2) · ∏_t Σ_a p_t(a)²)`, verified by explicit
  enumeration at small instances.
- **O2** correlated cut-first source law (2+2, p=1/2, q=3/4): word masses
  `1100, 0011 → 3/8`; `1001, 0110 → 3/32`; `1010, 0101 → 1/32`;
  TV to the uniform fixed-cut interleaving `= 5/12`; the uniform-interleaving
  reference has TV `3/4` to full uniform on S4 (the source discrepancy must
  NOT be claimed to bound TV to full uniform directly).
- **O3** positive-component minorization: atom bound `≥ 1/a^N`,
  `alpha = eta·N!/a^N > 0`, TV contraction `(1−alpha)^t·TV(mu,U)`.
- **O4** instantiated robust certificates: N=4, split 2/2, k=1, r=s=4:
  actual TV `= 1/3` (literal deck enumeration); product certificate
  `min(1, (1−R/M) + productTV(2,2,4,4)) = 1/3 + 33/1024 = 1123/3072 < 2/5`.
- **O5** compiled balanced periodic control: N=4, m=2, k=2 full exchange =
  membership complement; two-step identity; uniform stationary ("balanced");
  TV from a point mass `= 5/6` at every time (never converges); the
  one-card-swap contrast chain is aperiodic with a positive minorization.

## Running

```bash
cd ~/code/shufflemath
python3 dev/acceptance_20261210/check_witness_optimizer.py
python3 dev/acceptance_20261210/check_obligations.py
```

Both exit non-zero at HEAD `f5a96e8` (fail-first demonstrated, captured in
`fail_first_evidence.txt`). They must exit 0 — without modification — once the
repair lands.