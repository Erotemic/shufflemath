# Implementation ledger — human-time-optimal shuffle planner

Goal: `docs/planning/goals/2026-12-15-human-time-optimal-shuffling.md`
(scaffold: `docs/planning/proof-strategies/2026-12-15-human-time-planner.md`).
Baseline `55face78f7e7` + operator scaffold commit `afaa53f`. The accepted
2026-12-03 ledger (`final-repository-acceptance.md`) and its evidence are
historical foundation, untouched except cross-references.

Statuses: `TODO` / `IN_PROGRESS` / `DONE` (with actual executable evidence:
commands run, values observed). A `DONE` row cites real runs, never a
theorem inventory alone. Unresolved lower-bound gaps stay visible.

Independent reference calculations run and passing at baseline (all PASS):
`python3 dev/human_shuffle_planner/check_reference.py` — exact tiny cost
crossover, literal forward-GSR marginals, ideal pair survival, finite
two-round coupling, randomized-count routing controls, robust identity
failure, RNG routing witnesses N=100..1000, fixed-routing N=500 witness with
global support lower bound 76 riffles / 228 s.

## Work packages

| Row | Package | Status | Evidence |
|---|---|---|---|
| H0 | Action/profile/result schema + plan interpreter | DONE | `experiments/human_shuffle/{profile,actions}.py`; v1 profile schema with restricted exact expression language, provenance tags, never-zero costs; interpreter validates capacities/conservation/final layout and prices every suboperation exactly. 12 interpreter/profile tests in `tests/test_human_shuffle_planner.py` pass. |
| H1 | Exact small-deck oracle + exact minimum-time search over full grammar | DONE | `experiments/human_shuffle/{tv,oracle}.py`; Dijkstra over (layout, full rational law) with literal forward-GSR semantics. 11 tests pass, including all goal-supplied tiny controls matched against `dev/human_shuffle_planner/reference.py` (fast 2s/1-3 control; slow crossover 3s/2-3; limit-2 exclusion control; cap-one; n=1; `<=`-at-eps; just-below-eps fallback 4s/7-48). `forward_noise` matches the reference for s=1..6. |
| H2 | Scalable ideal feasible incumbents + compact certificate verifier | TODO | |
| H3 | Scalable exclusion + anytime actual-TV optimizer | TODO | |
| H4 | Usable CLI/API + large-deck matrix (§4 of the goal) | TODO | |
| H5 | Defect model: envelopes, retries, robust optimality | TODO | |
| H6 | Profile input/measurement + human-facing examples | TODO | |

## Design decisions (frozen as implemented)

- **Operation models are separate and never mixed in one certificate.**
  `ideal` = deterministic positional split/stack/repartition + GSR-only
  randomness. `randomized_counts` = explicit priced `sample_counts`
  opt-in (separate certificates, separate lower-bound rules: the
  deterministic-support bound does NOT apply there).
- **Exact arithmetic everywhere** (`fractions.Fraction`); seconds scale to
  integer ticks when a knapsack/search needs integers; no floating threshold
  decisions (chi-square comparisons are exact rationals).
- **Costs are profile-required, never defaulted to zero.** Missing cost for
  an action the plan uses is a validation error.
- **TV certificates are intervals** `[L_tv, U_tv]` on actual full-deck TV;
  `OPTIMAL` requires both a feasible incumbent at cost C and an exclusion
  certificate for every cheaper legal plan in the declared grammar/model.
- Profiles reuse the illustrative schema shape of
  `dev/human_shuffle_planner/profiles.synthetic.json` but are versioned
  production objects (`PLANNER_SCHEMA_VERSION`), with explicit provenance
  (synthetic/measured/estimate) and never fabricated measurements. Raw
  timing observations stay in the existing `experiments/timing_schema.py`
  v1 store; the planner consumes derived/profile data only.

## Executable examples log

- 2026-12-15 — `python3 -m unittest tests.test_human_shuffle_planner`
  (23 tests): **OK**. Covers H0 schema/interpreter and H1 oracle against
  the reference controls. Notable observed values: ctl-fast optimum 2s with
  TV 1/3; ctl-slow optimum 3s TV 2/3 via cut+riffle(2)+stack; eps=1/3-1/100
  optimum 4s TV 7/48 (two 3-pass riffles); reference `exact_tiny` limit-2
  control returns None and the production oracle agrees under matched
  parameters.