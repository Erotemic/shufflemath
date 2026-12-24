# Ledger history, 2026-12-15 to 2026-12-24 (frozen)

> Current status: [`human-time-planner-ledger.md`](human-time-planner-ledger.md). Numbers below are superseded.

> **Project status: NOT COMPLETE** (independent audit at `23e3143`, 2026-12-18:
> [`reviews/2026-12-18-acceptance-audit.md`](reviews/2026-12-18-acceptance-audit.md)).
> The definition of done is in [`docs/GOAL.md`](../GOAL.md): `OPTIMAL` (gap 0,
> machine-checked against production semantics) for every N and profile,
> demonstrated at the headline sizes including N = 500. Keep this headline table
> current; it is the primary progress metric. The complete nonstop work program
> (phases A/B/C, deprioritized items, binding rules) is in
> [`planning/goals/2026-12-18-nonstop-optimality-campaign.md`](planning/goals/2026-12-18-nonstop-optimality-campaign.md).
>
> | Headline (reference profile, ideal model) | Certified L | Certified U | U/L | Status |
> |---|---|---|---|---|
> | N=500, eps=1/1000 | 285 s | 4672 s | ~16.4x | BOUNDED; U = Plancherel trace certificate, **damped residual** (p=10, 4 routes, passes/phase [122,180,210,210,210]; bound = `weightedTelescope` product form, Shufflemath/Perturbation.lean; paper proof + exact Python, Lean pending — addendum 40; supersedes flat-residual 5041 s (addendum 18); planner legacy routing family still 230496 s); L = charged-cuts adjacency bound 285 s (9 cuts, 4042 pass gaps; **paper proof + exact Python, Lean pending**, addendum 39) — subsumes deck-support knapsack 228 s (per-card 330 s bound REFUTED 2026-12-22, addendum 16) |
> | N=500, eps=1/100 | 264 s | 3435 s | ~13.0x | BOUNDED; U = Plancherel trace certificate, **damped residual** (p=10, 3 routes, passes/phase [140,180,173,180]; `weightedTelescope` form; paper proof + exact Python, Lean pending — addendum 40; supersedes flat-residual 3528 s (addendum 18); legacy family 190476 s); L = charged-cuts bound 264 s (support knapsack + 9 cuts/stacks; paper proof + exact Python, Lean pending, addendum 39) |
> | N=200, eps=1/1000 | 102 s | 1134 s | ~11.1x | BOUNDED; U = Plancherel trace certificate, **damped residual** (p=4, 3 routes, passes/phase [64,80,82,84]; `weightedTelescope` form; paper proof + exact Python, Lean pending — addendum 40; supersedes flat-residual 1188 s (addendum 18); legacy family 23564 s); L = charged-cuts adjacency bound 102 s (3 cuts, 1425 pass gaps; paper proof + exact Python, Lean pending, addendum 39) — subsumes dyadic-granularity 78 s and deck-support knapsack 75 s |
> | N=200, eps=1/100 | 87 s | 927 s | ~10.7x | BOUNDED; U = Plancherel trace certificate, **damped residual** (p=4, 3 routes, passes/phase [48,64,64,65]; `weightedTelescope` form; paper proof + exact Python, Lean pending — addendum 40; supersedes flat-residual 984 s (addendum 18); legacy family 18956 s); L = charged-cuts bound 87 s (support knapsack + 3 cuts/stacks; paper proof + exact Python, Lean pending, addendum 39) |
> | N=1000, eps=1/1000 | 607 s | 24016 s | ~39.6x | BOUNDED; U = Plancherel trace certificate, **damped residual** (p=20, 7 routes, passes/phase [280,460,460,460,460,460,460,460]; `weightedTelescope` form; **paper proof + exact Python, Lean pending** — addendum 40; supersedes flat-residual 24556 s (addendum 18); hook-length dimension bound; legacy family 1705276 s); L = charged-cuts adjacency bound 607 s (19 cuts, 8651 pass gaps; paper proof + exact Python, Lean pending, addendum 39) — subsumes deck-support knapsack 513 s (per-card 1260 s bound REFUTED 2026-12-22, addendum 16) |
> | N=1000, eps=1/100 | 589 s | 19738 s | ~33.5x | BOUNDED; U = Plancherel trace certificate, **damped residual** (p=20, 6 routes, passes/phase [380,380,394,400,400,380,380]; `weightedTelescope` form; paper proof + exact Python, Lean pending — addendum 40; supersedes flat-residual 19744 s (addendum 18); hook-length dimension bound; legacy family 1417156 s); L = charged-cuts bound 589 s (support knapsack + 19 cuts/stacks; paper proof + exact Python, Lean pending, addendum 39) |
> | N=99, eps=1/1000 | 43 s | 445 s | ~10.3x | BOUNDED; U = Plancherel trace certificate, **damped residual** (p=2, 3 routes, passes/phase [24,37,37,37]; `weightedTelescope` form; paper proof + exact Python, Lean pending — addendum 40; beats the deterministic-99 exchange family 482 s and the Lean-proved 148-riffle protocol cost; the exchange family itself remains Lean-certified (`deterministic99Family148_cost_and_tv`, 2026-12-19)); L = charged-cuts adjacency bound 43 s (1 cut, 622 pass gaps; paper proof + exact Python, Lean pending, addendum 39) |
> | N=99, eps=1/100 | 37 s | 296 s | ~8x | BOUNDED; general two-pile family (A3, 2026-12-21): split (50,49), k=25, X=2, three (15,15) phases, exact TV 0.00987 <= 1/100; interpreter-priced 296 s (damped Plancherel candidate 313 s does not beat it); general Lean theorem pending; L = charged-cuts bound 37 s (support knapsack + 1 cut/stack; paper proof + exact Python, Lean pending, addendum 39) |
> | N=52, eps=1/100 | 22 s | 269 s | ~12.2x | BOUNDED; general two-pile family (A3, 2026-12-21): split (8,44), k=7, X=2, r=(11,16), exact TV 0.00908 <= 1/100; interpreter-priced 269 s (was 2656 s); general Lean theorem pending; L = charged-cuts adjacency bound 22 s (1 cut, 248 pass gaps; paper proof + exact Python, Lean pending, addendum 39) |
> | N=52, eps=1/1000 | 22 s | 418 s | ~19.0x | BOUNDED; U = Plancherel trace certificate, **damped residual** (p=2, 3 routes, passes/phase [22,36,34,34]; `weightedTelescope` form; paper proof + exact Python, Lean pending — addendum 40; beats the two-pile family 434 s (A3, split (7,45), k=6, X=3)); L = charged-cuts adjacency bound 22 s (1 cut, 275 pass gaps; paper proof + exact Python, Lean pending, addendum 39) |
> | N=100, eps=1/100 | 40 s | 305 s | ~7.6x | BOUNDED; L = charged-cuts adjacency bound 40 s (1 cut, 546 pass gaps; paper proof + exact Python, Lean pending, addendum 39; subsumes support knapsack 33 s; per-card bound 12 s REFUTED); general two-pile family (A3, 2026-12-21): split (50,50), k=25, X=2, r=(15,16), exact TV 0.00819 <= 1/100; interpreter-priced 305 s (was 3892 s at eps=1/1000; damped Plancherel candidate 307 s does not beat it); general Lean theorem pending |
> | N=100, eps=1/1000 | 43 s | 442 s | ~10.3x | BOUNDED; U = Plancherel trace certificate, **damped residual** (p=2, 3 routes, passes/phase [22,38,36,38]; `weightedTelescope` form; paper proof + exact Python, Lean pending — addendum 40; beats the two-pile family 482 s (A3, split (50,50), k=25, X=3)); L = charged-cuts adjacency bound 43 s (1 cut, 630 pass gaps; paper proof + exact Python, Lean pending, addendum 39; subsumes support knapsack 33 s; per-card bound 18 s REFUTED) |
> | N=6, eps=1/100 | 9 s | 24 s | ~2.7x | BOUNDED (exact oracle not completed) |
> | N<=4 | — | — | 1 | OPTIMAL |
>
> Headline, size-dependent profile (`size_dependent_example`, ideal model):
>
> | Instance | Certified L | Certified U | U/L | Status |
> |---|---|---|---|---|
> | N=503 cap=47, eps=1/100 | 492.9 s | 7327.22 s | ~14.9x | BOUNDED; U = Plancherel trace certificate, **damped residual** (p=11, 3 routes, passes/phase [216,217,209,209]; `weightedTelescope` form; paper proof + exact Python, Lean pending — addendum 40; priced with the FIXED route stack costs (guide 2 §3: first chunk lands on the empty destination, later chunks stack on the cumulative size), which corrects the underpriced addendum-18 7305.2 s; hook-length dimension bound cuts routes 5→3, legacy family 425616.48 s); L = charged-cuts bound 492.9 s (support knapsack + 10 cuts/stacks; paper proof + exact Python, Lean pending, addendum 39) — subsumes deck-support knapsack 921/2 s (per-card 6713/10 s bound REFUTED 2026-12-22, addendum 16) |
> | N=503 cap=47, eps=1/1000 | 535.9 s | 9878.27 s | ~18.4x | BOUNDED; U = Plancherel trace certificate, **damped residual** (p=11, 4 routes, passes/phase [176,247,242,250,250]; `weightedTelescope` form; paper proof + exact Python, Lean pending — addendum 40; FIXED route stack pricing; beats flat-residual 10231.7 s (addendum 18) even after the pricing correction; hook-length dimension bound cuts routes 5→4, legacy family 514248.813 s); L = charged-cuts adjacency bound 535.9 s (10 cuts, 4056 pass gaps; paper proof + exact Python, Lean pending, addendum 39) |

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
| H2 | Scalable ideal feasible incumbents + compact certificate verifier | PARTIAL (audit 2026-12-18: the goal's "existing Commander families" are not reused — the Lean-proved deterministic two-pile certificate is absent from the planner; the routing certificate has no Lean link to `route_fixed`) | `experiments/human_shuffle/routing.py` + `route_fixed` ideal-model action. chi2 / macro-q / overlap-table / E[chunks] formulas match the reference exactly on the witness grid (13 tests). **N=500, eps=1/1000:** deterministic search over p=10..64, r=1..20 reproduced the reference witness as the family optimum (p=10, r=16, 133 macros, TV ≤ 0.000914944, 250076 s) but the sparse cyclic overlap topology (2026-12-15) improved the family optima to **190476 s at eps=1/100 (was 204956) and 230496 s at eps=1/1000 (was 250076)** (p=10, r=16, 138/167 macros, 50-cell cyclic pair-cover tables, q=0.0756, interpreter-verified, LB unchanged at 228 s — gap OPEN); randomized-count routing (opt-in) finds p=10, r=18, chi2 = 3.09e-6 → TV ≤ 0.0008792 (dyadic upper), expected 1579.23 s, worst 1581 s. Analytic exploration costs are interpreter-verified on the winning plans. `finite_macro_q` cross terms are now exact integer arithmetic over a shared 2^big denominator (bit-identical results; N=100 family search 156 s → 11.6 s, N=500 177 s → 70 s). **All-pairs certificate (2026-12-17):** with the chain-free `(1-q)^t` bound (`--all-pairs`; DP-verified + measured at calibration scale, NOT the proven bound — chained `(n-1)(1-q)^t` stays the fallback; see 2026-12-17 entries) the family incumbents improve to **121476 s at eps=1/1000** and **81456 s at eps=1/100** (p=10, r=16, 88/59 macros, cyclic q=0.0756 table), LB unchanged at 228 s. |
| H3 | Scalable exclusion + anytime actual-TV optimizer | IN_PROGRESS | `experiments/human_shuffle/bounds.py`: exact support/knapsack bounds match the reference (N=500, eps=1/1000: 76 ticks = 228 s); profile-priced knapsack gives 228 s (reference profile) and 2289/5 = 457.8 s (size-dependent profile) at N=500, eps=1/1000. **Dyadic-granularity bound (operator-specified, 2026-12-15):** `dyadic_granularity_lower_bound(m, D) = r(m-r)/(mD)` (`r = D mod m`) is exact and tight (brute-force equality on all compositions for small m,D); `dyadic_first_bad_bits` + `dyadic_pass_exclusion` convert bit granularity into a time LB — one forward-GSR pass on s cards consumes exactly s fair bits, so plans with cost < (T+1)·p_min have ≤ T passes and B ≤ T·cap bits. Reproduced the operator's N=6 control (D=4096 → TV ≥ 217/5760 > 1/100 → the [9, 24] s interval) and lifted N=4 eps=1/1000 L from 6 to 12 s. **Lean formalization (2026-12-15, commit fbc3f30):** `Shufflemath/HumanTimeDyadic.lean` proves the bound at full generality over the outcome set — `tv_ge_of_masses_dyadic`: any `Dist` on `Fintype.card alpha` points with masses in `{k/D}` has `TV(mu, uniform) ≥ r(m-r)/(mD)`, `r = D mod m`, via `posPart_exchange` + `sum_posPart_ge` (well-founded induction on ∑kᵢ²) + `tv_eq_sum_max`; builds quiet in `lake build Shufflemath`, no sorry, no new axioms. First planner-ladder theorem that scales to any deck size without recomputation. **Sharpness (2026-12-15):** `dyadic_bound_is_tight` — for every nonzero outcome count `m` and denominator `D`, the balanced mass vector on `Fin m` (`r = D mod m` heavy coordinates `D/m + 1`, `m - r` light coordinates `D/m`) is a law with `{k/D}` masses whose TV distance from uniform is *exactly* `r(m-r)/(mD)` (via `sum_balanced_eq` + `sum_posPart_balanced` + `max_zero_div_sub_inv`); the bound is now a theorem-level equality at every deck size, subsuming the small-case brute-force check. Entropy bound implemented as an explicitly-auxiliary (inexact, margin-declared) diagnostic — exclusion claims use only exact bounds. `tv_interval` exact. Remaining: projection/marginal exclusion for gap closure — foundational increments landed 2026-12-17: the exact single-card position marginal of the single riffle law at arbitrary deck size (`Shufflemath/FiniteDeck/SingleRiffleMarginal.lean`), and the general position kernel + composition theorem for arbitrary permutation types (`Shufflemath/FiniteDeck/PositionKernel.lean`: N²-entry single-card projection, K(convOf μ ν) = K_ν·K_μ, K(W^t) = K_W^t, deterministic/localization instantiations, t-pass riffle kernel = M^t as a corollary of composition; see log), and the projected TV exclusion with the uniform position-marginal crux and the boxed riffle-family lower bound (`Shufflemath/FiniteDeck/ProjectionTVExclusion.lean`: `TV(μ, U) ≥ ½ Σ_y |P_μ(x,y) − 1/N|` for every law and start position, factorial-free via a swap-bijection reindexing, specialized to the t-pass riffle law as a certified exclusion on `M^t`; see log). |
| H4 | Usable CLI/API + large-deck matrix (§4 of the goal) | DONE | `experiments/human_shuffle/planner.py` + `experiments/human_shuffle_plan.py` CLI with OPTIMAL/BOUNDED/NO_PLAN_WITHIN_BUDGET vocabulary, exact rational JSON evidence, replayable actions. **Incumbent update (operator, 2026-12-15):** the operator independently evaluated the production GSR law — eight full-deck riffles give exact TV 0.007779662314 at 24 s, eleven give 0.000972492932 at 33 s. Verified against our production law as exact rationals (17107658349/2199023255552 and 70075500881517/72057594037927936) and both are minimal pass counts (t=7 → 0.0156 > 1/100; t=10 → 0.00194 > 1/1000). Wired in as the exact single-pile pass-count incumbent path (`oracle.exact_single_pile_min_passes`): **N=6 eps=1/100 → U=24 s, interval [9,24]** (dyadic LB; was 39 s), **N=6 eps=1/1000 → U=33 s [9,33]** (was 51 s), **N=4 eps=1/1000 → U=33 s [12,33]** (was 45 s; 11 passes, exact TV 2446677/2^32). **Lean kernel verification (2026-12-15):** `Shufflemath/FiniteDeck/ExactPassTV.lean` kernel-`decide`s the N=4 11-pass forward word-model deviation identity (`dev = 481036271616`, D=2^44, M=24; TV `2446677/2^32`) with no `sorry`/`native_decide`/new axioms, via a flat gather-form mass-vector pass; the s=6 8-pass identity (TV `17107658349/2^41`) is kernel-infeasible with this representation (~10^3× the comparison budget) and stays oracle-verified. The 3-hour N=6 oracle rerun was **stopped on operator order** (not extended); the rows were upgraded by exact pass counting + the dyadic bound instead. **§4 matrix** (`docs/planning/matrix-results/2026-12-15/{matrix.json,matrix.md}`): 40 rows, zero errors — OPTIMAL (exact oracle, gap 0) N=1..4 at eps=1/100 and N=1..4 at eps=1/1000 (N=4 eps=1/1000 closed 2026-12-15 by the completed limit-33 integer-mass search: 33 s optimal, exact TV 2446677/2^32); BOUNDED with honest [L,U] gaps elsewhere; 500-card headline ideal U=190476 s (eps=1/100) / 230496 s (eps=1/1000), L=228 s (gaps OPEN, unexcluded domain documented below); N=503 cap=47 both models; N=50 (=cap) and cap=1 controls (cap=1 honestly NO_PLAN_WITHIN_BUDGET); slow-riffles/slow-handling/size-dependent profiles; randomized-count opt-in rows with separate certificates and no mixed bounds. **A BOUNDED row with an open gap is not completion of the optimization objective**; the fallback clause records evidence status only. The uncapped exact oracle remains computationally intractable at N=4 eps=1/1000 and N=6 (failure to certify ≠ proof of infeasibility); oracle improvements (integer shared-denominator masses, cached transitions, admissible pruning, progress reporting) are the next step before any prolonged search. |
| H5 | Defect model: envelopes, retries, robust optimality | IN_PROGRESS | `experiments/human_shuffle/defects.py`: exact identity-failure TV `1/2 ((1+delta)/2)^r` reproducing the reference robust control (27/250 at delta=1/5, r=3; eps=1/10 needs 4 vs 3 passes); exact delta=0 reduction verified against the literal 2-card riffle law for r=0..7; envelope `eta=delta+(1-delta)beta`, Dobrushin recurrence, retry economics `1/p`, declared `DefectSpec` provenance. `experiments/human_shuffle/robust.py`: defect-aware robust time optimizer over the routing families via minorization contraction (`TV <= (1-beta)^t`, `beta = ((1-delta)*alpha_min)^p`, exact-rational macro-count search with exact verification); objectives `nominal_time` (robust quality at nominal time) and `retry_expected_time` (defect-free beta, expected `1/(1-delta)` per-pass charge, no finite worst case — declared); delta=0 delegates exactly to the ideal planner (reduction proven by test). 8 + 10 tests. Lean formalization of the soundness lemma: `Shufflemath/HumanTimeMinorization.lean` — `eq_uniform_of_minorization`, `apply_mass_ge_minorization`, `tv_apply_le_of_minorization` (TV(mu K, U) <= 1 - b), `tv_run_le_of_minorization` (TV(mu K^n, U) <= (1-b)^n under uniform stationarity; b=1 case forces K z = U pointwise) over exact rational masses; builds clean in `lake build Shufflemath`. Defect-model lower bound `robust_time_lower_bound`: a t-pass script's law is a mixture over defect patterns (`|supp| <= 2^t S_t`), so the ideal knapsack with doubled riffle supports bounds ANY robustly feasible plan; 4 tests (pattern factor, monotonicity vs ideal, feasible-plan respect). Observed at N=500 (reference profile): robust 222 s at both eps=1/100 and 1/1000 vs ideal 228 s — the pattern factor costs at most ~2 riffles. **Robust optimizer at N=500, eps=1/1000, delta=1/5** (`docs/planning/matrix-results/2026-12-15/robust-n500.json`): `nominal_time` BOUNDED p=10 (10x50), r=18, 64 macros, 23040 riffles, TV <= ~9.887e-4 (exact rational, 533751/533761-bit certificate), canonical **128036 s**; `retry_expected_time` BOUNDED p=10, r=24, **1 macro**, 480 riffles, TV <= ~7.299e-4, canonical 2396 s, expected **2756 s** (retry factor 5/4 per pass; geometric retries have no finite worst case). Both are BOUNDED, not optima: the robust lower bound is 222 s, so the defect-model gap [222, 128036] (nominal) is open like the ideal one. Search made feasible by two fixes this session: `log1p` macro-count estimate (exact-power crawl for small beta) and the exact `macro_count_floor` prune (families priced at a rigorous lower bound on t before any exact power). |
| H6 | Profile input/measurement + human-facing examples | DONE | `experiments/human_shuffle/profile_input.py` + `experiments/human_shuffle_profile_from_timing.py` CLI: declared timing-store action mapping (`local`->riffle, `cut_resplit`->cut and `block_swap`->move_chunk as declared conservative upper bounds; `uniform_swap`/`protocol` deliberately unmapped), aggregation rules (successes only, first block = warm-up, per-attempt division by `completed_count`, median rounded UP to 1/60 s tick, technique separation), `estimate` provenance citing the source store. 12 tests incl. CLI roundtrip and an end-to-end estimate-profile plan (n=2 oracle: OPTIMAL 18 s, TV 1/128). Human-facing worked example: `docs/planning/human-time-planner-example.md` — synthetic timing store -> derived profile (riffle 13/2 s, cut 11/4 s medians) -> actual CLI runs (n=4 OPTIMAL 91/2 s gap 0; n=50 BOUNDED 299/2 s, knapsack LB 65/2 s, gap reported), status vocabulary and defect-aware extension documented; all data labeled synthetic. |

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

- 2026-12-15 — **N=6 eps=1/100 limit-24 oracle search: stopped, interval
  stays OPEN.** The rewritten integer-mass oracle ran 6430 s (1.84M pops,
  2.44M states, heap 0.6M) without reaching a first feasible pop at cost
  24, and was **stopped by the harness under system memory pressure** —
  not by exhaustion.  No conclusion about optimality of the 24 s
  incumbent follows: failure to certify within a budget is not a proof
  of infeasibility, and the row remains BOUNDED [9, 24] s.  The search
  was not restarted (memory may still be short).
- 2026-12-15 — **Integer cross-term evaluation of the coupling
  certificate.** Profiling the N=100/eps=1/1000 family search showed
  `finite_macro_q` dominated its runtime (135 s of 156 s, 33M Fraction
  operations). Since `uniform_component(s, r)` always has denominator
  2^(r·s), the cross terms were rewritten as exact integer sums over a
  shared 2^big denominator (`_uniform_parts` lru_cache; one Fraction
  conversion per pair). Results are **bit-identical** to the Fraction
  version (the reference-matching test suite passes unchanged), and the
  family searches speed up 13x (N=100: 156 s → 11.6 s) to 2.5x (N=500:
  177 s → 70 s). This is what makes the 500-card topology searches and
  matrix recomputes cheap enough to run routinely.
- 2026-12-15 — **N=4 eps=1/1000 is OPTIMAL 33 s (gap closed).** The
  rewritten integer-mass oracle (shared-denominator masses, cached
  permutation transitions, admissible bit-deficit/support prunes, progress
  reporting; 5.6x speedup on the N=4 eps=1/100 control, 18.6s -> 3.3s,
  identical results) completed the limit-33 search in 1868.5s (7.1M pops,
  10.4M states): first feasible pop at cost 33 with the 11-pass incumbent's
  exact TV 2446677/2^32.  The horizon equals a certified feasible
  incumbent cost, so every script of cost <= 33 is decided: the [12,33]
  interval collapses to **OPTIMAL 33** (matrix row updated, planner re-run
  1975.9s, evidence in
  `docs/planning/matrix-results/2026-12-15/exact-search-log.jsonl`).
- 2026-12-15 — **Topology search improves the 500-card incumbents.**
  `finite_macro_q` is now table-generic and `cyclic_overlap_tables`
  enumerates sparse pair-cover routing tables (difference-set-covering
  subsets S of Z_p; every pile pair shares a destination; cyclic symmetry
  gives column sums).  For the 10x50 family the search finds tables with
  50 physical cells vs the dense 100 (route 210s vs 460s per round) at
  q=0.0756 vs 0.0945: **N=500 eps=1/100 incumbent 190476 s (was 204956,
  -7.1%) and eps=1/1000 230496 s (was 250076, -7.8%)**, interpreter-
  verified, LB unchanged at 228 s (gap ~835x/1011x, still OPEN).  The
  gap to the lower bound is unresolved search in both directions; the
  coupling certificate remains the scaffold's intentionally-loose upper
  bound.
- 2026-12-15 — **Exact overlap-TV measurement tool + disclosed bug.**
  `dev/human_shuffle_planner/measure_overlap_tv.py` propagates the overlap
  protocol as an exact integer-mass rational law to measure how loose the
  `(n-1)(1-q)^t` certificate is at small n.  A first sweep's outputs were
  **invalidated**: the tool failed to advance the per-pile offset between
  riffle loops (every pile's passes were applied at positions [0, s)), so
  its "bound refuted at n=8" reading was an artifact.  The corrected
  protocol now agrees **exactly** with an independent brute-force
  enumeration of all physical word streams (new regression tests in
  `tests/test_overlap_tv_measurement.py` share no code with the tool);
  the routing mirror was also verified against
  `actions.apply_action("route_fixed")` semantics.  **Corrected
  measurements (partial coverage — sweeps were stopped by harness memory
  pressure before completion):** the coupling certificate is **not
  refuted** at any measured instance, but it is **very loose**: exact TV
  reaches 1/100 at t=3 where the `(n-1)(1-q)^t` certificate requires
  t=33–187 (n=9 p=3 s=3 r=4: t*=3 vs 33, TV ratio ~129x at t*; n=8 p=2
  s=4 r=3: 3 vs 187, ~660x; n=8 p=2 s=4 r=4: 3 vs 41, ~2090x).  The
  n=10 p=2 s=5 instances hit the 500k support cap at t=1 (honestly
  unresolved, not evidence).  Implication: the 500-card certified times
  (190476/230496 s) are dominated by certificate looseness — measured
  ~13x in macro count at small n — which quantifies the scaffold's
  pair-DP-with-finite-kernels direction (§D) as the largest available
  lever; measurement is evidence about looseness, never a certificate.
- 2026-12-15 — **§4 matrix complete** (`docs/planning/matrix-results/2026-12-15/{matrix.json,matrix.md}`,
  40 rows, zero errors): OPTIMAL (exact oracle, gap 0) N=1..4 at eps=1/100
  and N=1..3 at eps=1/1000; BOUNDED with honest [L,U] gaps elsewhere.
  Headline N=500 eps=1/1000 ideal: U=250076 s (p=10, r=16, 133 macros —
  reproduces the reference witness exactly), L=228 s, gap OPEN.
  Randomized-count opt-in N=500 eps=1/1000: expected 1579.23 s with its own
  dyadic bound (2027400828896573/2^81), never mixed with the ideal
  certificate. N=503 cap=47 both models; N=50 (=cap) control; cap=1 control
  honestly NO_PLAN_WITHIN_BUDGET (no legal riffle, nothing mixes);
  slow-riffles/slow-handling N=52 rows; size-dependent 503 rows show the
  cost-regime change (LB 921/2 s vs 228 s). Randomized-count rows carry no
  lower bound: the deterministic-support bound does not apply in that model.
  N=4 eps=1/1000 is a BOUNDED row (U=33 s by exact single-pile pass
  count, L=12 s by dyadic exclusion; interval [12,33] — see the
  incumbent-update entry below): the uncapped exact oracle is
  computationally intractable at that threshold (>50 min CPU with no end
  in sight), so the row reports the certified pass-count/family status
  instead of hanging the matrix.
- 2026-12-15 — Exact-oracle attempts beyond the tractable cutoff, and
  the operator-ordered incumbent update. **N=4 eps=1/1000:** the uncapped
  (layout, full rational law) Dijkstra ran >50 min CPU with no end in
  sight. **N=6 eps=1/100 (§4 lists this row for the exact oracle):** the
  cost-bounded oracle (limit = 39 s family incumbent) exhausted a 45-minute
  cap; a 3-hour best-effort rerun was started and then **stopped on
  operator order** — the timeout was not extended. The rows were upgraded
  instead by (a) the operator-evaluated production GSR law, verified exact
  here: 8 whole-deck passes give TV 17107658349/2199023255552 =
  0.007779662314 (24 s) and 11 passes give 70075500881517/72057594037927936
  = 0.000972492932 (33 s), both minimal pass counts; and (b) the
  dyadic-granularity lower bound: <= 2 passes consume <= 12 fair bits, and
  every 1/4096-multiple law on 720 outcomes has TV >= 496*224/(720*4096) =
  217/5760 > 1/100, so >= 3 passes are needed: **N=6 eps=1/100 is
  BOUNDED [9, 24] s and eps=1/1000 is BOUNDED [9, 33] s; N=4 eps=1/1000
  is BOUNDED [12, 33] s** (11 passes, TV 2446677/2^32). The unexcluded
  domains are correspondingly [9,24), [9,33), [12,33): optimality stays
  OPEN for these rows, and failure to certify within an oracle budget is
  not a proof of infeasibility. Exact oracle OPTIMAL results remain
  verified for N<=4 (eps=1/100) and N<=3 (eps=1/1000) plus the H1
  reference controls; the oracle now searches under the pass-count cost
  horizon, which keeps its first-feasible-pop optimality argument intact.
- 2026-12-15 — Lean kernel verification of the N=4 exact-TV identity
  (`Shufflemath/FiniteDeck/ExactPassTV.lean`, new module + aggregator
  import): the 11-pass forward word-model law on a four-card deck is
  carried as a flat `List Nat` mass vector over the 24-permutation
  enumeration (`Equiv.permsOfList`), and one pass is applied in gather
  form (`newmass[j] = ∑_{i,w} [enum[i] ∘ σ_w = enum[j]] · mass[i]`),
  which is kernel-reducible where the functional convolution (24^11
  terms) is not. `dev4 law11 = 481036271616` (D = 2^44, M = 24) is
  proved by kernel `decide` — no `sorry`, no `native_decide`, no new
  axioms — and `norm_num` converts it to the exact TV `2446677/2^32`,
  matching the oracle value above. Honest ceiling: the same construction
  at s=6 (720 permutations, 64 words, 8 passes, dev 3153283586887680 =
  TV 17107658349/2^41) is not kernel-`decide`able with this
  representation (≈ 720²·64 ≈ 3·10^7 comparisons per pass, ~10^3× the
  N=4 budget, plus O(s!) list indexing); it remains oracle-verified.
  Scaling the Lean verification to s ≥ 6 needs O(1)-indexing (arrays /
  precomputed transition table) and/or `native_decide` — future work,
  not claimed here.
- 2026-12-15 — H5 robust optimizer N=500 evidence run (delta=1/5,
  eps=1/1000, reference profile, `robust-n500.json`): nominal_time
  BOUNDED 128036 s canonical (p=10, r=18, 64 macros, TV <= ~9.887e-4);
  retry_expected_time BOUNDED expected 2756 s (p=10, r=24, 1 macro,
  TV <= ~7.299e-4, factor 5/4/pass, no finite worst case). Robust
  lower bound 222 s — defect-model gap open, like the ideal one.
- 2026-12-15 — H5 defect-model lower bound observed: `robust_time_lower_bound`
  (support knapsack with the 2^t defect-pattern factor folded into every
  riffle's support) gives **222 s** at N=500 for both eps=1/100 and
  eps=1/1000 (reference profile; 74 riffles x 3 s), versus the ideal-model
  knapsack's 228 s (76 riffles). The bounds are never mixed with the
  randomized-count model. 14 robust tests pass
  (`python3 -m unittest tests.test_human_shuffle_robust`).
- 2026-12-15 — **Unexcluded cheaper domain (N=500, eps=1/1000, ideal
  model)** per the goal's fallback clause. The incumbent is 250076 s.
  Exact exclusion currently proves every plan with cost **< 228 s**
  infeasible (support knapsack: TV ≤ eps requires support ≥ (1−eps)·500!,
  each legal riffle multiplies support by at most 2^50 − 50, so ≥ 76
  riffles are needed, and 76 riffles cost ≥ 228 s under the reference
  prices). **Unexcluded:** every plan with cost in [228, 250076) s except
  the enumerated balanced-pile overlap-routing families (p = 10..64,
  r = 1..20 searched exhaustively; p = 1 single-pile infeasible since
  500 > cap = 50). No plan outside that enumerated family — in
  particular no unbalanced deterministic grammar, no interleaved
  cut/riffle schedules, no larger-p-count families (p > 64) — is
  excluded by any executed computation. Closing this domain requires
  projection/marginal exclusion beyond support counting; ideal-model
  optimality therefore stays OPEN with this exact statement.
- 2026-12-15 — H2/H3 headline runs: deterministic N=500 eps=1/1000 search
  (118 s) → p=10 r=16, 133 macros, 42560 riffles, TV ≤ 0.000914944,
  250076 s (matches reference witness; family search over p=10..64,
  r=1..20 found nothing cheaper). Randomized N=500 eps=1/1000 (3.2 s) →
  p=10 r=18, chi2 = 3.09229e-6, TV ≤ 0.0008792, expected 1579.23 s,
  worst 1581 s. Support knapsack lower bound for the same instance: 228 s
  (ideal model) — the deterministic/ideal gap [228, 250076] stays OPEN.
- 2026-12-15 — `python3 -m unittest tests.test_human_shuffle_planner`
  (23 tests): **OK**. Covers H0 schema/interpreter and H1 oracle against
  the reference controls. Notable observed values: ctl-fast optimum 2s with
  TV 1/3; ctl-slow optimum 3s TV 2/3 via cut+riffle(2)+stack; eps=1/3-1/100
  optimum 4s TV 7/48 (two 3-pass riffles); reference `exact_tiny` limit-2
  control returns None and the production oracle agrees under matched
  parameters.- 2026-12-16 — **General integer-mass TV theorem landed**
  (`Shufflemath/IntegerMassTV.lean`, in the `lake build Shufflemath`
  aggregator): for any finite nonempty type `α` (`M = |α|`) and integer
  masses `k : α → Nat` with positive total `D = ∑ x, k x`,
  `tv_of_integer_masses` proves `Dist.tv (k/D) uniformDist
  = (∑ x, |M·k x − D|) / (2·M·D)` via `HumanTime.tv_eq_sum_max`, the
  pointwise rescaling `max 0 (k/D − M⁻¹) = (|M·k − D| + (M·k − D))/(2·M·D)`,
  and the vanishing signed-deviation sum. This generalizes the pointwise
  scalar algebra of `EulerianBridge.tv_pullLaw_uniform` to arbitrary `α`:
  it is a bridge from any integer mass vector to `Dist.tv`, not an
  identification of a vector with a physical shuffle law. Built quiet, no
  sorry/new axioms.
- 2026-12-16 — **Word-model descent structure (numerical, pre-Lean):**
  the t-pass forward word law on `Perm (Fin s)` is descent-constant in
  `des(π⁻¹)` (not `des(π)`) with masses `C(2^t + s − 1 − d, s) / 2^(ts)`,
  verified for `(s,t) ∈ {(4,1),(4,2),(4,3),(4,5),(5,3),(6,2),(6,8)}` by
  direct convolution; it is the inversion-pushforward of `pullLaw(2^t)`
  (same mass multiset hence same TV, different distribution — the
  pack-stable-sort identification is FALSE for s=4). Consequently the
  executable scalars `ExactTV.localTVNum n (2^t)` reproduce the word-model
  deviation for the pins: N=4 t=11 → 481036271616 (TV 2446677/2^32),
  N=6 t=8 → 3153283586887680 (TV 17107658349/2^41), N=6 t=11 →
  103330530579849707520 (TV 70075500881517/2^56). The open Lean content
  is the correspondence theorem itself (descent-constancy with Eulerian
  masses for the word law), which then feeds `tv_of_integer_masses`.
- 2026-12-16 — **Word-destination permutation is a bijection at every deck
  size** (`Shufflemath/FiniteDeck/WordDestEquiv.lean`, in the aggregator):
  `wordDestFn_injective` proves injectivity by finite-set cardinality only —
  prefix-count monotonicity (`card_filter_lt_mono`, `card_filter_lt_self`:
  the i-prefix plus `i` sits inside the j-prefix) separates same-label
  symbols, and opposite labels land on opposite sides of the cut;
  `wordDestFn_bijective` gets bijectivity from finiteness and
  `wordDestEquiv` packages it with `Equiv.ofBijective`.
  `word_pass_mass_preserved`: the one-pass map `d ↦ d ∘ σ_w` on orderings is
  right multiplication by a permutation, so **any** mass function's total is
  preserved — structural mass conservation for every pass and deck size, no
  enumeration, no sorry/new axioms. This is the structural foundation the
  t-pass Eulerian correspondence (Task 3) can build on.
- 2026-12-16 — **Scalable exact-TV pins for large label alphabets**
  (`ExactTV.lean`, regression section): `Nat.choose` unfolds to Pascal
  recursion, so plain kernel `decide` cannot evaluate fibers
  `choose(a+n-1-d, n)` past the recursion-depth budget (fails at
  `choose 2053 6`). Rewriting each fiber through Mathlib's
  `Nat.choose_eq_descFactorial_div_factorial` turns it into a depth-`n`
  product of GMP literals, after which every remaining scalar (Eulerian
  rows, `Finset.sum`, powers) is kernel-cheap: `localTVNum 4 2048 =
  481036271616`, `localTVNum 6 256 = 3153283586887680`,
  `localTVNum 6 2048 = 103330530579849707520` all compile by
  `simp only [localTVNum, labelFiberNum,
  Nat.choose_eq_descFactorial_div_factorial]` + `decide` in seconds,
  independently re-verified against a closed-form Eulerian-number Python
  computation. This is the scalable route the directive asked for:
  polynomially many arithmetic operations instead of per-word enumeration;
  the word-law→Eulerian correspondence theorem remains the open Lean
  content (documented in the previous entry).
- 2026-12-16 — **One-pass cut/mash = GSR(2) rank shuffle, every deck size**
  (`Shufflemath/FiniteDeck/WordSinglePassGSR.lean`, in the aggregator):
  `word_single_pass_eq_rankEquiv (hn : 0 < s) (w : Fin s → Bool) :
  wordDestEquiv s w = rankEquiv s 2 hn (wordLabel s w)`, where `wordLabel`
  sends R-symbols to label 1 and L-symbols to 0. Proof: pointwise
  `Equiv.ext`; per label case, `keyBelow` is a key-set identity — for an
  R-symbol the disjoint union of all L-positions and the R-positions before
  it (cardinalities `cutOf`, `rCount`), for an L-symbol exactly the L-
  positions before it (`lCount`) — matching the two branches of
  `wordDestFn_val`. This is the `t = 1` base case of the scalable Eulerian
  program (the `t`-pass descent-constant mass formula is the `GSR(2^t)`
  label law, numerically verified; the `t ≥ 2` pointwise correspondence
  remains open — naive accumulated-label packings are numerically
  falsified, see above). No sorry, no new axioms.
- 2026-12-16 — **Law-level t=1 correspondence to production `Dist.tv`**
  (`Shufflemath/FiniteDeck/SingleRiffleLaw.lean`, in the aggregator; plus
  `tv_gsrPermutationLaw_uniform` in `EulerianBridge.lean`):
  `singleRiffleLaw s` (uniform-word-law pushforward through `wordDestEquiv`)
  equals `PermutationLaw.gsrPermutationLaw s 2` as distributions — the label
  map `wordLabel` is the pointwise `Bool ≃ Fin 2` bijection
  (`Equiv.piCongrRight`, uniform-preserving via `map_bijective_uniformDist`),
  and the maps agree pointwise by `word_single_pass_eq_rankEquiv`.
  `tv_gsrPermutationLaw_uniform` gives the exact semantic TV of the GSR rank
  law itself (descent-class masses grouped through `σ ↦ σ.symm`, the
  inversion companion of `tv_pullLaw_uniform`). Chaining both with
  `localTV_eq_tv_pullLaw` yields, for every `0 < s`,
  `Dist.tv (singleRiffleLaw s) uniform = localTVNum s 2 / localTVDen s 2`,
  and the numeric instance `tv_singleRiffleLaw_four : ... = 1/2`
  (`localTVNum 4 2 = 384`, `localTVDen 4 2 = 768`, both `by decide`;
  matches the hand-computed fiber masses 104+88+176+16). The one-riffle
  word law is now tied end-to-end to the executable scalar bridge with no
  sorry and no new axioms; `t ≥ 2` pointwise correspondence remains the
  open content.
- 2026-12-16 — **General t-pass correspondence: the t-fold riffle law is
  GSR(2^t), every deck size, every pass count**
  (`Shufflemath/FiniteDeck/WordRiffleEuler.lean`, in the aggregator):
  `powConv_singleRiffleLaw_eq_gsrPermutationLaw (hn : 0 < s) (t : Nat) :
  powConv (singleRiffleLaw s) t = PermutationLaw.gsrPermutationLaw s (2^t) _ hn`.
  The composition engine is the law-level GSR convolution
  `gsr_conv : conv (gsrLaw s b) (gsrLaw s a) = gsrLaw s (a*b)`, derived from
  `BinaryStableSort.conv_pullLaw` by transporting through the `symm`
  anti-homomorphism (`perm_symm_mul`, `mass_map_symm`,
  `distProductFinsupp_map_symm_prod`, `conv_map_symm`) with injectivity of
  the `symm` pushforward (`map_symm_injective`). The induction is then
  trivial: base via `gsrPermutationLaw_a1`, step via `powConv_succ'` +
  `gsr_conv` + `gsr_congr` (parameter congruence by `subst` and proof
  irrelevance — needed because the anti-homomorphism forces the product
  order `2 * 2^t`, which is not defeq to the pow-iota form `2^t * 2` of
  `2^(t+1)`). Exact-TV corollaries at arbitrary pass count:
  `tv_powConv_singleRiffleLaw_uniform` (the Eulerian descent sum at
  parameter `2^t`, polynomially many arithmetic operations) and
  `tv_powConv_singleRiffleLaw_eq_localTV`
  (`Dist.tv = localTVNum s (2^t) / localTVDen s (2^t)`, the executable
  scalar bridge). Numeric pin at production scale:
  `tv_powConv_singleRiffleLaw_four_eleven :
  Dist.tv (powConv (singleRiffleLaw 4) 11) uniform = 2446677 / 2^32`,
  tying the convolution law to the kernel-checked `dev4_law11 =
  481036271616` deviation of `ExactPassTV`. No sorry, no new axioms. The
  Eulerian route the operator prioritized is now complete for all `t`:
  exact TV of `t` riffles on any deck, closed form, no enumeration.
- 2026-12-16 — **Kernel-verified pass-count minimality for the
  single-pile riffle** (`Shufflemath/FiniteDeck/RifflePassOptimality.lean`,
  in the aggregator). The oracle-verified pass counts of the H4 incumbent
  row are now Lean theorems about the convolution law. Two structural
  ingredients, both deck-size-free and noise-law-free:
  **Haar stationarity** `conv_uniformDist_right : conv U W = U` for any law
  `W` (via `convAsApply`, the uniform row mass, the kernel row mass
  `mass (K W j) z = mass W (j⁻¹ * z)`, and a left-translation fiber
  bijection `Finset.sum_bij`), and **uniform-target contraction**
  `tv_conv_right_uniform_le : tv (conv P W) U ≤ tv P U` for any preceding
  law (rewrite the target as `conv U W`, then the unconditional
  `Dist.kernel_contraction` of the permutation-action kernel). Induction on
  the pass count gives antitonicity `tv_powConv_singleRiffleLaw_antitone_of_le`
  and its executable-scalar form `rifflePassTV_antitone`. The minimality
  predicate `riffleMinPasses s t eps` is discharged from two boundary
  scalars by `riffleMinPasses_of_boundary` (antitonicity propagates the
  `t-1` failure to every smaller pass count). Three new large-`a` pins in
  `ExactTV` (descFactorial closed form, kernel `decide`):
  `localTVNum_6_128 = 98529259898880`, `localTVNum_6_1024 =
  3229073524010926080`, `localTVNum_4_1024 = 60129509376`. Headlines:
  `riffleMinPasses_six_eps100 : riffleMinPasses 6 8 (1/100)` (TV(8) =
  0.0077797 ≤ 1/100 < TV(7) = 0.015558), `riffleMinPasses_six_eps1000 :
  riffleMinPasses 6 11 (1/1000)` (TV(11) = 0.00097249, TV(10) = 0.0019450),
  `riffleMinPasses_four_eps1000 : riffleMinPasses 4 11 (1/1000)` (TV(11) =
  2446677/2^32 = 0.00056966, TV(10) = 0.0011393) — matching the oracle
  pass counts and the operator's independently-evaluated production-law
  values. This upgrades the H4 note that the s=6 8-pass deviation was
  "kernel-infeasible with the flat gather representation, oracle-verified
  only": through the Eulerian descFactorial route the boundary numerators
  are kernel-cheap, so minimality itself is kernel-verified. No sorry, no
  new axioms.
- 2026-12-17 — **Exact single-card position marginal of the single riffle
  law, every deck size** (`Shufflemath/FiniteDeck/SingleRiffleMarginal.lean`,
  new module + aggregator import): `singleRiffleLaw_singleCard_position_marginal
  (s : Nat) (x y : Fin s)` proves
  `Dist.mass ((singleRiffleLaw s).map (fun d => d x)) y
  = (C(x,y) : Rat)/2^(x+1) + (C(s-1-x, s-1-y) : Rat)/2^(s-x)`,
  guard-free via `Nat.choose` zero semantics. This is the foundational
  exact-projection fact of the H3 projection/marginal-exclusion direction
  (the F2 "cheap exact projections" toolkit): structural in the deck size
  `s`, no finite-example enumeration. The formula was independently matched
  against the literal word-model marginal (`#{w : wordDestFn s w x = y}/2^s`
  by direct enumeration) for **all x, y and every s = 1..8** in exact
  rational arithmetic before formalization. Proof structure: law-level
  reduction `singleRiffleLaw s = (uniformDist (Fin s → Bool)).map
  wordDestEquiv` (rfl through the t=1 correspondence), per-word fiber mass
  `(2^s)⁻¹` via `Dist.map_mass_eq_univ_fiber`, then the destination fiber
  `{w // wordDestFn s w x = y}` splits on the last symbol
  (`card_split_bool`) into the L-branch counted by `card_words_lCount` and
  the R-branch counted by `card_words_destR`; both counting theorems are
  inductions on the deck size driven by the `Fin.snoc` word decomposition,
  with backbone `card_words_cutOf` (cut-count fibers are binomial:
  `#{cutOf n = y} = C(n,y)`) and the suffix-zero recursion
  `suffixZeros_snoc_castSucc`, bridged by `cutOf_add_rCount_eq`. No sorry,
  no new axioms; `lake build Shufflemath` quiet; the marginal formula check
  and the gate `./dev/verify_next_phase.sh` (GATE_EXIT=0) re-run at landing.
- 2026-12-17 — **General position-transition kernel and composition theorem,
  arbitrary permutation type; repeated riffles as a corollary**
  (`Shufflemath/FiniteDeck/PositionKernel.lean`, new module + aggregator
  import): `posMatrix μ x y = Dist.mass (μ.map (fun σ => σ x)) y` — the
  position kernel of a distribution on `Equiv.Perm α` as an `α × α` rational
  matrix: the exact single-card projection with **N² entries, not N!**, for
  arbitrary `α`, scaling structurally with deck size and never enumerating
  permutations. Main theorems: the composition law
  `posMatrix_convOf : posMatrix (convOf μ ν) = posMatrix ν * posMatrix μ`
  (Fubini over the independent pair; the order reversal is the group action
  `(a * b) x = a (b x)` — as a forward position map the right factor, sampled
  from `ν`, applies first; independently confirmed in exact rational
  arithmetic on random S₃/S₄ laws: entrywise equality with the reversed
  product failing); row-stochasticity `posMatrix_row_sum`; iteration
  `posMatrix_convOfPow : posMatrix (convOfPow W t) = posMatrix W ^ t`;
  deterministic-operation instantiation `posMatrix_pointMass` (point masses
  — cuts, routing, transfers, recombinations — act as 0-1 matrices); the
  support-localization lemma `posMatrix_of_forall_mass_fixes` (if the support
  of μ fixes every position outside S, the kernel row at x ∉ S is the
  identity — the structural seed for embedded local riffles); the single-riffle
  closed form `posMatrix_singleRiffleLaw` (inherited from
  SingleRiffleMarginal); and t-fold riffle iteration **as a corollary of the
  general composition theorem**, not isolated machinery
  (`posMatrix_powConv_singleRiffleLaw`), with the production-protocol
  correspondence `posMatrix_gsrPermutationLaw_pow`: the kernel of the exact
  t-pass riffle law `PermutationLaw.gsrPermutationLaw s (2^t)` equals `M ^ t`
  for `M` the single-riffle closed-form kernel. No sorry, no new axioms;
  `lake build Shufflemath` quiet (new module zero warnings). This is the base
  layer of the projection hierarchy; next increment: projection-based TV
  exclusion (data processing under the position observation, boxed lower bound
  `TV(μ_σ, U) ≥ max_x ½ Σ_y |P_σ(x,y) − 1/N|`) and its use as a lower-bound
  relaxation over cost-bounded protocol families.
- 2026-12-17 — **Projected total-variation exclusion: uniform position-marginal
  crux, boxed lower bound, riffle-family specialization**
  (`Shufflemath/FiniteDeck/ProjectionTVExclusion.lean`, new module + aggregator
  import): turns the position kernel into a certified exclusion tool via the
  data-processing inequality. Crux `uniformPerm_position_marginal`: the
  position marginal of the uniform law on `Equiv.Perm α` is the uniform law on
  `α`, proved **factorial-free** — the fiber masses of the pushforward are all
  equal because the involution `ρ ↦ Equiv.swap y z * ρ` carries `{σ | σ x = y}`
  bijectively onto `{σ | σ x = z}` (an `Equiv` built from `swap_swap`, reindexed
  with `Equiv.sum_comp`), and a constant mass summing to 1 over `N` positions is
  `N⁻¹` everywhere; no `N!` enumeration, scales structurally. Boxed exclusion
  `posMatrix_tv_ge`: for every law `μ` on `Perm α` and start position `x`,
  `TV(μ, uniform) ≥ ½ Σ_y |posMatrix μ x y − (card α)⁻¹|`, via
  `Dist.tv_map_contraction` + the crux + definitional unfolding of `Dist.tv` to
  the `ℓ¹`/2 vector distance — a single-row, `N`-entry necessary condition for
  deck uniformity. Riffle specialization `posMatrix_gsr_tv_ge`: for the exact
  t-pass riffle law `PermutationLaw.gsrPermutationLaw s (2^t)` the kernel is
  `M ^ t` (`posMatrix_gsrPermutationLaw_pow`), giving a certified TV lower bound
  depending only on the `s × s` matrix `M ^ t`, not the `s!` permutations — the
  projected evaluator that rejects candidate riffle counts whose certified
  marginal bound already exceeds the target `ε`. The module docstring records
  the rejection-vs-pruning distinction (the box excludes a *complete* law;
  pruning a partial protocol needs the infimum over legal continuations within
  the remaining budget — the next increment) and the carried cyclic-rotation
  limitation. No sorry, no new axioms; `lake build Shufflemath` quiet (new
  module zero warnings); gate `./dev/verify_next_phase.sh` GATE_EXIT=0.
- 2026-12-17 — **Projected-evaluator demonstration: certified riffle-pass
  exclusion** (`experiments/human_shuffle/projection.py`, new module + package
  registration): exact-rational implementation of the `ProjectionTVExclusion`
  box. Builds the single-riffle position kernel `M[x,y] = C(x,y)/2^(x+1) +
  C(s-1-x,s-1-y)/2^(s-x)` (row sums verified = 1), forms `M^t` by repeated
  squaring, and evaluates `max_x (1/2) sum_y |(M^t)[x,y] - 1/s|` — all in
  `fractions.Fraction`, never enumerating `s!` permutations. Result: the bound
  halves per pass, so the projected evaluator certifies a minimum of **6 riffle
  passes at eps=1/100** and **9 at eps=1/1000**, *uniformly across deck sizes
  s = 4, 5, 6, 8* (the per-pass halving is local binomial structure, not deck
  size). Consistent with data processing — weaker than full-deck TV (s=6, t=7:
  bound 0.0039 vs. known full TV 0.0156) but still validly excludes low-pass
  protocols, and it scales to deck sizes where full-deck TV is intractable.
  This is the exclusion side of increment 2; next is projected optimization as
  a lower-bound relaxation (infimum over legal continuations within the
  remaining budget), then the two-card / pile-membership projections.
- 2026-12-17 — **Projected optimization as a lower-bound relaxation**
  (`Shufflemath/FiniteDeck/ProjectedOptimization.lean`, new module + aggregator
  import): turns the position projection into a lower-bound relaxation for the
  minimum-time program via data processing. `posMarginal_tv_le_tv`: the position
  marginal of a deck law is no closer to uniform than the deck law (data
  processing under the "where did the card at position x end up?" observation).
  `full_feasible_subset_projected`: the full-deck feasible set (deck law within
  `eps`) is a subset of the projected feasible set (position marginal within
  `eps`). `projected_min_time_le_full_min_time`: the minimum cost over the
  projected-feasible protocols is a lower bound on the minimum cost over the
  full-deck-feasible protocols — computing the cheaper projected minimum-time
  certifies a valid lower bound on the full-deck minimum-time without solving
  the full-deck problem. `cost_bounded_family_excluded`: the whole-family
  exclusion — if every protocol in a family has a position marginal more than
  `eps` from uniform, the entire (cost-bounded) family is infeasible at once.
  `min_image_le_of_subset`: the minimum-cost monotonicity lemma under Finset
  inclusion powering the relaxation. The docstring records the carried
  rejection-vs-pruning distinction (per-family/per-law certificates; pruning a
  partial protocol needs the infimum over legal continuations) and the
  cyclic-rotation limitation (the projected minimum-time is a lower bound, not
  an equality). No sorry, no new axioms; `lake build Shufflemath` quiet (new
  module zero warnings); gate `./dev/verify_next_phase.sh` GATE_EXIT=0. Next:
  the search-level relaxation (infimum over legal continuations within the
  remaining budget), then two-card / pile-membership projections.
- 2026-12-17 — **Two-card position projection and its TV exclusion box**
  (`Shufflemath/FiniteDeck/TwoCardProjection.lean`, new module + aggregator
  import): lifts the single-card position projection to the joint two-card level
  — the next layer of the projection hierarchy, a strictly stronger necessary
  condition with `N²`-ish state and no `N!` enumeration. `twoPosMass μ p q (c,c')
  = Dist.mass (μ.map (fun σ => (σ p, σ q))) (c,c')` is the joint position marginal
  of the cards at two distinct positions. `offDiagPairMass` packages the uniform
  two-card target — uniform over ordered distinct pairs (mass `1/(N(N-1))`), zero
  on the diagonal (an injective deck never repeats a card), reusing
  `TwoPositionLaw.twoPositions_uniform_law` and `diag_fiber_empty`.
  `uniformDeck_twoPos_mass`: the uniform deck's two-card marginal is exactly
  `offDiagPairMass`. `twoPosMass_tv_ge`: the two-card TV exclusion box
  `TV(μ, uniform) ≥ ½ Σ_{(c,c')} |twoPosMass μ p q (c,c') − offDiagPairMass N (c,c')|`
  via the same data-processing route (`Dist.tv_map_contraction` on the
  two-position observation) — stronger than the single-card box, since the
  two-card marginal sees correlations the single-card marginal is blind to. The
  docstring records the carried limitation (two-card marginals still cannot
  characterize full-deck mixing; the cyclic-rotation limitation applies a
  fortiori). No sorry, no new axioms; `lake build Shufflemath` quiet (new module
  zero warnings); gate `./dev/verify_next_phase.sh` GATE_EXIT=0. Next: evaluate
  practical impact on the small-deck exact controls and the 99/100/500-card
  instances (increment 5), and the search-level relaxation.
- 2026-12-17 — **Practical-impact evaluation of the projection hierarchy
  (increment 5)** (`experiments/human_shuffle/projection_impact.py`, new
  module; no new theorem — it measures the increment-2/3/4 boxes with exact
  rational arithmetic). For the `t`-pass forward-GSR riffle law from the ordered
  deck it computes, at every `t`, the exact full-deck TV, the strongest order-1
  (single-card) and order-2 (two-card) position-marginal bounds, and verifies
  the data-processing chain `order-1 <= order-2 <= full-deck` at `s=4,5,6`
  (all assertions pass). Measured findings: **(1)** the two-card box is strictly
  stronger than the single-card box at every pass (e.g. `s=6, t=1`: 0.604 vs
  0.432), confirming `TwoCardProjection` sees pair correlations; **(2)** of the
  two order-1 observations — "where does card `c` go" (A) vs "what card sits at
  position `x`" (B, the `posMatrix` convention) — A is uniformly the stronger,
  and the committed `projection.py` kernel computes the *weaker* B (sound, but
  not strongest); the strongest order-1 bound is `max(A,B)`, and A is just
  `posMatrix` of the inverse deck law (derivable from existing theorems, so no
  new Lean is needed); **(3)** kernel-only scaling (both order-1 observations
  read off the `s x s` kernel power, no `s!` enumeration): the strongest
  order-1 bound reaches `eps=1/1000` after **11 / 12 / 13 / 13 / 14 / 14 passes
  for `s=8 / 16 / 32 / 64 / 99 / 100`** — essentially deck-size independent
  (`O(1)`, at most logarithmic creep), while the
  full-deck certified lower bound grows with the deck (support/knapsack
  reachability: 76 riffles / 228 s at `N=500`, cap 50); exact kernel powers are
  feasible through `s=100` (each `t<=15` sweep takes minutes) but not
  `s=500`; **(4)** on small decks the box is
  nearly tight for *pure riffles* (`s=6, eps=1/1000`: box demands 10 passes,
  full-deck needs 11). **Conclusion:** every position marginal is a pushforward,
  so its TV is `<=` the full-deck TV — the boxes can only certify exclusion of a
  complete riffle protocol whose marginal already exceeds `eps`, and can never
  certify more than the full-deck TV itself. They therefore do **not** raise the
  binding full-deck certified lower bound (the marginal mixes in `O(1)` passes
  while the full deck needs support reachability that grows with `N`); the
  projection machinery is a riffle-family exclusion / lower-bound-relaxation
  device (`ProjectedOptimization.projected_min_time_le_full_min_time`), and the
  `~1000x` N=500 gap `[228 s, 230496 s]` is not closed from this side — the
  live lever is the feasible upper bound. No sorry / no Lean change; Python
  arithmetic exact throughout.
- 2026-12-17 — **§D2 first bounded step: exact finite-kernel pair-coupling
  calibration** (`dev/human_shuffle_planner/calibrate_pair_coupling.py`, new
  tool; `tests/test_pair_coupling_calibration.py`, 7 tests / 17 subtests;
  evidence `docs/planning/matrix-results/2026-12-17/pair-coupling-calibration.json`).
  Decomposes the coupling certificate's looseness into two measured factors:
  (conservative formula vs exact-kernel survival DP) and (DP vs exact
  full-deck TV).  For 12 instances (n=8..20, p=2..4, s=3..5, r=2..5) the
  tool computes the exact survival DP of the scaffold's §D2 coupled pair —
  shared per-pile mode coins, conjugated same-pile coalescence at
  `alpha = (a)_s/a^s`, cross-pile shared uniform draws, residual moves
  through exact card-map kernels `K1`/`K2` of
  `R = (Q - alpha*H)/(1-alpha)` — alongside the closed-form
  `(n-1)(1-q)^t` bound and, where `n! <= 500k`, the literal exact-TV
  trajectory from an incremental propagator.  Kernel convention pinned by
  test: the batch law `Q` is **not inverse-symmetric** at `s >= 4` (`s=4,
  r=3`: `Q((2,0,3,1)) = 1/16` but `Q((1,3,0,2)) = 0`), so `K1`/`K2` are
  read off `sigma^{-1}` marginals; reading them off `sigma` evolves the
  pair with the wrong dynamics.  Soundness assertions pass at every
  instance and horizon: pointwise `Q >= alpha/s!` (a-shuffle min-mass floor,
  so `R` is a genuine law), kernel row normalization, and
  `s_max(t) <= (1-q)^t` (the coupling implies the formula's coalescence
  rate).  The tests pin kernel semantics against from-scratch word
  enumeration sharing no code, `route_perm` against the protocol route, the
  incremental TV propagator against `protocol_exact_tv`, and the chain
  `exact_TV(t) <= (n-1)*s_max(t)` against literal TV.  **Decomposition
  (eps=1/100; eps=1/1000 qualitatively identical):** the exact DP beats the
  formula by **2.8x-11.8x** in macro count, with the gap widening as `q`
  shrinks (`q=0.0021`, n=20: the formula demands 3646 macros while the DP
  is unresolved at 48 — a >76x ratio lower bound; `q=0.0176`: 11.8x;
  `q=0.184`: 2.8x) — no clean single-parameter law, which is why the DP is
  instance-specific computation rather than a refined closed form.  The DP
  remains **3.3x-8.0x** looser than exact TV wherever TV is measurable
  (`n <= 9`): e.g. `n=9 p=3 s=3 r=3` t_dp=17, t_bound=68, t_exact=4;
  `n=8 p=2 s=4 r=4` 10/41/3.  **§D scaling decision:** the DP is a real but
  bounded UB improvement, not a gap-closer — the coupling family is
  inherently several-fold looser than exact TV (survival decays ~0.6-0.67
  per macro while exact TV decays ~2-3x faster per macro over the measured
  window, plus the `(n-1)` triangle factor).  Scaling it to the N=500
  witness (p=10, s=50, r=16, q=0.0756) is blocked by kernel computability:
  `s=50` gives `Q` a `50!`-size support (enumeration infeasible; this run
  covers `s <= 5`), and the tracked pair is not Markov on its own (each
  pass's cut depends on every card's label), so the scaffold's "exact joint
  movement" kernels have no identified closed form.  Projected payoff if
  structural kernels ever become tractable: ~4-8x on the certified UB from
  comparable-`q` ratios (230496 s -> ~3x10^4-5x10^4 s), still ~130-240x
  above L=228 s.  Recorded as a quantified, verified instrument for the
  small/mid regime; witness-regime scaling stays an open structural-kernel
  research step, and the dominant lever on the [228 s, 230496 s] gap remains
  elsewhere.  No Lean change; exact rational arithmetic throughout.
- 2026-12-17 — **Uniform-component decomposition of the fair a-shuffle
  (§D2 Route 2, first Lean increment)** (`Shufflemath/FiniteDeck/UniformComponent.lean`,
  new module + aggregator import): the scaffold's named next step — "reuse
  `PositiveMinorization` but strengthen its atom bound to `C(a,s)/a^s`" —
  proved at full generality over deck size. `pullLaw_atom_bound_choose`:
  every atom of the pullback stable-sort law is at least
  `C(a,n)/a^n` (the Eulerian multiplicity `C(a+n-1-descents, n)` is weakest
  at `n-1` descents; one `Nat.choose_le_choose` step past
  `pullLaw_atom_bound`'s `1/a^n`). `uniformComponentAlpha n a =
  (n!·C(a,n))/a^n = (a)_n/a^n` (`uniformComponentAlpha_eq_descFactorial`),
  with `uniformComponentAlpha_lt_one` for `2 <= n <= a` (via a new
  `descFactorial_lt_pow` induction). `residualComponent_row_mass`: every
  residual row has constant mass `1/N!`, so
  `uniformComponentAlpha_smul_residualComponent_row` gives the exact
  decomposition identity `alpha·mass(H x) σ = C(a,N)/a^N`, and
  `aShuffleKernel_atom_uniform` / `aShuffleKernel_ge_uniformComponent`
  strengthen the row minorization to `mass(Q x) σ >= C(a,N)/a^N`.
  `aShuffleResidualKernel` is the normalized residual `R = (Q − alpha·H)/
  (1 − alpha)` as an honest `Dist.ofFun` kernel (nonnegativity from the row
  bound above; row sums to one since `Q`, `H` rows each sum to one and
  `alpha < 1`), with `aShuffleUniform_decomposition` recovering
  `Q = alpha·H + (1−alpha)·R` pointwise. `aShuffleResidualBase` +
  `aShuffleResidualKernel_row_eq_map` prove the scaffold's state-independence
  claim: `R x` is the single base law `R(refl)` mapped by `p |-> p.trans x`
  — exactly the property the cross-block coupling needs to draw the same
  residual permutation on both decks. `aShuffleKernel_preserves_uniform`,
  `residualComponent_preserves_uniform`, and
  `aShuffleResidualKernel_preserves_uniform`: the uniform law is stationary
  for all three kernels (the last by linearity over the two stationary
  components). This is the scalar foundation the §D2 `q` expression
  multiplies per block; the pair-survival DP, the `<= N-1` transposition
  decomposition, and the final `TV <= min(1, (N-1)(1-q)^t)` remain future
  increments of the coupling-certificate track. No sorry, no new axioms;
  `lake build Shufflemath` quiet (new module zero warnings); gate
  `./dev/verify_next_phase.sh` GATE_EXIT=0 (450 Python tests OK).

**Transposition distance and chain telescoping (§D2 coupling track, second
Lean increment)** (`Shufflemath/FiniteDeck/TranspositionDistance.lean`, new
module + aggregator import) — the purely combinatorial half of the coupling
chain the scaffold's §D1 triangle-inequality step needs.
`swap_decomposition_aux` inducts on a support-cardinality bound: a
permutation with `support.card <= m` is a product of at most `m - 1`
transpositions (`Equiv.Perm.IsSwap`), the step peeling `swap i (σ i)` for a
moved point `i` (the support of `swap i (σ i) * σ` is contained in
`σ.support.erase i`; `σ ≠ 1` forces `2 <= σ.support.card` since `i` and
`σ i` are both moved, which keeps the truncated-subtraction arithmetic
honest at `m = 1`). `exists_swap_decomposition` specializes to
`support.card <= N`, giving `<= N - 1` swaps for every permutation of
`Fin N`. `exists_swap_chain_of_list` (list induction, `Fin.cons` chain) and
`exists_swap_chain` then join any two permutations `x`, `y` by a chain
`z 0 = x, …, z k = y`, `k <= N - 1`, every step a right-multiplication
`z (i+1) = z i * τ` by one transposition — via `σ = x⁻¹ * y`.
`tv_le_sum_chain` is the telescoping half: `Dist.tv (z 0) (z (last k)) <=
∑ i, Dist.tv (z i.castSucc) (z i.succ)` by induction with `Dist.tv_triangle`
along `Fin.sum_univ_castSucc`. These are exactly the D1 chain's triangle
inequality and transposition-count lemmas in Lean form; the remaining
increments are the one-transposition coupling inequality (via
`tv_maps_le_mismatch`), the pair-survival `q` estimate, and the averaging
against the stationary uniform. No sorry, no new axioms; `lake build
Shufflemath` quiet (new module zero warnings); gate
`./dev/verify_next_phase.sh` GATE_EXIT=0 (450 Python tests OK).

**Uniform averaging against a stationary law (§D2 coupling track, third
Lean increment)** (`Shufflemath/UniformAveraging.lean`, new module +
aggregator import) — the averaging step the scaffold's §D1 closes the chain
with ("averaging the other start against U, which is stationary"). 
`Dist.tv_apply_le_sum` is mixture convexity with the reference in the first
slot, `tv ref (apply μ K) <= ∑ s, μ s * tv ref (K s)`, the mirror of
`TotalVariation.mixtureTV_le` transported through `tv_eq_tvFinsupp` and
`Dist.tv_comm`. `FiniteKernel.apply_compPow_eq_of_stationary` iterates
stationarity: `apply ν K = ν -> apply ν (compPow K n) = ν` (induction over
`compPow_succ` and `apply_comp`). `tv_run_pointMass_le_sum_avg` is the
averaging step itself: for any stationary `ν`,

`TV(run K t (δ_x), ν) <= ∑ y, ν y * TV(run K t (δ_x), run K t (δ_y))`,

by rewriting `ν = apply ν (compPow K t)` (stationarity), applying
first-slot convexity to `K := compPow K t`, and identifying
`compPow K t y = run K t (δ_y)` via `run_compPow` + `apply_pointMass`.
`tv_run_pointMass_le_avg_uniform` specializes the weights to
`GSR.uniformDist` (`mass_uniformDist`: every point mass is
`(Fintype.card α)⁻¹`), giving the plain average.
`FiniteDeck.aShuffleKernel_tv_run_pointMass_le_avg` instantiates at the fair
a-shuffle (`aShuffleKernel_preserves_uniform` supplies stationarity) with
`Fintype.card (Deck N) = N!` (`Fintype.card_perm`, `Fintype.card_fin`):

`TV(run (aShuffleKernel N a) t (δ_x), U) <= (N!)⁻¹ * ∑ y : Deck N, TV(ρ_x, ρ_y)`.

With `exists_swap_chain` (`<= N - 1` transposition steps) and a
one-transposition coupling bound `s`, the D1 chain now reduces to
`TV(δ_d H_seq, U) <= min (1, (N-1) * s)`; the remaining increments are the
one-transposition coupling inequality (via `tv_maps_le_mismatch` and the
pair-survival DP), the `q` estimate, and the final assembly. No sorry, no
new axioms; `lake build Shufflemath` quiet (new module zero warnings); gate
`./dev/verify_next_phase.sh` GATE_EXIT=0 (450 Python tests OK).

**Per-step contraction through the uniform component (§D2 Route 2, 2026-12-17)**
(`Shufflemath/FiniteDeck/UniformContraction.lean`, new module + aggregator
import) — a purely algebraic contraction that bypasses the coupling machinery
for the fair a-shuffle.  Key observation: a common-randomness coupling never
merges for the permutation-action kernel (`x_t = W∘x`, `y_t = W∘y`, equal iff
`x = y`); all merging comes from the uniform component, whose rows are
identical.  Concretely, `card_deck : Fintype.card (Deck N) = N!` plus the
existing `residualComponent_row_mass` (uniform rows have mass `(N!)⁻¹`) give
the exact mass identity, for **any** input law `μ`,

`mass (apply μ Q) σ = α * (N!)⁻¹ + (1 - α) * mass (apply μ R) σ`,

with `α = uniformComponentAlpha N a = (a)_N / a^N` and `R =
aShuffleResidualKernel` (`mass_aShuffleKernel_uniform_card_inv`: decompose
each row via `aShuffleUniform_decomposition`, distribute, use
`Dist.sum_mass`).  The uniform mass cancels in differences, so exactly
`tv (apply μ Q) U = (1 - α) * tv (apply μ R) U` (`htv`: `abs_mul` +
`abs_of_nonneg` on `1 - α >= 0` from `uniformComponentAlpha_lt_one`, then
`Finset.mul_sum`).  Since `U` is stationary for `R`
(`aShuffleResidualKernel_preserves_uniform`) and pushing through a kernel is
TV-contractive (`Dist.kernel_contraction`), the one-step contraction
`tv_apply_aShuffleKernel_le : tv (apply μ Q) U <= (1 - α) * tv μ U` follows.
Iterating over `run_succ` gives the D1 goal shape directly against `U` with
coupling constant `q = α`: `aShuffleKernel_tv_run_le_smul : tv (run Q t μ) U
<= (1 - α)^t * tv μ U`, and from a single deck
`aShuffleKernel_tv_run_pointMass_le_pow : TV(ρ_x, U) <= (1 - α)^t`.
The iteration is factored into the general library lemma
`Shufflemath.run_tv_le_pow_of_one_step_contraction` (`TotalVariation.lean`,
next to `run_nonexpansive`): any kernel with a certified one-step
contraction `tv (apply μ K) ν <= q * tv μ ν` for **all** `μ` satisfies
`tv (run K t μ) ν <= q^t * tv μ ν` -- reusable for future physical and GSR
kernels.  This is the uniform-component route of §D2 Route 2; the scaffold's
refined pair-survival `q` can only improve the exponent's base, and the
one-transposition coupling inequality remains the route for kernels without
a clean uniform component.  No sorry, no new axioms; `lake build Shufflemath`
quiet (new module zero warnings); gate `./dev/verify_next_phase.sh`
GATE_EXIT=0 (450 Python tests OK).

**Pair contraction through the uniform component (2026-12-17, second
increment)** (`TotalVariation.lean` + `Shufflemath/FiniteDeck/UniformContraction.lean`)
-- the scaffold's one-transposition coupling bound, made algebraic for the
a-shuffle.  The general pair lemma `Shufflemath.tv_apply_pair_eq_of_mass_decomposition`:
if `K`'s pushforward masses decompose as `A σ + (1 - c) * mass (apply μ R) σ`
with `A` independent of `μ`, then the `A`-part cancels in the difference of
two pushforwards and exactly `tv (apply μ K) (apply ν K) = (1 - c) * tv
(apply μ R) (apply ν R)`; iterating with `Dist.kernel_contraction` gives
`Shufflemath.tv_pair_run_le_pow_of_mass_decomposition : tv (run K t μ) (run K
t ν) <= (1 - c)^t * tv μ ν`.  Instantiated at `Q = alpha*H + (1-alpha)*R`
(the mass identity `mass_aShuffleKernel_uniform_card_inv`, `A σ = α *
(N!)⁻¹`), this yields `aShuffleKernel_tv_pair_le` (one step, any pair of
laws) and `aShuffleKernel_tv_pair_run_le_pow : TV(ρ_x, ρ_y) <= (1 - α)^t`
for **any** two decks -- no adjacency hypothesis, no explicit joint law:
the merging mass is exactly the μ-independent uniform component.  This
supplies the D1 chain's coupling bound `s = (1 - α)^t` directly, and
`tv_apply_aShuffleKernel_le` was refactored to route through the pair
lemma.  The scaffold's refined pair-survival `q` (two-round macro,
intersection counts) can only improve the base below `1 - α`; the
one-transposition coupling route via `tv_maps_le_mismatch` remains for
kernels without a clean uniform component.  No sorry, no new axioms;
`lake build Shufflemath` quiet (zero new warnings); gate
`./dev/verify_next_phase.sh` GATE_EXIT=0 (450 Python tests OK).

**Final D1 assembly, `min (1, (N-1) * s)` (2026-12-17, third increment)**
(`Shufflemath/UniformAveraging.lean`, now importing
`FiniteDeck.TranspositionDistance`) — the scaffold's headline full-deck
upper bound, assembled from the three track pieces:
`FiniteDeck.aShuffleKernel_tv_run_pointMass_le_min`: given an adjacent-pair
bound `s` (any two decks `w`, `w * τ` with `τ.IsSwap` have `t`-step laws
within `s`),

`TV(ρ_x, U) <= min 1 ((N - 1) * s)`.

Proof: the chain bound `TV(ρ_x, ρ_y) <= (N-1) * s` for every `y` via
`exists_swap_chain` (`k <= N - 1` transposition steps), `tv_le_sum_chain`
(telescoping), and the per-step adjacent bound; then averaging against the
stationary uniform (`aShuffleKernel_tv_run_pointMass_le_avg`), sum
estimation with `Fintype.card (Deck N) = N!`, and `le_min` with
`Dist.tv_le_one` for the `min`.  With
`aShuffleKernel_tv_pair_run_le_pow` supplying `s = (1 - α)^t` for all pairs,
the a-shuffle track is closed end-to-end in Lean; the assembly's value is
for kernels whose coupling only bounds adjacent pairs (finite GSR batch
kernels via the pair-survival DP, where `s` is the DP survival maximum --
matching `deterministic_routing`'s `bound(t) = (n-1)(1-q)^t` in
`dev/human_shuffle_planner/reference.py`).  No sorry, no new axioms;
`lake build Shufflemath` quiet (zero new warnings); gate
`./dev/verify_next_phase.sh` GATE_EXIT=0 (450 Python tests OK).

**All-pairs assembly, no chain factor (2026-12-17, fourth increment)**
(`Shufflemath.tv_run_pointMass_le_of_pair_le`, `UniformAveraging.lean`;
`FiniteDeck.aShuffleKernel_tv_run_pointMass_le_of_pair`,
`FiniteDeck/UniformContraction.lean`, now importing
`Shufflemath.UniformAveraging`): when the `t`-step laws of *every* pair of
starting points are within `s` in total variation and the reference law is
stationary for the kernel, the `t`-step law from a single start is within `s`
of the reference -- the pairwise bounds average back to `s` (averaging step,
`Finset.sum_le_sum`, `Dist.sum_mass`).  This is the assembly to use whenever
a coupling bounds **all** pairs: for the a-shuffle,
`aShuffleKernel_tv_pair_run_le_pow` supplies `s = (1 - α)^t` and the
chain-free bound is recovered; more importantly it is the plug-in point for
an externally verified pair-survival bound `s` (e.g. a finite GSR batch
kernel from the pair-survival DP).  The transposition-chain assembly
`aShuffleKernel_tv_run_pointMass_le_min` pays the `(N - 1)` chain factor
only because a one-transposition coupling bounds *adjacent* pairs alone
(scaffold §G1 caveat: neighbor-only coalescence `q` does NOT imply a global
`1 - q` coefficient for a single macro).  No sorry, no new axioms;
`lake build Shufflemath` quiet (zero new warnings); gate
`./dev/verify_next_phase.sh` GATE_EXIT=0 (450 Python tests OK).

**Executable all-pairs certificate (2026-12-17, fifth increment)**
(`experiments/human_shuffle/routing.py`: `macro_tv_bound`/`min_macros`/
`plan_deterministic_routing` take `all_pairs`; `RoutingCertificate.all_pairs`
records which bound a plan used; `planner.plan` + CLI `--all-pairs` pass it
through; `reference.deterministic_routing(all_pairs=)` mirrors it): the
chain-free `(1-q)^t` bound replaces the proven chained `(n-1)(1-q)^t` in the
feasible-upper-bound search. **New family incumbents at N=500** (p=10,
sparse cyclic 50-cell pair-cover table, r=16, q=0.0756363102,
interpreter-verified): **121476 s at eps=1/1000** (88 macros, 28160 riffles,
TV <= ~0.000987; chained incumbent 230496 s) and **81456 s at eps=1/100**
(59 macros, 18880 riffles, TV <= ~0.009655; chained 190476 s). The dense
reference witness also improves: 70 macros / 131636 s (`check_reference.py`
all-pairs line; chained 133 / 250076 s). Lower bound stays 228 s; gaps
remain OPEN. **Epistemic status:** the rate is NOT implied by the
neighbor-only event analysis (scaffold §G1 caveat) and is NOT proved for the
s=50 finite GSR kernel; its support is (a) the pair-survival DP assertion
`s_max <= (1-q)^t` at every measured instance/horizon, (b) the Lean
averaging assembly `tv_run_pointMass_le_of_pair_le` (fourth increment) as
the plug-in point, and (c) fresh measurement:
`docs/planning/matrix-results/2026-12-17/all-pairs-assembly-tv-check.log`
(n=9 (3,3,3) r=2,3,4; n=8 (4,4) r=3,4; T=10) shows the exact full-deck TV
obeys `tv <= (1-q)^t` at every horizon except the far-from-uniform transient
`t=1` at n=9 r=4 (0.8714 > 0.8160), and `tv <= s_max` fails at `t=1` for
every n=9 instance — both hold for all `t >= 2`. The chained bound holds at
every one of these horizons and stays the proven fallback; certificate
horizons at N=500 (t >= 59) sit far past the transient. Pinned by
`TestAllPairsRate` in `tests/test_pair_coupling_calibration.py` (positive
instances + the n=6 (2,2,2) r=2 negative control: `tv(1) = 41/45 >
(1-q)^1 = 229/256`, q=27/256, holds from t=2) and
`test_all_pairs_bound_is_pointwise_tighter` in
`tests/test_human_shuffle_routing.py`. The two witnesses' TV bounds are not
comparable (each stops at its own granularity below eps); the seconds
comparison is the pointwise-tighter argument. `check_reference.py` passes
with the all-pairs line; 58 tests across planner/routing/calibration files
pass. No Lean changes in this increment. **Structural reading of the
transient:** the `t=1` violations show the event-analysis `q` is NOT a
uniform per-macro coalescence floor for the worst starting pair (the D2
coupled-pair DP still obeys `s_max <= (1-q)^t` at those horizons), so the
chain-free rate cannot be proved by any single-macro coupling argument; if
it holds for `t >= t_0` (measured: `t_0 = 2` at every instance checked),
any proof must use a multi-macro mechanism. Evidence:
`docs/planning/matrix-results/2026-12-17/plan-n500-allpairs-e1000.json`
(121476 s) and `plan-n500-allpairs-e100.json` (81456 s), each with the
replayable action list and the exact rational TV bound.

**Spectral contraction probe (2026-12-17, research increment)**
(`dev/human_shuffle_planner/spectral_probe.py`; note
`docs/planning/2026-12-17-spectral-contraction-probe.md`): exact rational
L^2 probes of the subgroup-projection route for the operator's multi-macro
direction, at N=4 sizes (2,2) dense table, cross-checked against
`calibrate_pair_coupling.exact_tv_trajectory` (exact agreement for r=2,3,4).
Verified: (i) the ideal round operator `K0 = R_T P_A` (route conjugated
within-pile uniform averaging; protocol macro = two rounds) has
`||(P_B P_A)^t - P_U||_2 = c^(2t-1)` EXACTLY with `c = 0.5` the Friedrichs
cosine of the routed-partition subspaces (t=1..4), and the macro decays at
`c^2` per macro (measured TV ratios approach 1/4); (ii) the single-riffle
entropy formula `h_s = s - (s+1)log2(s+1)/2^s` matches the exact
forward-noise entropy for s=1..8 (diff <= 4.4e-16) — first rigorous input
to the entropy-knapsack direction; (iii) the finite-vs-ideal telescoping
bound with `eta = ||K_r - K_0||_2 = 1` is vacuous, but the finite-macro
norms track the ideal as r grows (m=4: 0.0191/0.0102/0.0084 vs 0.0078);
(iv) the point-mass -> TV assembly pays `sqrt(N!)/2`
(`TV <= (sqrt(N!)/2)||K^t - P_U||_2`; the naive `0.5||.||` is NOT a bound:
0.2529 vs exact 0.3901 at N=4 m=1 r=2), so the spectral route supplies
RATES, not 500-card certificates — a factorized chi-square or coupling
assembly is the open bridge. Next: double-coset/coset-intersection spectrum
of `P_A P_B P_A` (verified at N=5, then attempted at p=10 n=50), sharper
perturbation analysis, word-level chi-square for the deterministic macro.
No incumbent or bound in the H2/H3 rows changes; no Lean changes.

**Chi-square fixed-table and randomized-certificate probe (2026-12-17,
research increment)** (`dev/human_shuffle_planner/chi2_probe.py`; note
`docs/planning/2026-12-17-chi2-fixed-table-probe.md`): exact rational
verification of the committed randomized-counts certificate at N=4 (2,2)
r=2 — noise-product chi2 == `routing_chi2` exactly (0.274429, with the
full-product-space normalization `S = prod_i (s_i!)^2`), the uniform
fiber-count pushforward is exactly uniform on all 24 states, and the
table-sampled plan law has chi2 = 0.185562 <= routing_chi2 with
TV = 0.148275 <= 0.26193 (data processing through the plan map): the
randomized certificate is SOUND for its declared model. The candidate
uniform "m >= 2" chi2 bound for the fixed-table deterministic macro is
REFUTED — (2,2,2) violates it for m=1..3 at every r, (2,2) violates at
m=1 at every r, and only (3,3) r=1 stays below routing_chi2 from the
start, so no family-uniform m-threshold certificate exists. On all 27
trajectories chi2(delta K^m) decays geometrically with ratio
rho in [0.041, 0.41]/macro — much faster than the pair-coupling
1-q = 0.924 suggests, consistent with the structural reading that the
event-analysis q is not a uniform per-macro coalescence floor (evidence
motivating the multi-macro direction; not a certificate). The word-level
chi-square bridge (spectral-probe next step 3) is CLOSED as a deterministic
certificate route by dominance: chi2 >= N!/2^(2rp) - 1 (Cauchy-Schwarz
support floor; ~10^1025 at n=500 r=18) needs ~744-951 macros even at the
measured decay rates — ~7.2e5-1.0e6 s of riffle time, ~6-8x WORSE than
the 121476 s all-pairs incumbent; the sqrt(N!) assembly obstacle
reappears as a support floor. Deterministic certificates must come from a
coupling/pair mechanism. No incumbent or bound in the H2/H3 rows changes;
no Lean changes.

**Double-coset / coset-intersection spectrum probe (2026-12-17, research
increment)** (`dev/human_shuffle_planner/double_coset_probe.py`; note
`docs/planning/2026-12-17-double-coset-spectrum-probe.md`): exact rational
verification of the ideal alternating-projection reduction for the pile
partition A and route-transported B = T(A). The spectrum of
K = P_A P_B P_A is computed by the normalized coset-intersection matrix
M[a][b] = |xA_a cap yB_b|/sqrt(|H_A||H_B|) over the m = N!/prod s_i!
membership-pattern cosets: (1) eig(K) = sigma(M)^2 + 0^(N!-m); (2) the
combinatorial entry formula M[a][b] = prod d_{IJ}!/|H| when the pair is
cell-compatible (n_{IJ} = d_{IJ} for all cells), else 0, with
d_{IJ} = |A_I cap B_J| the route overlap and n_{IJ} the cross-label count
(the val=1 initialization bug that scored incompatible pairs as 1 is fixed);
(3) dim(V_A cap V_B) = N!/|<H_A,H_B>| = mult(eig 1 of K); (4) the
alternating-projection law ||(P_B P_A)^t - P_U||_2 = c^(2t-1) with
c = sigma_2(M), verified exactly (N=4 c=1/2; N=5 c=1/3 and c=2/3). M = v*J
is the transition matrix of the compatibility walk on patterns (uniform
stationary), giving the mixing dichotomy: a route mixes iff
dim(V_A cap V_B) = 1 (<H_A,H_B> = S_N), iff exactly one singular value of M
is 1, and then c < 1; a non-mixing route has c = 1 exactly. Confirmed on
all 33 small tables (diagonal/block-swap/partial-block routes c = 1; mixing
routes c in {1/4, 1/3, 1/2, 2/3}; all (2,2,2) cyclic tables c = 1/2).
Structural observation: M commutes with the diagonal S_N action, so the
spectrum organizes into isotypics; the card-level Q = d/s gives
c >= |eig_2(Q)| (equality in 4 of 6 mixing families). SCALING OBSTRUCTION:
at p=10, n=50 the coset space has m ~ 5*10^43 elements (m ~ 10^489 at
n=500), so the verified reduction does not yet compute c at realistic scale;
a scalable route would evaluate the isotypic eigenvalues lambda_lambda(d)
(Hecke/spherical-function theory), for which no closed formula is
established. No incumbent or bound in the H2/H3 rows changes; no Lean
changes.

**Redistribution-information / entropy-knapsack probe (2026-12-17, research
increment)** (`dev/human_shuffle_planner/redistribution_info_probe.py`; note
`docs/planning/2026-12-17-redistribution-information-probe.md`): operator
direction 2 (lower-bound improvements), tested on small exact examples before
any Lean investment. VERDICT: the information-theoretic lower-bound toolkit is
exhausted at the incumbent 228 s support-knapsack bound. (A) The entropy
continuity inequality H(mu) >= log2(m) - h(eps) - eps*log2(m-1) for
TV(mu,U_m) <= eps (scaffold F1) holds on the extremal one-atom-raised family
for m in {4,6,8,12} x eps in {1/10,1/100,1/1000}, tightest margin +1.3e-02.
(B) ENTROPY-KNAPSACK ROUTE CLOSED: H <= log2(support) (equality iff uniform),
the forward GSR noise entropy is h_s = s - (s+1)log2(s+1)/2^s (closed form
matches the literal word law to <1e-30 for s=2..14), and h_s < log2(2^s - s)
strictly for every s >= 2 (gap 1.89e-01 at s=2 -> 2.34e-03 at s=14, never 0).
So the entropy knapsack is implied by, and strictly weaker than, the support
knapsack at every deck size and profile: at N=500, eps=1/1000 it gives 225.8145
s (deficit 3763.57 bits, log2(500!) ~ 3767, best size s=50) vs the support
bound 228.0000 s (ratio 0.9904). The operator's "single-riffle entropy
deficit is negligible at s=50" note is made exact (deficit ~5.7e-14 bits).
(C) MEMBERSHIP ACCOUNTING: the pile-membership pattern is a projection of the
deck, so TV(mem) <= TV(deck) — a redistribution bound is a necessary condition,
never stronger than the deck bound. Exact composition of the cut-and-route
macro (within-pile forward GSR, then the chunk-stack route) verifies all three
caps on three tables: H(mem_m) <= log2(N!/prod n_j!); entropy accumulation
H(mem_m) <= m * sum_i h_{n_i}; macro-1 reach <= min(riffle product, cell
fiber) with the cell fiber (prod n_i!)/(prod c_ij!) (strategy doc D). The cell
fiber recovers the direction-1 mixing dichotomy from the membership side: the
(3,3) block swap has fiber 1, so membership NEVER spreads (H=0, TV(mem)=0.95
constant over 3 macros while deck support grows 25 -> 36 << 720); mixing tables
grow toward uniform ((2,2,2) cyclic fiber 8: H 2.4338 -> 3.4986 -> 4.3614
toward 6.4919, TV(mem) 0.911 -> 0.732 -> 0.666). Routing is not the
bottleneck: the operator's routing-exposure bound log2(n_i!/prod c_ij!) is
LOOSER than the GSR injection h_{n_i} (10 piles of 5: 69.07 vs 45.15 bits per
macro; h_50 = 50), so the riffle noise, not the route, sets the redistribution
rate. (D) Deck-support macro counts dominate membership-fiber counts
everywhere (N=6 (3,3): >=3 vs NON-MIXING; (2,2,2): >=4 vs >=3; N=4 (2,2): >=3
vs >=2, both fiber counts optimistic). No incumbent or bound in the H2/H3 rows
changes. Certificate status (corrected 2026-12-17, operator feedback): the
CERTIFIED interval at N=500, eps=1/1000 is [228, 230496] s using the PROVEN
chained `(n-1)(1-q)^t` bound — gap ~1011x. The 121476 s all-pairs figure is a
DP-verified CONJECTURAL certificate (the chain-free `(1-q)^t` rate is not proved
for the s=50 finite-GSR kernel; calibration-scale agreement does not certify the
N=500 extrapolation), and the ~3.4 h "~10x below all-pairs" figure is an
extrapolation from n=9 exact-TV looseness, not a certificate. Keep proven
bounds, conjectural certificates, and empirical estimates separate. No Lean
changes.

**Inverse a-shuffle marginal evaluators, production-scale single card, and the
D2 dependency closed (2026-12-17, research increment).** Operator-directed
increment: the exact r-pass batch law `batch_law(s, r)` is the Bayer a-shuffle
with `a = 2^r` (independent uniform labels, stable sort) in the inverse
representation. Tool: `dev/human_shuffle_planner/ashuffle_marginal_probe.py`;
note: `docs/planning/2026-12-17-ashuffle-marginal-evaluators.md`. VERIFIED
(exact rationals, against literal deck enumeration): (i) the project's forward
GSR kernel is the TRANSPOSE of the inverse a-shuffle kernel —
`forward[i][y] = inverse[y][i]` (single card, s=2..6, r=1..3) and
`forward[(i,j)][x][y] = inverse[(x,y)][i][j]` (two cards, s=3..5, r=1..2 plus
a=8 spot checks); a direct untransposed match fails everywhere, forced by the
gather convention `new[i] = old[perm[i]]`. (ii) GPT's single-card binomial
convolution `P(Y=y|i) = (1/a) sum_ell [Bin(i,(ell+1)/a) * Bin(s-1-i,ell/a)](y)`
matches exactly. (iii) The operator's power-sum route works: expanded summands
are polynomials in `ell` of degree <= s-1 over `a^s`, so the label sum is exact
integer power sums `S_j(a-1)` via a telescoping recurrence — cost polynomial in
`s`, INDEPENDENT of `a`. The power-sum evaluator equals direct label
enumeration exactly (s=2..6, a=2..64) and runs at PRODUCTION scale s=50,
a=65536 in ~34 s with a doubly-stochastic kernel. (iv) The two-card marginal
(condition on both labels; 4-category multinomial per position interval) is
verified exactly but still enumerates `a^2` label pairs — the bivariate
power-sum extension is the next increment. (v) D2 DEPENDENCY CLOSED:
`residual_pair_kernels` consumes only the closed-form
`alpha = (a)_s/a^s` plus the 1-slot and 2-slot CARD-MAP marginals; building
K1/K2 purely from the a-shuffle formulas reproduces the enumeration-based
kernels EXACTLY (s=4,5,6). At production parameters alpha = 0.98148 — 16
passes on 50 cards leave a 98% uniform component; the residual R carries ~1.85%
of the mass, which is where the pair-DP's contraction signal lives. No
incumbent or bound changes; the certified interval [228, 230496] s (121476 s
conjectural) stands. This is an enabling computation for the upper-bound side,
not a bound improvement. Next: bivariate power-sum two-card evaluator (K2 at
a=65536), then the §D2 pair-survival DP at (n=500, p=10, r=16), then Lean.

**Joint resource lower bounds: component confinement via pulled-back active
sets — verified and tight; a forcing theorem; handling forced but unpriced
(2026-12-17, research increment).** Operator direction 3 (GPT feedback): scalar
domination does not exhaust information bounds on *cost*. Tool:
`dev/human_shuffle_planner/joint_resource_probe.py`; note:
`docs/planning/2026-12-17-joint-resource-bound-probe.md`. Mechanism: pull every
riffle's active positions back through the deterministic routing into initial
coordinates; the hypergraph of active sets has connected components `C_j` of
sizes `n_j`. CONFINEMENT THEOREM (schedule-general, proof sketch in note): at
any fixed time `|supp| <= prod n_j!` and `TV >= 1 - prod n_j!/N!`, because a
block's membership is deterministic, each block's active set lies inside one
component, and component `j`'s cards occupy exactly `n_j` positions. VERIFIED
by exact deck-law enumeration on four (N=6) plans, and TIGHT: the (3,3)
block-swap plan's support saturates at exactly 36 = 3!·3! and its TV equals the
floor 0.95 exactly, forever; the three connected plans reach full or near-full
support yet TV stays 0.36-0.69 at macro 4 — connectivity is not mixing (the
support-vs-mass gap the knapsack's free-composition assumption ignores).
FIXED-TABLE CENSUS (3,3): a fixed table iterates legally only when its column
sums equal its row sums; of 14 legal tables only 4 are iterable — block swap
and identity (2.0 s/route, NEVER connect, TV >= 0.95 forever) and the two
split swaps (12.0 s/route, connect after 2 macros). Connectivity premium
10 s/route; the cheapest handling is exactly the non-mixing one. The other 10
tables are one-shot routes in size-changing schedules. FORCING THEOREM: a
schedule reaching TV <= eps with eps < 1 - 1/N must have a fully connected
hypergraph (max `prod n_j!` over proper partitions is `(N-1)!`, since merging
strictly increases the product; `(1-eps)N! > N!/N` then contradicts the cap).
JOINT BOUND PROGRAM: the certified 228 s is a riffles-only knapsack that
ignores legality/layout/handling (`bounds.py:83-85`); riffle time >= 228 s for
every feasible schedule (support-product relaxation), and handling is forced
and disjoint: all 500 cards must be riffled (a never-riffled card fixes its
position: TV >= 0.998), the initial single 500-pile (`oracle.py:304`) can only
be split by cuts (piles > cap 50 are neither riffleable nor routable), and by
the cut-tree lemma (`g(m) = ceil(m/cap) - 1` by DP induction with ceiling
superadditivity; verified by relaxed BFS for every n <= 12, cap <= 5, with and
without zero-cost stacks — 34/34 match) >= 9 cuts = 18 s. CANDIDATE
`T >= 228 + 18 = 246 s` (cut-tree lemma paper-proved and small-case-verified;
the Lean target is the stack-monotonicity step, and the full merge pricing is
the open integer program; true H likely 50-70 s, T closer to 280-300 s). The certified bound REMAINS 228 s until Lean; the certified
interval [228, 230496] s (121476 s conjectural) is unchanged. Two probe bugs
were fixed before trusting the numbers: cuts priced at the riffle rate (3 s
not 2 s), and `active_sets` holding original sizes across macros (fiction for
non-size-preserving tables). Next: Lean confinement+forcing (certifies 246),
the handling integer program (small-case validation first), and the still-open
TV-decay rate lower bound.

**Forcing core formalized in Lean: support lower bound, forcing inequality,
merge monotonicity, and the confinement-form forcing theorem (2026-12-18,
research increment).** New module `Shufflemath/HumanTimeForcing.lean` (in the
aggregator; note: `docs/planning/2026-12-18-forcing-core-lean.md`). Four
theorems, quiet builds: (A) `tv_ge_one_sub_support_card_div_card` — every
exact finite distribution satisfies `tv mu uniform >= 1 - |supp mu|/card`, via
the overlap identity plus the pointwise bound (mass off the support vanishes,
minima are at most `1/card`; tight at a point mass); (B)
`support_card_gt_factorial_pred_of_tv_le` — on `Equiv.Perm beta` with
`N = card beta`, `tv <= eps < 1 - 1/N` forces `|supp| > (N-1)!` (Lemma A +
`Fintype.card_perm` + `N! = N (N-1)!`); (C) merge monotonicity — for positive
part sizes `a! b! <= (a+b-1)!` (induction on `b`), hence `prod n_j! <=
(total-1)!` for any list of `k >= 2` positive parts (length induction; merge
step `a! b! <= (a+b)!` from `Nat.factorial_mul_factorial_dvd_factorial_add`;
extremal proper partition `(N-1, 1)`); (D) `forcing_of_proper_confinement` —
a cap `|supp| <= prod n_j!` over a proper partition of `N` is incompatible
with `tv <= eps < 1 - 1/N` (`False`). DESIGN: the confinement cap is an
explicit hypothesis `hsupp`; the confinement theorem itself (pulled-back
active sets -> component sizes) stays a paper theorem — its Lean formalization
needs the position-map machinery and is the next target. GATES:
`lake build Shufflemath.HumanTimeForcing` quiet, aggregator
`lake build Shufflemath` builds, `./dev/verify_next_phase.sh` exit 0 with 453
Python tests OK. API notes recorded: `Fintype (Equiv.Perm beta)` needs
`[DecidableEq beta]` to synthesize in this toolchain (ProjectionTVExclusion
pattern; `Fintype.card_perm` itself needs only `Fintype`);
`Finsupp.notMem_support_iff` (camelCase); `mass_uniformDist` is sometimes
already definitionally reduced in goals; `if_pos`/`if_neg` deprecated for
`ite_eq_left`/`ite_eq_right`; `List.mem_cons_self` fully implicit. CERTIFIED
INTERVAL UNCHANGED: [228, 230496] s proven, 121476 s conjectural; candidate
`T >= 246 s` still a candidate (needs the cut-tree lemma in Lean, and the
confinement theorem for the connectivity upgrade). Next: Lean confinement +
cut-tree lemma, the handling integer program, the still-open TV-decay rate
lower bound.

**Cut-tree lemma arithmetic core formalized in Lean: `g(m) = ceil(m/cap) - 1`,
the DP solves-and-uniqueness pair, and the 9-cut term (2026-12-18, research
increment).** New module `Shufflemath/HumanTimeCutTree.lean` (in the
aggregator; note: `docs/planning/2026-12-18-cut-tree-lean.md`). With
`chunkCount cap m = (m + cap - 1) / cap` and `1 <= cap`: covering property
`m <= chunkCount cap m * cap` (via `Nat.mod_add_div`/`Nat.mod_lt`); base
facts `chunkCount_pos`, `chunkCount_le_cap`; superadditivity (the ceiling
inequality) `chunkCount cap (a+b) <= chunkCount cap a + chunkCount cap b`;
chunk-step identity `chunkCount cap m = chunkCount cap (m-cap) + 1` for
`m > cap`; split minimum `min_{1<=k<m} (chunkCount cap k - 1) + (chunkCount
cap (m-k) - 1) = chunkCount cap m - 2` (superadditivity from below, attained
at `k = cap`); `cover_dp_solves` — the closed form satisfies the cut DP
(base `g m = 0` for `m <= cap`; recursion `g m = 1 + min_{1<=k<m}(g k + g
(m-k))` for `m > cap`); `cover_dp_unique` — any `g` satisfying those DP
equations equals `chunkCount cap m - 1` (strong induction); and
`forced_cuts_500_cap_50 : chunkCount 50 500 - 1 = 9` — the 9-cut / 18 s
handling term of the candidate `T >= 246 s`. STILL PAPER: the grammar-level
reduction (only cuts split, stacks only merge, routes need all input piles
`<= cap`) — the stack-monotonicity step is the flagged Lean target; plus the
confinement theorem for the connectivity upgrade. GATES: `lake build
Shufflemath.HumanTimeCutTree` quiet, aggregator builds,
`./dev/verify_next_phase.sh` exit 0 with 453 Python tests OK. API notes:
omega drops `%` hypotheses with non-constant modulus (`set r := ... % cap`
first); omega/linarith do not identify `a*b` with `b*a` atoms (bridge with
`Nat.mul_comm` or generalize the product via `suffices ∀ X, ...`); linarith
chokes on nested Nat truncated subtraction (restructure subtraction-free);
`rw` chains auto-close via rfl (numeral identities) but not for variable
`x + 0 = x`; `push_neg` deprecated (`replace hk : cap < k := by omega`).
CERTIFIED INTERVAL UNCHANGED: [228, 230496] s proven, 121476 s conjectural;
candidate `T >= 246 s` still a candidate. Next: grammar-level cut-tree step
(stack monotonicity) + confinement theorem (together certify 246), the
handling integer program, the still-open TV-decay rate lower bound.

**Chain cover+connect plan: H_conn <= 56 s at production, exact small-case
minima (chain optimal for equal chunks), and the open handling IP (2026-12-18,
research increment).** New probe
`dev/human_shuffle_planner/handling_cost_probe.py` (exact rational arithmetic,
interpreter-verified against `experiments.human_shuffle.actions`; note:
`docs/planning/2026-12-18-handling-cost-chain-plan.md`). Operator direction 2
("turn the information-theoretic bound into a physical handling cost bound").
(A) CHAIN PLAN at (N=500, cap=50): cover (9 prefix cuts -> ten 50-chunks) +
internal riffles (chunk cliques, created BEFORE the link cuts) + one halving
cut per chunk + 9 chain stacks (hi_i + lo_{i+1}, each <= cap) + one riffle per
chain pile. Interpreter: handling = 56 s (19 cuts + 9 stacks = 28 ops x 2 s),
riffle time = 57 s (19 riffles x 3 s), total = 113 s; the pulled-back
active-set hypergraph (10 chunk-clique + 9 chain-link edges = 19) is
CONNECTED (union-find over all 500 cards); final layout 11 piles. So
H_conn <= 56 s (cover 18 s + link 38 s). This REFUTES the 2026-12-17 note's
"connect >= 9 merge events x 6 s = 54 s" conjecture as a lower bound: the
chain links in 38 s because each chunk's single halving cut serves TWO links
(per-merge pricing double-counts cuts). (B) EXACT SMALL-CASE MINIMA via a
grammar-exact BFS over (canonical multiset of ORDERED piles, component
partition): prefix cut P -> (P[:k], P[k:]) (NOT any split — an earlier relaxed
BFS allowing any split was loose, giving (6,3)=6 against the true 8, via the
non-prefix cut [0,2,3]|[1,4,5] of a pile ordered [0,1,2,3,4,5]); stack of any
two piles in BOTH merge orders; immediate free riffles of every 2..cap pile
(WLOG: riffles are knapsack-side, merges monotone); moves/routes dominated.
Exact minima: (6,3)=8, (7,3)=12, (8,3)=12, (8,4)=8, (9,3)=14, (10,5)=8,
(12,4)=14. PATTERN: for EQUAL chunks (n % cap == 0) the exact minimum EQUALS
the equal-chunk chain cost 6G-4 (G = ceil(n/cap)) in every tested case — the
chain is OPTIMAL when chunks are equal (the production shape, 500 = 10x50);
UNEQUAL chunks come in BELOW the formula ((7,3)=12, (8,3)=12) because a chunk
< cap needs no link cut (stacked whole with a fragment). (C) ROUTE COMPARISON:
the banded route (25 to self + 25 to neighbour) needs the internal chunk-clique
riffles FIRST (without them the spanning edges send disjoint halves, share no
cards, leave 10 components), then connects at 60 s route handling = 78 s total
with cover — worse than the chain's 56 s; the cheap cyclic route (10 s) NEVER
connects (output pile = one relabelled chunk; components stay 10). (D) The
exact production minimum — the HANDLING INTEGER PROGRAM — stays OPEN (state
space astronomical): per-op charging fails because one stack can merge several
components at once (the "caterpillar"), so "9 stacks" is not a per-op bound.
PINNED: 18 s <= H_conn(500,50) <= 56 s. CERTIFIED INTERVAL UNCHANGED:
[228, 230496] s proven, 121476 s conjectural; candidate `T >= 246 s` still a
candidate (grammar-level cut-tree step + confinement theorem); a closed connect
lower bound near 56 s would give T >= ~284 s. Next: the handling IP (close
18 <= H_conn <= 56; equal-chunk optimality is the guiding conjecture), Lean
grammar-level cut-tree + confinement, the still-open TV-decay rate lower bound.

**Bivariate power-sum two-card evaluator: analyzed and deferred (2026-12-18,
scoping note).** Companion to `2026-12-17-ashuffle-marginal-evaluators.md`
(note: `docs/planning/2026-12-18-two-card-power-sum-deferral.md`). The two-card
evaluator is verified but enumerates the a^2 label pairs (feasible a <~ 64, not
a = 65536); the power-sum route extends in principle (summand piecewise
polynomial in (ellA, ellB), thresholds piecewise linear, region case-split
clean), but the cost is the TRIPLE CONVOLUTION of interval generating
functions, which has no cheap organization at production dimension, and the
production D2 DP needs its own reorganization (scaling-analysis estimate: K2
tensor ~3e6 exact rationals, D2 DP ~1e10 exact rational ops — order-of-magnitude
regime estimates, not measured runtimes). Decision: DEFER the bivariate
power-sum two-card evaluator (and the §D2 pair-survival DP at production scale)
in favor of the scalable multi-pass GSR marginals the operator prioritized;
revisit only with a concrete organization of the triple convolution. Single-card
power-sum evaluator stays verified and production-scalable; the D2 bridge
(K1/K2 from marginals == enumeration, s = 4,5,6) stays verified. No
bound/incumbent/certificate touched: certified interval unchanged [228,
230496] s proven, 121476 s conjectural.

**A1: Lean-proved deterministic 99-card protocol wired into the planner;
N=99 eps=1/1000 upper bound 3892 s -> 599 s (2026-12-18).**
Campaign item A1 (`goals/2026-12-18-nonstop-optimality-campaign.md`) done.
New planner family `routing.plan_deterministic_exchange` realizes, at
N=99, the Lean-proved `deterministic99MinimalList_cost_and_tv`
(`Shufflemath/FiniteDeck/DeterministicCutCertificate.lean:841`; list def at
`DeterministicFixedCut.lean:415`): initial cut(0,50) + three phases
(riffle(0,24), riffle(1,23), 25-card block swap via `route_fixed`) + final
(riffle(0,23), riffle(1,23)) = 12 actions, 187 ideal binary GSR riffle passes
(95 on the 50-pile, 92 on the 49-pile), 3 block swaps. Interpreter-verified
cost 599 s at the reference profile (187x3 + 1x2 + 3x12; `route_fixed` = 2
cuts + 2 stacks + 4 moves = 12 s each under the honest grammar pricing, vs
the Lean export 95c0+92c1+3cCut = 567 s which prices the swaps as primitive
cuts; the 32 s delta is grammar, not mathematics). Full planner run at
N=99, eps=1/1000: BOUNDED, incumbent 599 s, lb 33 s (support knapsack),
U/L ~18x, was [33, 3892] (6m34s at r_max=2; the default-r_max routing
certificate at 3892 s is dominated, so the incumbent is 599 either way).
TV transfer via the convention bridge: the planner's forward-GSR position
permutation is the WORD-WISE INVERSE of the Lean stable-sort permutation,
perm_A(w) = sigma(w)^-1 for every word and every pile size (combinatorial
identity; verified at every word for s <= 8, aggregated against production
`tv.forward_noise`). This plan's phase pattern is palindromic ((R,R,swap)x3
+ R,R with identical swaps), so the plan laws satisfy law_P = inv#law_L and
TV-to-uniform is equal between conventions for EVERY start deck (left-
composition preserves uniform; inversion preserves uniform; iid word factors
are reversal-invariant) — the Lean TV < 1/1000 bound transfers verbatim.
For non-palindromic patterns the law identity can fail while TV equality
still holds exactly (exact rational fixtures at n=8: 304976411/440401920 and
468718426411/901943132160); the general structural proof and the Lean
formalization of the bridge are A4's work. Tests: `tests/test_deterministic99_planner.py`
(9 tests, OK in 14 s: action structure, interpreter cost/layout, initial
split, route_fixed == twoPileSwap on 50 random decks, gating incl.
n=98/100/eps=1/1001/cap49/randomized_counts, planner merge, pointwise and
aggregated convention bridge, exact plan-law fixtures). Gate:
`./dev/verify_next_phase.sh` ALL GREEN (EXIT 0, 462 tests OK). Other
intervals unchanged; N=100/200/500/1000/503-cap47 remain on the routing
certificate (the 99 theorem is size-specific; generalization is A3).

**A2 increment 1: L^2 overlap-chain machinery — verified production position
kernel, exact membership-chain rationals, chain-based N=500 estimate of 2 macros
(CONJECTURAL) (2026-12-18).** New probe
`dev/human_shuffle_planner/l2_overlap_chain.py` plus
`tests/test_l2_overlap_chain.py` (7 tests, OK) build the exact-rational core of
campaign item A2, all numbers reproduced at the headline instance N=500.
(1) **Production position kernel resolved and verified.** The `tv.forward_noise`
word map `pi_w` is the old→new assignment, but `tv.riffle_positions` applies a
permutation as a NEW→OLD selector, so the effective card motion is
`u ↦ pi_w^{-1}(u)` — the stable-sort/Lean convention, consistent with the A1
bridge `perm_A(w) = sigma(w)^{-1}`. The one-pass kernel is the transpose
`K[u][v] = P(pi_w(v) = u) = C(v,u)/2^{v+1}` (u ≤ v) `+ C(s−v−1,u−v)/2^{s−v}`
(u ≥ v), verified entrywise against `riffle_step` point-mass pushforward at all
positions for every `s ≤ 6` (91 checks). K is **doubly stochastic** (rows: the
motion is a permutation; columns: `Σ_u P(pi_w(v)=u) = 1`), hence so is `K^r`;
this is the structural reason the uniform-position cross-pile average equals the
idealized `b` exactly, for any `r`. The r-pass kernel uses repeated squaring on
exact `Fraction`s with identity accumulator — a test caught an init bug that had
been computing `K^{r+1}`. (2) **Exact membership chain** for the dense balanced
10×50 table: `a = P(same|same) = 10·C(5,2)/C(50,2) = 4/49`,
`b = P(same|diff) = 10·25/2500 = 1/10`, `λ₂ = a − b = −9/490 ≈ −0.018367` per
routing round — the audit's measured degree-2 contraction (0.0816 / 0.100 /
0.018) reproduced as exact rationals. (3) **Exact cross-pile sweep** (p=10,
r=16): `P(same destination | diff piles) = 1/10 ± 5×10^{-9}` over all 45 pile
pairs × 2500 position pairs (global min 0.099999995, max 0.100000005; the
uniform average is exactly `1/10`) — cross-pile pairs get independent noise, so
the product law is exact and the position dependence is negligible at r=16.
(4) **Chain assembly estimate at N=500** (bound `TV ≤ (n−1)·|λ₂|^{2t}`, t =
macros, 2t = rounds): ε=1/1000 needs exactly **4 rounds = 2 macros**
(499·(9/490)^4 ≈ 5.68×10^{-5} ≤ 10^{-3}; 3 rounds gives 3.09×10^{-3} > 10^{-3});
ε=1/100 also lands on 2 macros (3 rounds: 499·(9/490)^3 ≈ 3.09×10^{-3} ≤ 10^{-2};
2 rounds: 499·(9/490)^2 ≈ 0.168 > 10^{-2}). Interpreter-verified-mirror seconds:
t=2 gives 2836 s (r=8), 3316 s (r=12), 3796 s (r=16), 4276 s (r=20); with one
macro of safety margin (t=3): 4236–6396 s. The incumbent coupling certificate
needs t=133 macros at r=16 (current certified U = 230496 s), so the chain
estimate is **36–81× lower** and brackets the audit's ~3600 s estimate.
(5) **Exact TV decay trajectories** (production semantics via
`calibrate_pair_coupling.exact_tv_trajectory`, t_max=8): per-macro ratios
asymptote to ≈0.114 (n=9,p=3,r=4) vs degree-2 prediction λ₂²=1/9≈0.111, and
0.031–0.046 (n=8,p=2,r=4) vs 1/36≈0.028, but only 0.099 (n=8,p=2,r=3) and 0.125
(n=9,p=3,r=3) — at low r a within-pile residual mode dominates and the pure
geometric bound is optimistic at small t (first-macro transient ratios 0.49–0.87).
The coupling survival rate 1−q = 0.82–0.97 is 7–27× too conservative. Chain-t is
within ±1 macro of the exact TV-t at all four small instances. Earlier
calibration (`dev/human_shuffle_planner/calibrate_pair_coupling.py`): coupling
formula vs §D2 DP survival 2.8–11×, DP vs exact TV 3.3–5.8× — two-layer
looseness now quantified. Two real bugs were caught by the new tests during
development (kernel accumulation index; power identity init). **Status:
CONJECTURAL, not yet a certificate** — the same-pile correlated joint position
law (two cards in one pile share riffle noise, so the independence behind `b`
breaks within a pile; exact `a` transition) is increment 2, and the rigorous
certificate additionally needs the within-pile residual telescope
`R_{j+1} ≤ γR_j + δ` with exact `δ = d_s(r)` (available as
`literature_model_checks.single_tv`) plus a high-degree tail bound — increment 3.
Certified intervals UNCHANGED: N=500 [228, 230496] s (ε=1/1000) and
[228, 190476] s (ε=1/100); N=99 [33, 599] s; N=52 [15, 2656] s; N=6 [9, 24] /
[9, 33] s; N≤4 OPTIMAL. Next: A2 increment 2.

**A2 increment 2: exact k-card membership SHAPE chains — exact spectra for
k=2..5, exact spectral nesting, λ₂ closed form, degree-2 bottleneck confirmed
(CONJECTURAL) (2026-12-18).**

Route pivot: instead of the same-pile correlated joint POSITION law named at
the end of increment 1, increment 2 builds the campaign's "exact degree-k
contraction from k-card pile chains" in position-free form, which also avoids
the deferred two-card position evaluator (`docs/planning/2026-12-18-two-card-power-sum-deferral.md`:
the (ℓ_A, ℓ_B) triple convolution blocks production scale; the shape chain
needs no positions at all).

(1) **Exact shape chain** (`l2_overlap_chain.membership_chain_shapes`): state
= partition shape of k specific cards' pile memberships; one transition = one
routing round under the batch's uniform component — each same-pile group of g
cards draws its destination-count vector from the multivariate-hypergeometric
law `prod_j C(cnt_j, d_j)/C(s, g)`, INDEPENDENTLY across groups (distinct
piles carry independent riffle noise), and the new shape is the partition of
the summed destination counts. Exact rationals throughout; rows sum to 1
(asserted). Identical rows + equal sizes + column feasibility force
`cnts = (s/p, …, s/p)`, all enforced (ValueError otherwise) — so this covers
exactly the dense balanced tables, which is where the headline bound lives.
The k=2 case reduces EXACTLY to increment 1's chain `[[4/49, 45/49],
[1/10, 9/10]]`; the k=3 `(3,)` row is hand-verified
`[1/196, 45/196, 75/98]` (`10·C(5,3)/C(50,3)` etc.), and the `(1,1,1)` row
is the exact i.i.d.-uniform law `[1/100, 27/100, 18/25]` (singleton groups
are independent, each card uniform over the p destinations). 15 tests OK
(`tests/test_l2_overlap_chain.py`, `python3 -I -m unittest discover -s tests`).

(2) **Exact spectra and nesting** (dense balanced 10×50). Char polys via
Faddeev–LeVerrier over Fractions (exact); roots via Durand–Kerner as float
diagnostics only. Results, all verified by exact evaluation and exact
polynomial division (zero remainder), pinned in tests:
`spec(M₂) = {1, −9/490}`; `spec(M₃) = {1, −9/490, 3/4900}` (the new root is
the exact rational 3/4900 ≈ 6.12×10⁻⁴); `spec(M₄) = spec(M₃) ⊎ roots(x² −
(5436/14105875)x − 81/7899290000) ≈ {4.10×10⁻⁴, −2.50×10⁻⁵}`; `spec(M₅) =
spec(M₄) ⊎ roots(x² + (226503/12977405000)x − 81/4542091750000) ≈ {−1.84×10⁻⁵,
9.68×10⁻⁷}`. So `χ_{k−1} | χ_k` EXACTLY for k = 3, 4, 5 — the lumped spectra
nest, and the quotient degree is forced to be `p(k) − p(k−1)` (partition
numbers). The nesting also holds on the 5×25 table (`χ₃ = χ₂·(x − 1/575)`,
`χ₄/χ₃ = x² − (401/253000)x − 1/7590000`, exact), so it is structural, not a
coincidence of the headline table. MECHANISM OPEN: no obvious intertwiner
`M_{k+1}T = TM_k` found (the M₃ eigenvector for −9/490 is
`(−1350, −352, 147)/147`, not an extension of the M₂ eigenvector `(−9, 1)`);
increment 3.

(3) **λ₂ closed form**: `λ₂ = −(s−m)/(s(s−1))` with `m = s/p`, from the exact
pair-collision rates `a = (m−1)/(s−1)` (same pile) and `b = m/s` (different
piles). Verified: (50,)*10 → −45/2450 = −9/490; (25,)*5 → −20/600 = −1/30.
Sanity limits: m = s (p=1, no routing) → λ₂ = 0; p → ∞ → −1/(s−1).

(4) **Degree-2 bottleneck confirmed**: every new eigenvalue at k ≥ 3 is
strictly smaller in modulus than 9/490 (6.12×10⁻⁴ at k=3, then decreasing).
In the lumped chain the pair mode is the RATE bottleneck: no higher degree
contracts faster, so the chain-bound rate γ = 9/490 per round is rate-tight
within this family and higher degrees only shrink constants/dimensions.
Consistent with increment 1's measured asymptotic per-macro decay ≈ 0.114 vs
λ₂² = 1/9 ≈ 0.111, and with the audit's measured 0.018/round.

(5) **Route landscape (why this object)**: (i) χ²-from-point-mass is DEAD —
support floor `χ² ≥ N!/support − 1` with `support ≤ 2^{2rp}` gives ~10^1025
at N=500, r=18, p=10 (`chi2_probe` finding C); (ii) the coupling route is
proved but loose — survival `1−q ≈ 0.92`/round vs measured 0.018, because
cross-pile pairs meet only ~1/p per round, so coupling survival CANNOT decay
like γ^{2t}: the `(n−1)` in `(n−1)γ^t` must come from an L²/degree
decomposition where `(n−1) ~ √(dim of the degree-2 subspace) ~ N`; (iii) the
two-card position evaluator is deferred (triple convolution; a ≤ ~64) — the
shape chain avoids it; (iv) the ideal coset-spectral route is verified at
small sizes but the production coset space is infeasible and its relation to
γ is unresolved.

(6) **Architecture hypothesis for increment 3** (the certificate target):
`TV ≤ Σ_k √(dim_k)·λ_k^{rounds}·C` with λ₂ = 9/490 the bottleneck rate,
`dim_k ~ N^k/k!` growth controlled by a rigorous high-degree tail bound, and
the residual `(1−α ≈ 1.85% at s=50, r=16)` handled by the within-pile
telescope `R_{j+1} ≤ γR_j + δ`, `δ = d_s(r)`. The unlabeled shape chain is a
QUOTIENT of the labeled degree-k chain by card permutations: the labeled
sectors (in particular the anti-symmetric ones, invisible to shapes) need
their own rigorous bounds — increment 3. Rigorous eigenvalue BOUNDS (current
roots are float diagnostics; exact char polys are rational but root isolation
is missing) are also increment 3.

**Status: CONJECTURAL — not yet a certificate.** Certified intervals UNCHANGED:
N=500 [228, 230496] s (ε=1/1000) and [228, 190476] s (ε=1/100); N=99 [33, 599] s;
N=52 [15, 2656] s; N=6 [9, 24] / [9, 33] s; N≤4 OPTIMAL. Next: A2 increment 3
(residual telescope + rigorous per-degree/labeled-sector bounds + tail).

**A2 increment 3: residual-aware assembly, RIGOROUS degree-2 sector theorem,
nesting extended to k=8 — conjectural bound refined to 4156–4396 s at ε=1/1000
(CONJECTURAL) (2026-12-18).**

(1) **Residual-aware assembly** (`l2_overlap_chain.residual_aware_estimate`,
CLI `--residual`): bound `TV <= (n−1)·γ^R + residual(R, r)` with the EXACT
`γ = |λ₂| = 9/490` and R even (a macro is two rounds). Two residual assemblies,
both CONJECTURAL until residual decay is proved: **flat** `R·p·d_s(r)` (mirrors
the Lean-proved 99-card bound `q_X + (X+1)(d50(r)+d49(r))`; per-round per-pile
riffle bias, no decay assumed) and **telescope** `p·d_s(r)/(1−γ)` (geometric
accumulation IF the residual itself decays at γ per round — the sharper target
architecture). `d_s(r) = single_tv(s, r)` is the exact a-shuffle TV
(Eulerian/ballot formula), halving per extra pass at large r; δ-table r=8..24
in code (δ(16) = 6.3435×10⁻⁴, δ(21) = 1.9824×10⁻⁵). Results (R = 4 rounds =
2 macros for BOTH ε; the chain term alone is 5.679×10⁻⁵):
ε=1/1000 → flat r=21 (residual 7.929×10⁻⁴, total ≤ ε, **4396 s**), telescope
r=19 (8.078×10⁻⁴, **4156 s**); ε=1/100 → flat r=18 (6.344×10⁻³, **4036 s**),
telescope r=16 (6.462×10⁻³, **3796 s**). KEY HONEST REFINEMENT: the residual
floor pushes r ABOVE increment 1's naive chain choice — r=16 is NOT enough at
ε=1/1000 (flat residual 2.5×10⁻² > budget 9.4×10⁻⁴), so the residual-aware
conjectural bound is 4156–4396 s, not 3796 s: 52–55× below certified U =
230496 s but 2–8% above the naive estimate. The residual, not the chain, sets
the plan's r.

(2) **Degree-2 sector theorem — RIGOROUS** (`pile_pair_chain`,
`degree2_sector_report`, `rank_over_q`). For uniform sizes `(s,)*p` with
identical rows (`cnts = (m,)*p`, the dense balanced family), the LABELED
2-card membership chain on ORDERED pile pairs (p² states, tracking
`(pile(a), pile(b))` for two specific cards; same-pile hypergeometric group-of-2
law, cross-pile independent product law) has exact spectrum
`{1, λ₂} ⊎ {0}^{p²−2}` with `λ₂ = trace(M) − 1 = −(s−m)/(s(s−1))`. Hand proof
(exact, no floats): (i) every antisymmetric vector `e_(i,j) − e_(j,i)` is in the
kernel — all off-diagonal sources share the same product-law row, independent
of `(i,j)`; (ii) the diagonal fiber `e_(i,i) − e_(j,j)` is in the kernel —
same-pile rows are identical; (iii) the off-diagonal fiber (sum-zero
combinations) is in the kernel; (iv) the symmetric sector lumps to the 2-state
shape chain M₂. Kernel dimension `C(p,2) + (p−1) + (C(p,2)−1) = p² − 2`, so
rank(M) = 2. Verified exactly (Gaussian elimination over ℚ + antisymmetric
kernel membership + `λ₂ = trace−1`) on (2,2), (4,4), (6,6), (5,)*5, (10,)*5,
and the headline (50,)*10 (λ₂ = −9/490 = trace − 1 = 481/490 − 1).
CONSEQUENCE: the pair-collision rate is the exact and COMPLETE degree-2
contraction — there are NO hidden degree-2 modes for the L² assembly. This
closes increment 2's "labeled sectors need their own bounds" concern at k=2.
CAVEAT for k ≥ 3: same-shape labeled states no longer share card-level rows
(for k=3, `(i,i,j)` vs `(i,j,i)` give rows `G₂(k,k)γ_l` vs `G₂(k,l)γ_k`, which
differ), so the higher labeled sectors do NOT collapse to zero automatically —
their analysis is increment 4.

(3) **Nesting extended to k=8** (dense 10×50): `χ_{k−1} | χ_k` with ZERO
remainder exactly for k = 3..8 (char polys via Faddeev–LeVerrier over ℚ), and
each quotient degree equals `p(k) − p(k−1)`: 1, 2, 2, 4, 4, 7 (= 2−1, 5−3,
7−5, 11−7, 15−11, 22−15 ✓ partition numbers). All new eigenvalues stay FAR
below the bottleneck — max moduli: k=4: 4.10×10⁻⁴, k=5: 1.84×10⁻⁵, k=6:
1.08×10⁻⁵, k=7: 6.16×10⁻⁷, k=8: 3.25×10⁻⁷ (vs γ = 9/490 ≈ 1.84×10⁻²). Tail
control at R=4: crude `dim_k·ρ_k^R` for degree 4 is ~2.6×10⁹·(4.1×10⁻⁴)⁴ ≈
7×10⁻⁵ — the same order as the degree-2 chain term, far below the residual
budget; degree ≥ 5 negligible. So the residual still dominates the bound and
the rate bottleneck is exactly the pair mode. (k=7, k=8 computed once, ~6 s /
~24 s; only k=6 pinned in tests for runtime.)

(4) **Tests**: 22 OK (`tests/test_l2_overlap_chain.py`; +7: degree-2 sector
rank/λ₂/rejection ×3, residual-aware (R, r, seconds) for both ε + δ-table
spots ×3, k=6 nesting ×1). Full suite exit 0.

(5) **OPEN pieces for a rigorous certificate** (increment 4): (a) the constant
`(n−1)` as an L² dimension factor — the degree-2 sector theorem gives the rate
but the constant assembly (`TV ≤ C·γ^R` with C explicit, audit: `(n−1) ~
√(dim degree-2) ~ N`) is open; (b) labeled sectors for k ≥ 3 (the fiber
counterexample above — need their spectra or a bound); (c) rigorous residual
decay (the telescope's `R_{j+1} ≤ γR_j + δ` assumption is unproved; the flat
assembly is the safe fallback and mirrors the proved 99-card structure); (d)
the high-degree tail bound; (e) exact root isolation / eigenvalue BOUNDS (the
nesting and bottleneck facts are exact rational statements, but a certificate
needs rigorous modulus bounds, not Durand–Kerner floats).

**Status: CONJECTURAL — not yet a certificate.** Certified intervals UNCHANGED:
N=500 [228, 230496] s (ε=1/1000) and [228, 190476] s (ε=1/100); N=99 [33, 599] s;
N=52 [15, 2656] s; N=6 [9, 24] / [9, 33] s; N≤4 OPTIMAL. Next: A2 increment 4
(rigorous assembly: labeled sectors k≥3 + residual decay + constant → first
fully rigorous chain certificate at N=500); parallel concrete certified levers
if that stalls: audit P1 (wire the proved deterministic 99-card certificate
into the planner, U: 599 → ~500 s) and P3/B1 (per-card incidence LB, L: 228 →
~246 s).

**A2 increment 4 step 1: labeled degree-k sector structure — C(k,2)
multiplicity law, rate bottleneck confirmed through degree 4 (EXACT
divisibility) (2026-12-18).**

(1) **Labeled degree-k chains** (`l2_overlap_chain.labeled_k_chain`,
`labeled_sector_report`): for uniform sizes `(s,)*p`, identical rows
`cnts = (m,)*p`, `s >= k`, the LABELED k-card membership chain on ordered
pile k-tuples (p^k states, tracking `(pile(card_1), …, pile(card_k))` for k
specific cards). Transition: group the source cards by pile; each group of g
cards draws its destinations by the falling-factorial law
`prod_j (m)_{t_j} / (s)_g` (`(s)_g = s(s−1)···(s−g+1)`, `t_j` = #group cards
to destination j), groups INDEPENDENT. Rows sum to 1 exactly (asserted).

(2) **Sector structure results** (exact divisibility over ℚ + Durand–Kerner
float margins; degree-4 char poly ~90 s at p^k = 81, recorded not pinned):
- **k=2** (= increment 3's pile-pair chain): rank 2, spectrum `{1, λ₂} ⊎
  {0}^{p²−2}` — λ₂ multiplicity 1 = C(2,2) ✓.
- **k=3** ((3,)*3 and (6,)*3, 27 states): `χ(shape M₃) | χ(labeled)` EXACT;
  `λ₂ = −(s−m)/(s(s−1))` has exact multiplicity **3 = C(3,2)** (`(x−λ₂)³ | χ`
  with zero remainder, `(x−λ₂)⁴` does NOT divide); stationary eigenvalue
  simple; every other root strictly below `|λ₂|` (next: 2/9 vs 1/3; 1/45 vs
  2/15).
- **k=4** ((6,)*3, 81 states): λ₂ = −2/15 exact multiplicity **6 = C(4,2)**
  (`⁶ | χ`, `⁷ ∤`); `χ(shape M₄) | χ(labeled)`; the DK cluster {0.1337 …
  0.1330} near |λ₂| is exactly six copies of −2/15 (numerical smearing, NO
  true excess — exact divisibility settles it); next root ~0.042 < 2/15.
- **C(k,2) multiplicity law**: λ₂ occurs with exact multiplicity C(k,2) —
  one pair-collision mode per pair of tracked cards. Structural reason: the
  2-card marginal of any pair (a,b) in the labeled chain is exactly the
  pile-pair chain (hypergeometric marginals of group draws are
  hypergeometric; distinct-pile groups are independent), whose unique
  nontrivial eigenvalue is λ₂ (degree-2 sector theorem); the lifted
  eigenfunctions `f_{ab} = 1[s_a = s_b] − π` are linearly independent, giving
  multiplicity ≥ C(k,2); exact divisibility shows equality for k = 3, 4.
  (Degree 5 predicts multiplicity 10 — unverified, p^5 = 243 states at p=3.)

(3) **Consequence — rate bottleneck through degree 4**: every nontrivial
mode of the labeled chain contracts at rate ≤ γ = |λ₂|; the extra labeled
sectors raise the MULTIPLICITY of λ₂ (constants), never the rate. The shape
chain does NOT understate the rate at any degree ≤ 4. This resolves
increments 2–3's "labeled sectors need their own bounds" concern through
degree 4: the fiber counterexample (`(i,i,j)` vs `(i,j,i)` rows differ at
k=3) produces same-rate or slower modes, never faster ones.

(4) **OPEN pieces for the rigorous certificate** (increment 4 remainder):
(a) degree ≥ 5 labeled sectors (C(k,2) law unverified beyond k=4; char-poly
cost grows); (b) the CONSTANT assembly — how the C(k,2)-fold λ₂ multiplicity
per k cards combines into the deck TV constant (audit's `(n−1) ~ √(dim
degree-2) ~ N`; the multiplicity-vs-dimension tension must be resolved
rigorously); (c) rigorous residual decay (the telescope's `R_{j+1} ≤ γR_j + δ`
is unproved; flat assembly is the safe fallback); (d) rigorous root isolation
/ eigenvalue BOUNDS (current "next root < |λ₂|" statements are float + margin;
the divisibility facts are exact rational); (e) rigorous high-degree tail.

(5) **Tests**: 25 OK (`tests/test_l2_overlap_chain.py`; +3 labeled-sector:
degree-3 structure on two instances, λ₂ values, input rejection). Full suite
exit 0.

**Status: CONJECTURAL — not yet a certificate.** Certified intervals UNCHANGED:
N=500 [228, 230496] s (ε=1/1000) and [228, 190476] s (ε=1/100); N=99 [33, 599] s;
N=52 [15, 2656] s; N=6 [9, 24] / [9, 33] s; N≤4 OPTIMAL. Next: A2 increment 4
step 2 (constant assembly + rigorous residual decay → first fully rigorous
chain certificate at N=500); parallel concrete certified levers: audit P1
(N=99 U: 599 → ~500 s) and P3/B1 (N=500 L: 228 → ~246 s).

**A1/P1 increment: 148-riffle certified family protocol at N=99 — U: 599 → 482 s
(EXACT, Lean-certified) (2026-12-19).**

(1) **Exact per-row telescope** (`Shufflemath/FiniteDeck/DeterministicFamily99.lean`):
the pair-collision counting bound `choose(n,2)/2^t` cannot certify r = 19
(≈6.8e-3 per phase ≫ ε; ×4 phases ≈ 0.027). Replaced by the exact
Eulerian-descent scalar `rifflePassTV s t = localTVNum s (2^t) / localTVDen s (2^t)`
with kernel-pinned production-scale values (`localTVNum_50_524288`,
`localTVNum_49_262144` via `simp`+`decide` over descFactorial; denominators by
`rfl`), composed through the exact telescope `pileTelescopeBoundExact` and the
Dobrushin/cut-invariance descent `deterministic99Family148_physical_vs_ideal_tv_le`.

(2) **Kernel-feasibility fix (the bridge)**: every inline route to the Fin-2
telescope equality kernel-timed-out (six probe rounds, `dev/probe_bridge_*.lean`,
untracked): `rifflePassTV 50 19` whnf's into a `Finset`-sum over
`Nat.choose ~524337 50` and `2^950` terms, far beyond kernel budget. Resolution:
`pileTelescopeBoundExact_finTwo` proved by `rfl` with the pile/count functions
**opaque** (the kernel reduces only `finRange`/`map`/`sum`; instantiation at use
sites is syntactic substitution), then cheap Nat-level index rewrites
(`twoPileCap99 0 = 50`, `family99PhaseCounts 0 = 19`, … by `rfl`) and
`add_zero`. This is the only route that kernel-checks; simp/decide/rfl/heartbeat
escalation routes all deterministically time out.

(3) **The protocol**: four identical `(19, 18)` phases interleaved with three
size-25 deterministic block swaps on the certified (50, 49) split — 148 binary
riffles. `deterministic99Family148_cost_and_tv`: cost `76·c₀ + 72·c₁ + 3·cCut`
(480 s kernel + 2 s layout cut = **482 s** at the reference profile) and
full-deck TV < 1/1000 from **every** start deck. Exact scalar budget
`4·(rifflePassTV 50 19 + rifflePassTV 49 18) + q3 = 9.4015e-4 < 1/1000`
(margin 5.98e-5), kernel-checked by `family148_collision_scalar`.

(4) **Planner wiring + tests**: `plan_deterministic_exchange` presents the
family protocol (482 s) and cites the Lean theorem; the 187 builder is retained
as fallback. `tests/test_deterministic99_planner.py`: 11 tests green (action
structure, interpreter cost F(482), layout [50,49], gating on n=98/100 and
eps=1/1001, planner merge, exact rational law fixtures). Module + aggregator
build green (`lake build Shufflemath`, 2026-12-19); full gate
`./dev/verify_next_phase.sh` recorded in the commit message.

**Status: U(99) moves 599 → 482 s, Lean-certified.** The family's DP optimality
(147 riffles infeasible under the exact bound) is exploration-grade, NOT proved
— global optimality at N=99 remains open; this is an upper-bound move only.
Certified intervals elsewhere UNCHANGED: N=500 [228, 230496] s (ε=1/1000) and
[228, 190476] s (ε=1/100); N=52 [15, 2656] s; N=6 [9, 24]/[9, 33] s; N≤4
OPTIMAL. Next: A2 increment 4 step 2 (constant assembly + rigorous residual
decay → first fully rigorous N=500 chain certificate); P3/B1 (N=500 L: 228 →
~246 s); N=99 lower-bound improvement (33 s) toward global optimality.

**A2 increment 4 step 2: exact spectral structure of labeled degree-k chains
through k=5 — complete rational factorization, C(k,3) law, r₃ formula, rank
sequences, rate dominance (EXACT over ℚ) (2026-12-19).**

(1) **Method — three exact tools replace the Durand–Kerner float pipeline**
(`dev/human_shuffle_planner/labeled_spectrum.py`, new):
- **Rank trick**: for N = M^T, spec(M)\{0} = spec(N|_{im N}) — `im(N)` is
  N-invariant (`N·im(N) = im(N²) ⊆ im(N)`), a basis is the pivot columns of
  the exact RREF of N, and the tiny r×r restriction's char poly is the nonzero
  char poly of M. Runtime collapses: k=5 at 243 states takes ~20 s (vs hours
  for Faddeev–LeVerrier, which already cost ~90 s at n=81 with exploding
  denominators). Validated by reproducing every previously-known char poly
  exactly (e.g. k=3 (3,6) coefficient −28/45 = −(1 − 6/15 + 1/45); k=4
  coefficient −26/75).
- **Trailing-zero deflation**: zero roots split off by exact division, so DK's
  blind spot at 0 (it missed the 59 zeros at p=4) disappears; zero
  multiplicity = p^k − rank.
- **Complete rational-root enumeration**: for monic Q, clear denominators
  (L = lcm); a rational root p/q in lowest terms has q | L and p | a₀, so
  enumerate ±div(a₀)×div(L) and verify each candidate by zero-remainder exact
  division. Provably COMPLETE for rational roots (DK is candidate discovery
  only, and fails on multiple roots — the (x−1/45)⁴ block smeared into 4
  near-equal roots, and a degree-30 remainder yielded 1 of 29 roots).

(2) **Complete spectra, all verified instances split over ℚ** (leftover degree
0 everywhere; uniform sizes `(s,)*p`, identical rows, `m = s//p`,
`λ₂ = −(s−m)/(s(s−1))`):
- **k=2**: rank 2; `(x−1)(x−λ₂)x^{p²−2}` (increment-3 hand proof re-verified
  mechanically).
- **k=3** (p≥3): `(x−1)(x−λ₂)³(x−r₃)x^{p³−5}`; **p=2**: `(x−1)(x−λ₂)³x^{p³−4}`
  (r₃ slot = 0, captured by the (p−2) factor below). **r₃ formula**:
  `r₃ = 2(p−2)(s−m)/(p·s·(s−1)·(s−2))` — verified at (p,s) ∈ {(2,4),(2,6),
  (2,8),(3,3)→2/9,(3,6)→1/45,(3,9)→1/126,(3,12)→2/495,(4,4)→1/8,(4,8)→1/56,
  (5,5)→2/25}.
- **k=4**: (3,6) rank 14 — `(x−1)(x+2/15)⁶(x−1/45)⁴(x−1/25)(x−2/225)²x⁶⁷`;
  (3,12) rank 14 — λ₂-block ⁶, r₃-block `(x−2/495)⁴` (formula again), extras
  14/1815¹ and 2/1089² (= λ₂²/2); (2,8) rank 8 — `{1, (−1/14)⁶, 9/490¹}`.
- **k=5**: (3,6) rank 41 — `{1¹, (−2/15)¹⁰, (1/45)¹⁰, (2/225)¹⁰, (1/25)⁵,
  (−1/225)⁴, (−2/75)¹}`, zeros 202, full split; (2,8) rank 16 —
  `{1¹, (−1/14)¹⁰, (9/490)⁵}`. (A (3,12) k=5 sweep is running; its degree-40
  poly makes root enumeration slow — record as pending, not claimed.)

(3) **Structural laws (verified k=2..5, all by exact divisibility)**:
- **λ₂ multiplicity = C(k,2) exactly** — step 1's law extended from k≤4 to
  k=5 (multiplicity 10 = C(5,2) at (3,6)).
- **r₃ rate multiplicity = C(k,3)** (k=3,4,5): one triple-collision mode per
  triple of tracked cards, at the exact rate above.
- **Rank sequences**: p=2 → rank 2^{k−1} (2, 4, 8, 16 for k=2..5); p=3 →
  (3^{k−1}+1)/2 (2, 5, 14, 41); p=4,5 → rank 5 at k=3.
- **Rate dominance (exact rational comparison, no floats)**: every non-λ₂
  pinned rate is strictly below |λ₂| in modulus, at every verified instance.
  At the headline instance (p=10, s=50, m=5): λ₂ = −9/490, r₃ = 3/4900 ≪
  9/490. **γ = 9/490 is confirmed as the exact labeled-chain spectral
  bottleneck** — the rate the increment-2 residual_aware_estimate already used.
- The "extras" (1/25, λ₂²/2, −1/225, −2/75, 14/1815, and 9/490-at-p=2: ×1 at
  k=4, ×5 at k=5) have NO verified general formula — conjectural beyond the
  data. General-k structure (rates beyond λ₂/r₃, exact rank formula) likewise
  conjectural; the laws above are data-backed theorems only up to k=5.

(4) **What this resolves from step 1's open list**: (a) degree ≥ 5 sectors —
the C(k,2) law now holds through k=5 and every k≤5 spectrum is completely
split over ℚ (resolves "unverified beyond k=4"); (d) rigorous eigenvalue
BOUNDS for k≤5 — exact rational arithmetic, no DK floats or margin arguments;
(e) rigorous high-degree tail for k≤5 — there is no tail: finite rank, full
split, every nonzero root pinned exactly. Still open: **(b) constant assembly**
(the C(k,2)-fold multiplicity vs the (n−1) dimension factor); **(c) rigorous
residual decay** (`R_{j+1} ≤ γR_j + δ`); (f) NEW — general-k structural proof
(multiplicities C(k,j), rate formulas, rank formula beyond k=5) and closed
formulas for the extras.

(5) **N=500 implication**: the chain-side input to the TV bound
`TV ≤ (n−1)γ^R + residual` is now exact through degree 5: γ = 9/490 with
multiplicity structure known, all sub-dominant rates ≤ 3/4900 with formulas,
no unbounded tail. The gap to a rigorous certificate is now exactly (b)+(c):
the constant assembly and residual decay, not the spectrum.

(6) **Tests**: `tests/test_labeled_spectrum.py` — 12 tests green (29 s):
full factorizations at k=2..5 pinned instances, C(k,2)/C(k,3) multiplicity
laws (k=2..5), r₃ formula spot values (10 instances incl. p=2 vanishing),
rate dominance for all pinned rates, rank sequences 2^{k−1} / (3^{k−1}+1)/2.
Memoized nonzero-char-poly cache keeps the suite cheap (the ~20 s k=5
computation runs once).

**Status: spectrum-side of A2 now EXACT through degree 5; certificate still
NOT COMPLETE.** Certified intervals UNCHANGED: N=500 [228, 230496] s
(ε=1/1000) and [228, 190476] s (ε=1/100); N=99 [33, 482] s (ε=1/1000);
N=52 [15, 2656] s; N=6 [9, 24]/[9, 33] s; N≤4 OPTIMAL. Next: A2 increment 4
step 3 (constant assembly (b) + rigorous residual decay (c) — the remaining
spectrum-independent pieces); general-k structural theorem (f) as the
research target; parallel certified levers: P3/B1 (N=500 L: 228 → ~246 s),
N=99 lower bound (33 s).

**A2 increment 4 step 3 (planning + strategic narrowing): the pair-coupling
route is rate-limited by the 1/p meeting bottleneck while the TRUE process hits
the ideal γ² rate at small n; the γ chain is the only large-U lever and its
three gaps are now named (EXACT measurements) (2026-12-19).**

(1) **k=5 (3,12) full spectrum completed** (the pending sweep from step 2):
rank 41, full split over ℚ, leftover degree 0 — **identical multiplicity
pattern to (3,6)**: `{1¹, λ₂¹⁰, r₃¹⁰, (λ₂²/2)¹⁰, (−λ₂²/(s−2))⁴, e₅⁵, e₁¹}`
with λ₂ = −2/33, r₃ = 2/495, λ₂²/2 = 2/1089, −λ₂²/(s−2) = −2/5445, and the
two unexplained extras 14/1815 (×5) and −7/5445 (×1). This **confirms the
λ₂²/2 and −λ₂²/(s−2) eigenvalue laws at s=12** (both predicted from the (3,6)
data), extending the verified structural laws to a second pile size. The
multiplicity-C(k,2)/C(k,3) laws and the rank sequence (3^{k−1}+1)/2 = 41 are
re-confirmed; the mult-5 and mult-1 extras remain formula-free.

(2) **Pair coupling is rate-limited; the proven bound is 2.4–4.1× loose even
against the pair object's own true decay; and the TRUE process hits the ideal
γ² rate at small n.** Exact §D2 pair-survival trajectories
(`pair_survival_trajectory`) across the p≥6 calibration family
(r = 3–10, p = 6–12, n = 30–64) show a
clean geometric ratio ρ_∞ per instance with **ρ_∞/(1−q) ∈ [0.83, 0.94] and no
trend toward 1 as r grows** (r=8–10: 0.8516 (40,8,10), 0.8706 (48,8,8),
0.8953 (60,12,8)). Because both rates sit near 1, the t_min consequence is
amplified: proving the EXACT s_max decay instead of `(1−q)^t` would cut t_min
by **ln(1/ρ)/ln(1/(1−q)) ≈ 2.4–4.1×** (measured: 2.42 (48,8,8), 2.99
(40,8,10), 3.44 (50,10,4), 4.06 (60,12,8)) — i.e. a Lyapunov/profile proof of
the tight s_max rate at s=50 is a REAL in-architecture lever, extrapolating to
U ≈ 56–96 k s. But the pair-coupling OBJECT is itself fundamentally slow: the
cross-pile meeting probability is `Σ_k c_ik c_hk/(s_i s_h) ≤ 1/p` by
Cauchy–Schwarz (rows sum to s), so no pair-based certificate can reach the
ideal spectral rate. **The true process does reach it at small n:** exact TV
trajectories (`tv_decay`) converge to ratios **0.1145 ((9,3,4)) and 0.1252
((9,3,3)) vs γ² = 0.1111 — within 1.03–1.13×**, and at (8,2,4) the ratio
drifts 0.031→0.046 vs γ² = 0.0278 (1.1–1.7×, residual transport visible).
Moreover the conjectural chain form `(n−1)γ^{2t}` **tracks true TV within
~1.3× for all t = 1..6 at (9,3,4)** but is VIOLATED at t=1 at (8,2,4)
(0.486 > 0.194) — the residual term of gap (b) is necessary, not merely
technical. Conclusion: the ceiling is not pair-coupling tightness; it is a
deck-level assembly that captures the γ² rate the true process demonstrably
achieves.

(3) **The γ chain is the only large-U lever, with three named gaps.** The
ideal spectral rate (γ = |λ₂| = 9/490 per round, equivalently c²/macro with
c = σ₂(M) the coset-intersection second singular value) is ~50× faster than
the coupling rate (1−q ≈ 0.905/macro at r=16). The residual-aware bound
`TV ≤ (n−1)γ^R + residual` predicts **R=4 rounds (2 macros), r=19–21, 4156–
4396 s** at ε=1/1000 — a ~55× improvement over the 230496 s chained incumbent.
It is CONJECTURAL with exactly three gaps: **(a)** the constant assembly —
the `(n−1)` as an L² dimension factor (the audit's `(n−1) ~ √dim(degree-2)`);
**(b)** rigorous residual decay `R_{j+1} ≤ γR_j + δ` (flat assembly is the
proven-at-99 fallback); **(c)** the ideal rate being γ at N=500 — the double-
coset probe's scaling obstruction (coset space m ~ 10⁴⁸⁹ at n=500) means
`c = σ₂(M)` cannot be computed directly; it equals γ iff rate dominance
extends to all card degrees k (λ₂ slowest), which step 2 verified for k ≤ 5
but is unproved for k ≥ 6. Gap (c) is now the leading research target: the
exact labeled-chain spectra (step 2) give the 2-card marginal rate γ exactly,
and the k≤5 rate dominance supports c = γ, but a general-k proof (or a
Hecke/isotypic eigenvalue formula `λ_λ(d)`) is needed to close it.

(4) **Assembly landscape (what is proved vs open).** Lean-proved: the
all-pairs assembly `tv_run_pointMass_le_of_pair_le` (no `(n−1)` factor, when
EVERY pair's t-step law is within s) and the transposition assembly
`aShuffleKernel_tv_run_pointMass_le_min` (pays `(n−1)`, when only adjacent
pairs are bounded). The all-pairs RATE `(1-q)^t` (121476 s incumbent) is
DP-verified for t ≥ 2 but NOT proved — the t=1 transient (`tv(1) > (1-q)^1`
at every n=9 instance) refutes any single-macro coupling proof, so a
multi-macro mechanism is required (2026-12-17 entry). The point-mass → TV
spectral assembly pays `√(N!)/2` (fatal at N=500); the word-level chi2 route
is closed by the `N!/2^(2rp)` support floor (~10^1025). **The open bridge is
therefore: a coupling/pair assembly that achieves the ideal spectral rate
without the (1−q) looseness and without the √(N!) obstruction.** This is the
main open mathematical step at N=500 and subsumes gaps (a)–(c).

(5) **Strategic consequence (corrected).** Three in-architecture U-levers
ranked by size, plus the one large lever: **(i)** the s_max Lyapunov
tightening — prove `s_max ≤ ρ^t` with the measured tight ρ at s=50 (2.4–4.1×,
U → ~56–96 k s extrapolated); **(ii)** the multi-macro all-pairs proof
(1.9×, U → 121476 s); **(iii)** P3/B1 (L: 228 → ~246 s). The large lever
remains the γ chain (~55×, U → ~4200 s), now with direct empirical support:
the true TV process hits γ²/macro at small n and the chain form tracks it
within ~1.3× where it holds at all. (i) and (ii) are the nearest proved-bound
targets and compose multiplicatively if both land; everything at the ~4200 s
scale routes through the γ-chain assembly bridge. The next highest-value work
is the general-k rate-dominance proof (closing gap (c): does the measured
small-n γ² rate persist at n=500?), then the s_max Lyapunov tightening, then
the multi-macro all-pairs proof.

**Status: spectrum side EXACT through degree 5; pair-coupling measured
1/p-rate-limited with the proven bound 2.4–4.1× loose against it; true TV
measured at the ideal γ² rate at small n; γ-chain assembly is the named open
bridge with empirical form-tracking. Certificate NOT COMPLETE.** Certified
intervals UNCHANGED: N=500 [228, 230496] s (ε=1/1000) and [228, 190476] s
(ε=1/100); N=99 [33, 482] s; N=52 [15, 2656] s; N=6 [9, 24]/[9, 33] s; N≤4
OPTIMAL. Next: general-k rate-dominance proof (gap (c)); s_max Lyapunov
tightening at s=50 (2.4–4.1×); multi-macro all-pairs coupling proof (1.9×);
P3/B1 and N=99 lower bound as parallel concrete levers.

**A2 increment 4 step 4 (k=6 labeled spectrum: p=2 full split EXACT and pinned;
p=3 law-roots EXACT at two s-independent rank-122 instances, degree-32 leftover
under enumeration) (2026-12-19).**

Extends the labeled-chain spectral results from degree 5 to degree 6.

(1) **p=2 instance (8,8), k=6 — full exact spectrum, pinned in tests.** Rank
32 = 2^5 (the p=2 rank sequence 2^{k−1} holds at k=6). Nonzero spectrum splits
completely over ℚ: `{1¹, (−1/14)¹⁵, (9/490)¹⁵, (−1/98)¹}`, zeros 64−32.
λ₂ = −1/14 with multiplicity C(6,2) = 15 exactly (divides at 15, not 16) — the
C(k,2) law holds at k=6. Extras: 9/490 ×15 — numerically equal to the headline
γ = |λ₂(10,50,m=5)| = 9/490, a coincidence of two different formulas, NOT a law
(its multiplicity is 1, 5, 15 at k=4,5,6, not C(k,2)) — and a NEW extra −1/98
×1. Every non-stationary rate is strictly below |λ₂| = 1/14 (rate dominance at
k=6). The 9/490 and λ₂ multiplicities coincidentally agree at k=6 (both 15) but
not at k=4,5 (1 vs 6, 5 vs 10), so the agreement is not a law.

(2) **p=3 instances (6,6,6) and (12,12,12), k=6 — law-roots EXACT, rank 122 at
both (s-independent), leftover degree 32.** Both have rank 122 = (3⁵+1)/2,
confirming the p=3 rank sequence depends only on (p,k), not pile size s. Law
roots divide exactly in both: λ₂ ×15 = C(6,2), r₃ ×20 = C(6,3), λ₂²/2 ×30,
−λ₂²/(s−2) ×24, all strictly below |λ₂| (rate dominance for the law roots).
Values: (6,6,6): λ₂=−2/15, r₃=1/45, λ₂²/2=2/225, −λ₂²/(s−2)=−1/225;
(12,12,12): λ₂=−2/33, r₃=2/495, λ₂²/2=2/1089, −λ₂²/(s−2)=−2/5445. Leftover
degree 32 (122 − 90) in both; complete rational-root enumeration of the
(6,6,6) leftover was attempted but hit the candidate-set cap (2,344,320 >
2,000,000), so the leftover remains UNEXAMINED — whether any leftover rate
dominates |λ₂|, i.e. whether rate dominance extends to the full p=3 k=6
spectrum, is open. Follow-up: rerun with a raised candidate cap, or compute
root moduli directly (sympy) on a cached leftover for a definitive verdict. The
(12,12,12) leftover is not separately enumerated. The k=5
instances had leftover 0 (full split); the degree-32 leftover is new at k=6, so
full rational split is NOT expected to hold at k=6 for p=3.

**Status: k=6 EXACT at p=2 (full split, rank 32, C(6,2) law, rate dominance,
pinned); p=3 law-roots EXACT at two s-independent rank-122 instances, degree-32
leftover UNEXAMINED (enumeration hit candidate cap). Certificate NOT COMPLETE.** Certified
intervals UNCHANGED: N=500 [228, 230496] s (ε=1/1000) and [228, 190476] s
(ε=1/100); N=99 [33, 482] s; N=52 [15, 2656] s; N=6 [9,24]/[9,33] s; N≤4
OPTIMAL. Next: general-k rate-dominance proof (gap (c)); s_max Lyapunov
tightening at s=50 (2.4–4.1×); multi-macro all-pairs coupling proof (1.9×);
P3/B1 and N=99 lower bound as parallel concrete levers.

**A2 increment 4 step 5 (k=7 law extension, PARTIAL — exact division;
ledger-only, the 90.5 s rank-64 charpoly is too slow to pin) (2026-12-19).**
The labeled-chain structural laws extend to k=7 at the cheap p=2 instance
(8,8): rank 64 = 2^6 (the p=2 rank sequence 2^{k−1}) and λ₂ = −1/14
multiplicity exactly C(7,2) = 21 (divides at 21, not 22) — both verified by
zero-remainder exact division. Full rational split did NOT complete: the
rational-root enumerator hit its candidate cap (17,339,904 > 2,000,000),
leaving a degree-42 leftover (64 − 1 − 21) UNEXAMINED, so rate dominance at
k=7 is NOT confirmed. The C(k,2) [λ₂] multiplicity law and the 2^{k−1} rank
sequence now hold for every k = 2..7; the combinatorial reading (λ₂'s
eigenspace indexed by the C(k,2) card pairs) SUGGESTS — does not prove — the
isotypic structure underlying the general-k rate-dominance proof (gap (c)).
The k≥6 leftovers (degree 32 at p=3 k=6, degree 42 at p=2 k=7) remain the
unexamined core.

**Status: k=7 rank + λ₂-multiplicity laws EXACT (ledger-only); k=7 full
spectrum / rate dominance OPEN (leftover 42 unexamined). Certificate NOT
COMPLETE.** Certified intervals UNCHANGED: N=500 [228, 230496] s (ε=1/1000)
and [228, 190476] s (ε=1/100); N=99 [33, 482] s; N=52 [15, 2656] s; N=6
[9,24]/[9,33] s; N≤4 OPTIMAL. Next: general-k rate-dominance proof (gap (c));
s_max Lyapunov tightening at s=50 (2.4–4.1×); multi-macro all-pairs coupling
proof (1.9×); P3/B1 and N=99 lower bound as parallel concrete levers.

**B1 per-card incidence lower bound — whole-deck relaxation assessed; single-riffle
kernel convention CORRECTED (2026-12-20).** Audit P3 / campaign Phase B1.

*Kernel correction (verified by brute force).* The true forward single-card position
kernel of the physical GSR model (`forward_noise` + `local_step`, reference.py) is
**P(old x → new y) = C(y,x)/2^(y+1) + C(s−1−y, s−1−x)/2^(s−y)** — i.e. `one_card_gsr`
(reference.py:311), the **K-form**. Brute force over all 2^s words at s=3,4 confirms
K_true == one_card_gsr and K_true ≠ the M-form. The Lean marginal
`singleRiffleLaw_singleCard_position_marginal` / `posMatrix_singleRiffleLaw`
(PositionKernel.lean:252) states the **M-form** C(x,y)/2^(x+1) +
C(s−1−x,s−1−y)/2^(s−x), which is exactly the **transpose** (backward distribution,
P(old · → new y)). Since `posMatrix μ x y = mass(μ.map (σ ↦ σ x)) y` reads "old x →
new y", the Lean `singleRiffleLaw` permutation convention is the **inverse** of the
Python `forward_noise` word→perm map (or vice versa). **This orientation must be
reconciled before B1 or A4 formalizes anything on `SingleRiffleMarginal`/
`PositionKernel` for a forward marginal.** An earlier "r_min = 9" computed from the
M-form was the wrong (backward) direction and is void; the campaign's "r_min ≥ 8"
expectation appears to rest on that backward value.

*Whole-deck r_min profile (exact Fractions s=4..64; floats s=128,256 — float
validated against exact at s=64: mean 4.812/sum 308 both ways).* Per-x r_min = min
riffles for K_s^t[x][·] to reach TV ≤ ε over s positions. Structure: **edges slowest
(≈ 8+log₂ s), center fastest (≈ 3–4)**. Mean r_min: 7.50 (s=4), 6.00 (s=8), 5.12
(s=16), 4.62 (s=32), 4.81 (s=64), 4.86 (s=128), **5.41 (s=256)** — the mean is
**RISING after s=32**, not plateauing. Min r_min ≈ 4–5 at s=64..256.

*Threshold arithmetic.* The per-card sum bound (total participations Σ_x r_min(x) ≤
cap·riffles) beats 228 s iff Σ_x r_min(x) > 228·cap/3 = **3800** at cap=50, i.e. mean
r_min > **7.6** at s=500. The uniform bound (min_x r_min(x)) is strictly weaker.

*Verdict — whole-deck route CLOSED (insufficient).* Whole-deck GSR mixes a card
*faster* than any cap-confined strategy, so r_min(whole-deck) is a valid but WEAK
lower bound on the true r_min. At the rising trend (5.41 at s=256), extrapolating to
s=500 gives mean ≈ 5.5–6 < 7.6 ⇒ Σ ≈ 2750–3000 < 3800 ⇒ time ≥ 3·Σ/cap ≈ 165–180 s
< 228 s. **The whole-deck relaxation does NOT move L(500).** A weak entropy variant
(each cap riffle adds ≤ log₂ cap ≈ 5.6 bits, need ≈ log₂ 500 ≈ 9 bits ⇒ t ≥ 2) is
also insufficient.

*Remaining B1 route — cap-pile r_min OPEN.* The campaign's r_min is defined "using
cap-sized piles": a card confined to ≤ cap-card windows, spread across N only through
many windows. A coverage/support-growth heuristic (support must reach ≥ (1−ε)N; each
riffle adds ≤ cap positions) would give r_min ≥ N/cap = 10 ⇒ 300 s > 228, but the
support-growth bound is **NOT rigorous** (moves are permutations; window-overlap
dynamics under free deterministic rearrangement are unresolved). Whether cap-pile
r_min ≥ 8 is the open question; it is a genuinely harder projection than the
whole-deck kernel and likely needs the `ProjectionTVExclusion` machinery.

**Status: B1 whole-deck relaxation CLOSED (mean r_min ~5.4 < 7.6, does not move L);
cap-pile r_min ≥ 8 OPEN; kernel orientation (forward=K-form vs Lean M-form transpose)
flagged for A4/B1 formalization.** Certified intervals UNCHANGED: N=500 [228, 230496]
s (ε=1/1000) and [228, 190476] s (ε=1/100); N=99 [33, 482] s; N=52 [15, 2656] s;
N=6 [9,24]/[9,33] s; N≤4 OPTIMAL. Next: rigorous cap-pile r_min (coverage bound) or
pivot to A2 (U) / A4 (production semantics, now doubly important given the kernel
orientation finding).

---

## 2026-12-21 — A3 quick win: general two-pile family for N ≤ 2·cap (review priority 1)

**Task (from `reviews/2026-12-21-progress-review.md`, priority 1):** generalize the
Lean-proved 99-card two-pile protocol to every N ≤ 2·cap, moving the N=52 and N=100
upper bounds. Implemented `plan_two_pile_family` in
`experiments/human_shuffle/routing.py` + `two_pile_family_actions` /
`two_pile_family_tv_bound`, wired into `planner.py` candidates, new test file
`tests/test_two_pile_family_planner.py` (9 tests).

**Family protocol.** `cut(0, m)` then, per phase (X+1 phases), `riffle(0, r0)`,
`riffle(1, r1)`, and (between phases only) `route_fixed(table)` with table
`((m−k, k), (k, o−k))`, o = n−m. Search over `max(1, n−cap) ≤ m ≤ min(n−1, cap)`,
`1 ≤ k < min(m, o)`, `1 ≤ X ≤ 4`, `1 ≤ r0, r1 ≤ 45`. **Exact rational TV bound**
`q_X + Σ_phases (d_m(r0) + d_o(r1))` with `q_X = fixed_exchange_tv(n, m, k, X)`
(original-pile count chain, hypergeometric target) and `d_s(r) = single_tv(s, r)`
(exact a-shuffle TV, Eulerian/ballot) — the same telescoping assembly proved for the
99-card family in `DeterministicFamily99.lean`; the general Lean theorem over
(n, m, k, X, r) is the pending certification. Cost is the interpreter's validated
pricing (not the formula); the search ranks by formula cost with a deterministic
tie-break (cheaper, then larger m — the certified 99 family is the m=50 split — then
tighter bound, then smaller k).

**Validation.** The 99-card instance reproduces the certified family148 plan exactly
(482 s, `cut(0,50)`, 12 actions, exact TV 0.0009401503924218058 < 1/1000 — the
Python mirror matches the Lean-certified scalar). All four reviewer parameter points
(N=52/100 at both ε) certify ≤ ε with the exact rational bound.

**Headline results (interpreter-priced, exact rational TV bound ≤ ε):**

| Instance | Split | k | X | r | Exact TV | Cost | Prior U |
|---|---|---|---|---|---|---|---|
| N=52, ε=1/100 | (8,44) | 7 | 2 | (11,16) | 0.00908 | **269 s** | 2656 s |
| N=52, ε=1/1000 | (7,45) | 6 | 3 | (14,19) | 0.00092 | **434 s** | — |
| N=99, ε=1/100 | (50,49) | 25 | 2 | (15,15) | 0.00987 | **296 s** | 482 s |
| N=100, ε=1/100 | (50,50) | 25 | 2 | (15,16) | 0.00819 | **305 s** | 3892 s |
| N=100, ε=1/1000 | (50,50) | 25 | 3 | (18,19) | 0.000977 | **482 s** | 3892 s |

Asymmetric splits beat the reviewer's balanced estimates at N=52 (the small pile mixes
fast, so fewer riffles are needed there); N=100 matches the reviewer's balanced point.
The reviewer's ~284/~476 s estimates used 6-s swaps; actual `route_fixed` 2×2 pricing
is 2 cuts + 2 stacks + 4 moves = 12 s, giving 296/482 s for the balanced points.

**Minor fixes (review §5):** (a) planner note "cost 147 is infeasible" → "a cost-147
plan is not certified by this family bound (the bound, not the grammar, is what fails —
NOT a proof of infeasibility)"; (b) `plan_deterministic_exchange` now reports the EXACT
certified TV scalar `q3 + 4*(d50(19)+d49(18))` ~ 9.4015e−4 via
`deterministic99_certified_tv()` instead of the rounded 1/1000 (gating stays at
1/1000, the theorem's stated bound); CLI prints the float first (the exact fraction
has a ~2^950-scale denominator); (c) deleted 13 untracked `dev/probe_*.lean` scratch
files (content captured in committed modules/tests).

**Caveat.** These non-99 upper bounds mirror the Lean-proved 99 structure but are NOT
yet machine-checked in Lean for general (n, m, k, X, r) — the general Lean theorem is
the pending certification (campaign item A3). The interpreter verifies legality and
pricing; the TV bound is exact rational arithmetic mirroring the proven assembly.

**Status: A3 planner piece DONE for N ≤ 2·cap; N=52 U 2656→269 s (ε=1/100), N=100
U 3892→305 s (ε=1/100) / 482 s (ε=1/1000); N=99 ε=1/100 U 482→296 s. Headline N=500
UNCHANGED [228, 230496] s (ε=1/1000). Next: general Lean theorem over (n,m,k,X,r)
(A3 certification), then A2 general theorem (priority 2).**

---

## 2026-12-21 — A2 general theorem (priority 2): the single-round labeled chain does NOT test ρ_k ≤ (c/√s)^k (negative result; conjecture must target the R-round cluster operator)

**Task (review priority 2):** state ρ_k ≤ (c/√s)^k, test against existing data, prove
for the cluster regime, isolate/attack k > K. "Stop toy-instance spectra that test no
stated conjecture."

**Existing exact data tested (the pinned labeled-chain spectra, `tests/test_labeled_spectrum.py`
+ `dev/human_shuffle_planner/labeled_spectrum.py`, recomputed live — no new toy
instances).** The single-round labeled-chain degree-k sector spectral radius ρ_k:

*Two-pile (p=2) family, exact:* **λ₂ = −1/(2(s−1))** verified at s = 4, 6, 8, 10, 20,
50 (each `match=True`). This is the degree-2 (pair) rate; it is **s-dependent but
k-INDEPENDENT**: at s=8, ρ_k = 0.0714286 for **every** k = 2, 3, 4, 5 (the 2-card pair
rate propagates unchanged through higher degrees — the dominant eigenvector is the pair
marginal, not a k-cluster).

**Conjecture test (p=2, s=8, fit c from k=2: c = √(|λ₂|·s) = 0.7559 ≈ 1/√2 = 0.7071):**

| k | ρ_k (single-round) | (c/√s)^k | ρ_k ≤ bound? |
|---|---|---|---|
| 2 | 0.0714 | 0.0714 | equality (fit) |
| 3 | 0.0714 | 0.0191 | **NO** |
| 4 | 0.0714 | 0.0051 | **NO** |
| 5 | 0.0714 | 0.00136 | **NO** |

**Negative result.** The single-round labeled-chain ρ_k is k-independent (= |λ₂| =
1/(2(s−1))), so ρ_k ≤ (c/√s)^k **fails for k ≥ 3** on this object. The toy single-round
spectra therefore test NO stated conjecture — confirming the review's diagnosis. The
conjecture ρ_k ≤ (c/√s)^k is about a **different object**: the **R-round macro operator
P^R restricted to the degree-k sector W_k** (equivalently, the cumulative cluster-mixing
rate), NOT the single-round chain. Mechanism (from increment-4-step-3): cards travel in
clusters ≥2 sharing a source pile; the sampling-without-replacement cumulant for an
a-card cluster is s^{−(a−1)}; pairs dominate ⇒ the R-round cluster rate ρ_k ≲ C_k·s^{−k/2}
= (√C_k/√s)^k, i.e. the conjecture with c = √C_k. The single-round chain measures only
the k=2 marginal and misses the cluster cumulant entirely.

**What the conjecture must say (restated precisely).** For the R-round ideal macro
operator P^R (the composition the γ-chain uses) on the degree-k labeled sector W_k:
**ρ_k(P^R) ≤ (c/√s)^{kR}** (or per-round (c/√s)^k composed R times), with c an explicit
constant, for s ≥ s_0 and k ≤ K; the k > K regime is isolated separately. The existing
exact data (λ₂ ladder, rate dominance k ≤ 5, the C(k,2)/C(k,3) multiplicity laws) is
consistent with c ≈ 1/√2 at the pair level but does NOT directly test the R-round
cluster rate — that requires either (i) an exact R-round spectral computation at a
calibration instance (forbidden as a toy instance unless it tests the stated conjecture),
or (ii) a structural cumulant/Schur-test proof of the cluster regime.

**Status: A2 conjecture RESTATED for the R-round cluster operator; single-round labeled
chain confirmed to test no conjecture (ρ_k k-independent = 1/(2(s−1))). The cluster-regime
proof (cumulant expansion + Schur test) and the k > K isolation remain the open research
core (gap (c) / rate dominance). Certified intervals UNCHANGED: N=500 [228, 230496] s
(ε=1/1000), [228, 190476] s (ε=1/100); N=99 [33, 482] s (ε=1/1000), [33, 296] s
(ε=1/100); N=52 [15, 269] s (ε=1/100), [15, 434] s (ε=1/1000); N=100 [—, 305] s
(ε=1/100), [—, 482] s (ε=1/1000); N=6 [9,24]/[9,33] s; N≤4 OPTIMAL. Next: cluster-regime
proof of ρ_k ≤ (c/√s)^k for the R-round operator, or pivot to the A2 residual telescope
(priority 3) which is the nearer bound-moving route at N=500.**

---

## 2026-12-21 — A2 residual telescope (priority 3): exact-trajectory empirical check SUPPORTS R_{j+1} ≤ γR_j + δ (measured per-step decay strictly below γ on all small instances) + §3.3 Lean groundwork (termwise comparison proved; summed sharp bound shown to need the routing-partition projection)

**Task (review priority 3):** prove the residual telescope `R_{j+1} ≤ γR_j + δ` and/or
use the routing-partition projection for non-final rounds — "the route from 230496 s to
a certified few-thousand-second U at N = 500".

**Part 1 — empirical decay check (exact full-deck TV trajectories, no simulation).**
`l2_overlap_chain.tv_decay` computes the EXACT TV trajectory of the ideal protocol on
small instances (via `calibrate_pair_coupling.exact_tv_trajectory`, support-capped exact
oracle) and the per-step ratios ρ_t = TV(t+1)/TV(t), compared against the membership-chain
eigenvalue γ = |λ₂| that the residual telescope assumes as its decay rate. Results
(t_max = 4; exact Fractions, printed as floats):

| instance | γ = \|λ₂\| | TV trajectory | ratios ρ_t |
|---|---|---|---|
| (n=8, p=2, r=3) | 1/6 ≈ 0.1667 | 1.0, 4.90e-1, 2.26e-2, 1.52e-3, 1.38e-4 | 0.490, 0.0461, 0.0671, 0.0909 |
| (n=8, p=2, r=4) | 1/6 ≈ 0.1667 | 1.0, 4.86e-1, 1.52e-2, 4.78e-4, 1.54e-5 | 0.486, 0.0314, 0.0314, 0.0322 |
| (n=9, p=3, r=3) | 1/3 ≈ 0.3333 | 1.0, 8.71e-1, 8.54e-2, 1.03e-2, 1.26e-3 | 0.871, 0.0980, 0.1202, 0.1224 |

**Finding: every asymptotic per-step ratio is strictly BELOW γ**, with margin 2–5×
(0.031–0.122 vs γ = 0.167–0.333). The ratios are non-decreasing in t and appear to
converge to a limit below γ, so the residual decays at least as fast as the chain rate:
**no counterexample to `R_{j+1} ≤ γR_j + δ` on any exactly-checkable instance**, and the
margin means a proved telescope with slack could absorb the per-round δ = d_s(r) term.
Caveats, honestly stated: (i) these are protocol-step ratios on the full ideal protocol,
not the residual component in isolation — the check tests the CONSEQUENCE of the telescope
(TV shrinking at ≥ γ per round), which is the only part the certificate actually needs;
(ii) small instances only; the headline check would be an exact trajectory at a calibration
instance near (n=500, p=10, r∈{19,21}), which exceeds the exact-oracle support cap;
(iii) this is empirical evidence, not proof — the telescope assumption remains unproved
and the certified intervals below are UNCHANGED. The check does however upgrade the
telescope assembly from "unfalsified conjecture" to "supported by exact small-instance
trajectories with 2–5× margin", which is what the priority-3 proof search should target.

**Part 2 — §3.3 Lean groundwork (`Shufflemath/FiniteDeck/MultiPhaseTelescope.lean`, commit
fd5fecc).** Proved: (a) `kernel_map_obsAlloc_eq_destAllocLaw`: mapping the phase kernel
output through the allocation observation equals `destAllocLaw` — the fiber law is a LEFT
inverse of the observation (`fiberLaw_recovers`), not definitionally transparent, so the
identity needs the recovery argument; (b) `actualProjectedError_le_actualPhaseTV`: the
allocation-level (projected) charge is termwise dominated by the full actual-phase TV
charge (data processing through the observation map). **Key structural finding:** the
summed sharp bound `TV(protocol) ≤ Σ actualProjectedError` is NOT provable by
Dobrushin-through-the-tail telescoping — the contraction through a shared actual tail
inherently yields the FULL per-phase TV, and `actualProjectedError ≤ actualPhaseTV` is
the wrong direction for that step. The summed projection-only bound requires the tail
protocol to be allocation-determined (the routing-partition projection of guide §3.3),
which remains open. An earlier draft attempting a false intermediate inequality was
abandoned; the module documents this and the termwise lemma is the honest increment.
The coarse `actualProtocol_tv_le_telescopeBound` (full charges) is unchanged and still
the certified route.

**Status: residual telescope SUPPORTED empirically (exact trajectories, ratios < γ with
2–5× margin, no counterexample) but unproved; §3.3 termwise comparison proved, summed
sharp bound routed to the open routing-partition projection. Certified intervals UNCHANGED:
N=500 [228, 230496] s (ε=1/1000), [228, 190476] s (ε=1/100); N=99 [33, 482] s
(ε=1/1000), [33, 296] s (ε=1/100); N=52 [15, 269] s (ε=1/100), [15, 434] s
(ε=1/1000); N=100 [—, 305] s (ε=1/100), [—, 482] s (ε=1/1000); N=6 [9,24]/[9,33] s;
N≤4 OPTIMAL. Next: structural proof attempt of the residual telescope
(R_{j+1} ≤ γR_j + δ, now with empirical margin to exploit) or the routing-partition
projection; either certifies the few-thousand-second U at N=500.**

## 2026-12-21 — A2 residual telescope (priority 3): §3.3 routing-partition projection bound PROVED in Lean (`actualProtocol_tv_le_projectedTelescopeBound`) — non-final rounds charged at the allocation level; only δ_final at full order

**Task (review priority 3, lever 2):** "use the routing-partition projection for
non-final rounds" — the route from 230496 s to a certified few-thousand-second U at
N = 500.  **LANDED** in `Shufflemath/FiniteDeck/MultiPhaseTelescope.lean`:

```
theorem actualProtocol_tv_le_projectedTelescopeBound (phis Fs μ) (hlen : phis.length = Fs.length) :
  TV(apply μ (actualProtocolKernel phis Fs), apply μ (idealProtocolKernel phis Fs))
    ≤ actualProjectedTelescopeBound phis Fs μ
```

where `actualProjectedTelescopeBound` charges each NON-final phase with
`actualProjectedCharge ph next K μ` — the allocation-level TV between the actual
(`actualPhaseKernel`) and ideal (`LocalPhase.kernel` with `idealPreResetKernel`)
phase outputs at the shared prefix law, observed through the NEXT phase's source
partition — each evaluated with the ACTUAL prefix law entering it; the FINAL phase
carries the full `actualPhaseTV` (the guide's δ_final; an empty tail is not
allocation-determined).  Under the chained routing layout (`next.P = ph.Q`) the
charge is exactly `LocalPhase.projectedError` (via `actualPhaseKernel_destAlloc` +
`kernel_map_obsAlloc_eq_destAllocLaw`).

**Proof mechanism (resolves the fd5fecc tension honestly).**  The earlier negative
result stands: Dobrushin-through-the-SHARED-ACTUAL-tail inherently yields the full
per-phase TV.  The sharp bound uses a different hybrid: peel phase 1 by the triangle
inequality at the mixed middle law (actual prefix ν₁ / ideal prefix ν₂), then

* Term 1 (tail): induction hypothesis at ν₁ — recursion on the actual prefix law;
* Term 2 (phase-1 difference through the IDEAL tail): `idealPreResetKernel` has rows
  constant on source-allocation fibers (`idealPreResetKernel_eq_comp_deterministic_
  fiberLaw`: H = comp (det obs) fiberLaw), so an ideal protocol tail over a nonempty
  phase list FACTORS, as a map on input laws, through the first phase's source
  allocation observation (`idealProtocolKernel_cons_apply_factor`), and a single
  Dobrushin contraction (coefficient ≤ 1) bounds the tail difference by the observed
  allocation TV (`idealProtocolKernel_cons_tv_le_map_sourceObs`).

No chained-layout hypothesis is needed for the raw bound; chaining only identifies
charges with `projectedError`.  Build evidence: `lake build Shufflemath.FiniteDeck.
MultiPhaseTelescope` and the full `lake build Shufflemath` aggregator both clean.

**What this moves and what it does not.**  The certified intervals are UNCHANGED —
the theorem is the structural half of lever 2, not yet a numeric U recomputation.
For context, the residual-aware assembly (A2 increment 3 tool, run fresh at N=500,
ε=1/1000: chain term (n-1)γ^R = 5.68e-5 at R=4 with γ=9/490, residual budget
9.43e-4) gives CONJECTURAL totals **flat: r=21, 4396.0 s** and **telescope: r=19,
4156.0 s** — the few-thousand-second U.  The remaining open pieces to certify it:
(a) the structural residual telescope R_{j+1} ≤ γR_j + δ (lever 1; empirically
supported with 2–5× margin per the 2026-12-21 decay check, commit 89343a6), (b)
bounding the projection charges themselves at N=500 (lever 2's numeric half — the
review expects them "at most d_s(r) and likely far smaller"), (c) the labeled
sectors / (n-1) constant / high-degree tail of increment 3.

**Status: NOT COMPLETE.  Certified intervals UNCHANGED: N=500 [228, 230496] s
(ε=1/1000), [228, 190476] s (ε=1/100); N=99 [33, 482] s (ε=1/1000), [33, 296] s
(ε=1/100); N=52 [15, 269] s (ε=1/100), [15, 434] s (ε=1/1000); N=100 [—, 305] s
(ε=1/100), [—, 482] s (ε=1/1000); N=6 [9,24]/[9,33] s; N≤4 OPTIMAL.  Next: (1)
numeric projection-charge computation for the certified N=500 routing plan (does
the allocation-level charge beat d_s(r)?); (2) structural proof of the residual
telescope; either moves the certified U toward the 4156–4396 s conjectural band.**

## 2026-12-21 — A2 priority 3 lever 2 (numeric half): routing-partition projection charges MEASURED for the first time — membership TV decays 0.10–0.39/round, drops below d_s(r) by rounds 3–4, and once within-pile mixing catches up the residual TV is ENTIRELY membership-level

**Task:** test the review's lever-2 estimate that "earlier rounds need only the
projection onto the routing partition (which cards go to which cell), whose TV is
at most d_s(r) and likely far smaller" — the numeric half of the projection-only
telescope proved in Lean earlier today (`actualProtocol_tv_le_projectedTelescopeBound`).

**Probe** (/tmp script, exact integer masses, `measure_overlap_tv` semantics —
riffles preserve pile spans as sets; the fixed-table route moves cards between
spans): per round t, push the exact deck law through the card→pile membership map
and compute TV against the uniform-membership reference (each of the
n!/∏s_i! membership tuples equally likely).  Instances (8,2,3), (8,2,4), (9,3,3),
(9,3,4); 4 rounds each; full-TV trajectory reproduces the 89343a6 decay check
exactly (same oracle semantics).  Results (mem = membership TV, d = d_s(r)):

| instance | d_s(r) | round 1 mem/d | round 2 mem/d | round 3 mem/d | round 4 mem/d | mem decay ratios |
|---|---|---|---|---|---|---|
| (8,2,3) | 1.445e-1 | 3.36 | 0.596 | 0.147 | 0.0501 | 0.177/0.247/0.340 |
| (8,2,4) | 7.275e-2 | 6.68 | 0.700 | 0.209 | 0.0298 | 0.105/0.299/0.142 |
| (9,3,3) | 6.771e-2 | 12.9 | 3.57 | 1.20 | 0.467 | 0.278/0.336/0.389 |
| (9,3,4) | 3.255e-2 | 26.8 | 5.90 | 2.07 | 0.657 | 0.220/0.351/0.318 |

**Findings.** (1) Data processing verified: mem_TV ≤ full_TV at every round of
every instance.  (2) **Round 1 is a transient**: mem_TV ≈ full_TV and 3–27× LARGER
than d_s(r) — the estimate "projection TV ≤ d_s(r)" does NOT hold at round 1
(round-1 membership reflects the global non-uniformity of the ordered start deck,
not the per-pile riffle bias); round 1 is the chain term's (n-1)γ^R territory, not
the residual's.  (3) **From round 2 on, membership TV decays 0.10–0.39 per round**
and falls below d_s(r) by rounds 3–4 (instance-dependent).  (4) **Striking
identity**: at (8,2,4) round 3, full_TV = mem_TV EXACTLY (5.0962e-2) — the
within-span law is conditionally uniform, so the residual TV is entirely at the
routing-partition level.  At (8,2,3) round 3 and (9,3,3) round 4, full and mem are
within 5% of each other.  Once within-pile mixing catches up, the residual is
membership-driven — precisely the regime the projection-only telescope charges at
the allocation level.

**Caveats.** Small instances (n ≤ 9), 4 rounds — transient-dominated; the probe
measures projection-vs-UNIFORM (the exclusion side), not the Lean charge's
actual-vs-ideal comparison at the shared actual prefix law (the structural bound
charge ≤ prefix-membership discrepancy ≤ full TV still dominates it); N=500
membership supports are astronomical, so the headline instance needs bound
arguments, not exact computation.

**Status: NOT COMPLETE.  Certified intervals UNCHANGED: N=500 [228, 230496] s
(ε=1/1000), [228, 190476] s (ε=1/100); N=99 [33, 482]/[33, 296]; N=52
[15, 269]/[15, 434]; N=100 [—, 305]/[—, 482]; N=6 [9,24]/[9,33]; N≤4 OPTIMAL.
The projection telescope is proved (structural) and its charges measured
(supportive, small instances).  Next: (1) bound the N=500 membership charges
rigorously (does the membership decay persist at scale?  — pair with the residual
telescope R_{j+1} ≤ γR_j + δ, empirically supported per 89343a6); (2) wire the
membership-level residual into the increment-3 assembly (flat R·p·d_s(r) →
membership charges for rounds 1..R-1 + d_s(r) final) and re-estimate the
certified-U route toward the 4156–4396 s conjectural band; (3) cluster-regime
ρ_k ≤ (c/√s)^k (A2 research core).**

## 2026-12-21 — A2 priority 3 lever 1 RESOLVED (paper proof): the residual does NOT accumulate — ideal-uniform preservation + data processing give TV(actual, ideal) ≤ (round-1 injection), provable WITHOUT the conjectured γ-contraction

> **WITHDRAWN 2026-12-22 (review §2, addendum 16): "the residual does NOT
> accumulate" is FALSE.** Step 4 above assumes the ideal state stays uniform
> within piles after routing — it does not: a routed pile is a *stack of
> slices from different source piles*, so its order carries source information
> that a finite riffle does not fix. Exact counterexample (N=4, two piles of 2,
> one pass, swap one card per pile): TV(actual, ideal) by round is
> 0.3125, **0.4258**, 0.3701, 0.2527 — the round-2 value exceeds round 1. The
> Lean theorem `pileProtocol_tv_le_single_injection` is true but only covers
> more riffling on the *same* piles; its `hfix` cannot be discharged across a
> route — stop trying. The "99-card telescope ~4× loose, sharp value
> `q3 + 1·bound`" remark below is also unsupported and withdrawn. The **flat**
> residual `Σ_i d_{n_i}(r)` per round is valid and is what the trace-certificate
> planner family uses. The 4156 s figure below used the smaller (false)
> residual — dropped; 4396 s is not a target either (its plan has 4 routes but
> the last follows the final riffle, so only 3 mix).

**Task:** review priority 3 lever 1 — "prove the residual is contracted by later
rounds (telescope R_{j+1} ≤ γR_j + δ)," the conjectural gap (b).  The conjectured
telescope would give residual ≤ p·d_s(r)/(1-γ).  This entry resolves the residual
*without* any γ-contraction hypothesis: it is provably **non-accumulating**.

**Finding.**  For the routing/pile-family protocol (rounds of [within-pile riffle,
routing]; ideal comparison = [uniform within-pile mix, routing]), the actual-vs-ideal
deviation satisfies

    TV(actual_R, ideal_R)  ≤  TV(actual_1, ideal_1)  ≤  Σ_piles d_s(r) = p·d_s(r),

i.e. it does **not accumulate across rounds**.  Proof mechanism (all ingredients
exist in the library):
1. The ideal kernel resets each pile to uniform every phase — `pileIdealKernel i =
   permutationActionKernel (pileIdealNoise i)` with `pileIdealNoise` the **uniform**
   per-pile law (`EmbedRowBound.lean:22-35`).  So the ideal state I_j is
   uniform-within-piles for every j ≥ 1 (cuts preserve this: a slice of a uniform
   arrangement is uniform).
2. The within-pile riffle preserves uniformity (uniform is stationary for finite
   GSR), so the physical kernel K_j *fixes* the ideal state: I_j·K_j = I_j.
3. Data processing (`Dobrushin.dobrushin_contraction`, `dobrushinCoeff_le_one`,
   `Dobrushin.lean:285`): TV(A_{j-1}·K_j, I_{j-1}·K_j) ≤ coeff·TV(A_{j-1}, I_{j-1})
   ≤ TV(A_{j-1}, I_{j-1}).
4. Triangle split at phase j: TV(A_j, I_j) ≤ TV(A_{j-1}·K_j, I_{j-1}·K_j)
   + TV(I_{j-1}·K_j, I_{j-1}·J_j).  The second term is **zero** because
   I_{j-1}·K_j = I_{j-1} = I_{j-1}·J_j (step 2 + ideal reset).  So
   TV(A_j, I_j) ≤ TV(A_{j-1}, I_{j-1}) — the deviation is injected once (round 1,
   from the ordered start, ≤ p·d_s(r) by product sub-additivity) and contracts
   (or at worst persists) thereafter.

**Contrast with the proved telescope.**  `pileTelescope_list`
(`PileTelescope.lean:48`) proves TV ≤ `Σ_i bound_i` by charging each phase a fresh
*worst-case row bound* `∀ i d, tv (K i d) (Js i d) ≤ bound i`.  At phases ≥ 2 the
actual input is not worst-case — it is the contracted deviation — and evaluated at
the uniform ideal state the row-bound term is 0, not `bound i`.  Hence the summed
telescope is conservative by ≈ the number of phases.  Concretely the Lean-proved
99-family bound `q3 + 4·pileTelescopeBoundExact`
(`DeterministicFamily99.lean:214`) is ~4× loose; the sharp bound is
`q3 + 1·pileTelescopeBoundExact`.  (The 99 cost is protocol-fixed at 148 riffles,
so this does not move the certified 99 U unless the family is redesigned with fewer
passes — but it removes 4× of unnecessary slack from the residual analysis.)

**Impact on the N=500 certificate.**
- The residual in `TV ≤ (n-1)γ^R + residual` is the round-1 injection `p·d_s(r)`,
  **provable** — this resolves the review's lever 1 without the conjectured
  γ-contraction.  The review's telescope value `p·d/(1-γ) ≈ 1.019·p·d` is within
  1.8% of the sharp `p·d`; the practical r is unchanged.
- Assembly: residual `10·d_50(r) ≤ budget 9.432e-4` → **r ≥ 19**
  (d_50(19)=7.93e-5 ≤ 9.43e-5 < d_50(18)=1.586e-4), the same r as the telescope
  assembly.  The conjectured U (4156 s, r=19, 2 macros) is unchanged, but its
  residual leg is now provable; **only the chain term `(n-1)γ^R` (gaps a: the
  (n-1) constant, c: ideal rate / general-k dominance) remains conjectural.**
- The flat assembly `R·p·d_s(r)` (r=21) is now seen to be ~R× conservative.
- Consistent with the empirical decay check (89343a6): TV(actual, uniform)
  converges to the ideal rate rather than to a constant residual floor.

**Caveats.**  The proof is on paper (this entry); the Lean formalization — a sharper
"single-injection telescope" replacing the summed `pileTelescope_list`, or the
key lemma `TV(A·K, I·J) ≤ TV(A, I)` for uniform-preserving K and reset J at a
uniform I — is a named follow-up.  The derivation assumes the ideal state stays
uniform-within-piles through the deterministic cuts (slices of uniform are uniform);
verified informally, to be machine-checked.  If the assembly's "residual" is instead
the *labeled-sector* deviation rather than TV(actual, ideal), a short separate
comparison is needed (the labeled deviation is bounded by the deck-level
actual-vs-ideal TV up to the membership projection).

**Status: NOT COMPLETE.  Certified intervals UNCHANGED: N=500 [228, 230496] s
(ε=1/1000), [228, 190476] s (ε=1/100); N=99 [33, 482]/[33, 296]; N=52
[15, 269]/[15, 434]; N=100 [—, 305]/[—, 482]; N=6 [9,24]/[9,33]; N≤4 OPTIMAL.
The residual leg of the N=500 chain certificate is now provable (non-accumulating);
the chain term (n-1)γ^R remains the sole conjectural gap.  Next: (1) machine-check
the single-injection telescope in Lean (sharp residual, removes the 4× telescope
slack); (2) attack the chain-term gaps — (c) cluster-regime ρ_k ≤ (c/√s)^k and
(a) the (n-1) constant assembly — the genuine research core; (3) the membership
probe's round-1 transient and the rigorous N=500 membership bounds remain supportive
context for the projection leg.**

---

## 2026-12-21 — A2 research core (priority 2) ATTACKED: the shape (cluster) chain IDENTIFIES the conjecture's object — ρ_k is the pure degree-k rate; the review's ρ_4 = 4.1e-4 is EXACTLY reproduced (4.1036e-4) at the headline table; pair-product dominance ρ_k ≈ C_k·λ₂^{k/2} confirmed; conjecture holds with c ≈ 1.09

**Task (review priority 2, the genuine research core):** attack ρ_k ≤ (c/√s)^k
directly.  Prior entry (b5006ae) showed the single-round LABELED chain tests no
conjecture (its 2nd-modulus eigenvalue is k-independent = |λ₂|) and restated the
conjecture for the cluster object.  This entry computes the **shape chain**
(`membership_chain_shapes`: state = partition shape of k cards' pile memberships,
transition = independent multivariate-hypergeometric destination draws per
same-pile group — exactly the sampling-without-replacement cluster cumulant) at
the HEADLINE dense balanced 10×50 table, k = 2..8, exact char poly
(Faddeev-LeVerrier over Fractions) + Durand-Kerner float roots.

**Finding 1 — the pair marginal is again the universal dominant mode.**  The
2nd-modulus shape eigenvalue is λ₂ = 9/490 = 0.018367 for EVERY k = 2..8 (ratio
exactly 1.000 per degree).  Consistent with b5006ae: no single "spectral radius"
object decays in k; the decay must live in the QUOTIENT (the pure degree-k mode
after lower-degree content is projected out).

**Finding 2 — the shape spectrum is a degree-mode ladder, and the review's ρ_k is
its top rung.**  The full nontrivial spectra decompose into the persistent
lower-degree rates plus NEW modes at each degree:

| k | shapes p(k) | full nontrivial moduli (headline table) |
|---|---|---|
| 2 | 2  | λ₂ = 1.837e-2 |
| 3 | 3  | λ₂, **r₃ = 6.122e-4** |
| 4 | 5  | λ₂, r₃, **4.1036e-4**, 2.499e-5 |
| 5 | 7  | λ₂, r₃, 4.104e-4, 2.499e-5, 1.842e-5, 9.68e-7 |
| 6 | 11 | + 1.078e-5, 1.108e-6, 4.97e-7, 2.97e-8 |
| 7 | 15 | + 6.16e-7, 7.62e-8, 2.41e-8, 6.61e-10 |
| 8 | 22 | (float noise below ~2.4e-5; see caveat) |

The k=3 sub-pair mode is exactly **r₃ = 3/4900 = 6.122449e-4** (the labeled-chain
triple rate, `labeled_spectrum.py`) — the ladder's rungs are the pure degree-j
rates.  The k=4 NEW mode is **4.1036e-4**, an EXACT match to the review's
ρ_4 = 4.1e-4.  **This identifies the review's ρ_k as the pure degree-k (cluster)
rate — the spectral radius on W_k = V_k ⊖ V_{k−1}, the genuinely-k-card modes —
not any full-sector radius.**  The conjecture's object is now pinned: ρ_k in
"χ² ≤ Σ_{k≥2} dim(W_k)·‖P^R|_{W_k}‖²" is this top-rung rate (per round; R rounds
compose it).

**Finding 3 — pair-product dominance (the review's mechanism) confirmed.**  The
top-rung rate sits at the pair-product scale λ₂^{k/2}:
ρ_4/λ₂² = 4.1036e-4/3.3736e-4 = **1.22**;  ρ_8/λ₂⁴ = 3.25e-7/1.1381e-7 =
**2.86** (review value).  The mixing constant C_k grows SLOWLY (1.22 → 2.86 over
k = 4→8), exactly the "clusters of size ≥ 2, pairs dominate" cumulant heuristic:
a degree-k mode built from ⌊k/2⌋ pairs decays at λ₂^{⌊k/2⌋} ≈ s^{−k/2}, while a
single k-cluster decays faster (s^{−(k−1)}).

**Finding 4 — the conjecture holds numerically with an explicit constant.**  The
minimal c satisfying BOTH review data points (ρ_4 = 4.1e-4, ρ_8 = 3.25e-7) under
ρ_k ≤ (c/√s)^k is **c ≈ 1.093**; c = 1.1 gives (1.1/√50)^4 = 5.86e-4 ≥ 4.1e-4 and
(1.1/√50)^8 = 3.43e-7 ≥ 3.25e-7 (near-tight at k=8).  Equivalently
ρ_k ≤ (C_k·λ₂^{k/2}) with λ₂ < 1/s, so the s^{−k/2} decay is structural, and the
whole degree sum Σ_k dim(W_k)·ρ_k^{2R} is controlled once C_k is bounded for
k ≤ K — the k > K regime (C_k blow-up) remains the isolated research core.

**Proof-program state (what remains for the theorem).**  (i) Rigorous upper bound
on the top-rung rate: exact/norm bound on the shape-chain W_k block (Schur test or
exact root isolation), replacing the Durand-Kerner floats; (ii) the C_k bound for
k ≤ K from the pair-product comparison (a cluster of a ≥ 2 cards disperses at the
hypergeometric cumulant rate s^{−(a−1)} ≤ λ₂·const — provable from the exact
`_group_dest_dist` law); (iii) the k > K isolation.  Note the shape chain is a
lumping of the labeled chain, so its rates are EVIDENCE for (and lower bounds on)
the labeled W_k radii the certificate needs; the labeled-sector quotient bound is
the matching rigorous object.

**Caveats.**  (1) Durand-Kerner floats lose precision for modes below ~1e-5 at
k ≥ 5 (the k=8 sub-2.4e-5 spectrum is noise; the review's ρ_8 = 3.25e-7 comes
from a finer computation and is consistent with the ladder).  (2) The k=4
identification is solid (well-separated root, exact match).  (3) This entry TESTS
the stated conjecture at the headline instance (sanctioned by the review: "use
existing spectra only to test a stated general conjecture"); it is not a new toy
instance, and the proof items (i)–(iii) remain the deliverable.

**Status: NOT COMPLETE.  Certified intervals UNCHANGED: N=500 [228, 230496] s
(ε=1/1000), [228, 190476] s (ε=1/100); N=99 [33, 482]/[33, 296]; N=52
[15, 269]/[15, 434]; N=100 [—, 305]/[—, 482]; N=6 [9,24]/[9,33]; N≤4 OPTIMAL.
The residual leg is proved (non-accumulation; `tv_apply_le_of_fixpoint` now in
Dobrushin.lean, bd59e48); the chain term (n-1)γ^R remains the sole conjectural
gap, and its degree-tail leg (c) now has its object identified, its mechanism
confirmed, and its constant fitted (c ≈ 1.09).  Next: (1) rigorous W_k-block
bound for the top-rung rate (exact root isolation / Schur test); (2) the C_k
pair-product comparison proof for k ≤ K; (3) the (n-1) constant assembly (gap
(a)); (4) k > K isolation.**

## 2026-12-21 — A2 research core, RIGOROUS upgrade: the shape-chain spectrum is an EXACT cumulative divisibility ladder; ρ_k identified as the top root of the quotient R_k = Q_k/Q_{k−1}; BOTH review data points reproduced (ρ_4 = 4.1e-4, ρ_8 = 3.25e-7); rigorous ρ_4, ρ_5; conjecture holds with c = 1.1

Follow-up to the 2026-12-21 "shape chain IDENTIFIES the conjecture's object"
entry, replacing the Durand-Kerner float spectrum with **exact rational
arithmetic** (`Fraction` + zero-remainder polynomial division; no float in the
factorization or divisibility claims).  Artifacts: probe
`dev/human_shuffle_planner/shape_chain_ladder.py` and
`tests/test_shape_chain_ladder.py` (8 tests, all exact, pass in 39 s).  Instance:
the headline dense balanced 10×50 table (p=10, s=50, m=5), degrees k = 2..8.

**Finding 1 — EXACT factorization with universal factors.**  For every degree
k ≥ 3 the shape-chain characteristic polynomial factors over ℚ as

    χ_k(x) = (x − 1) · (x + 9/490) · (x − 3/4900) · Q_k(x),   Q_k monic, deg = p(k) − 3,

and χ_2(x) = (x − 1)(x + 9/490) (no triple factor: a 3-card mode needs ≥ 3
cards).  The three left factors are **universal and exact**: the stationary mode
(x − 1); the PAIR mode λ₂ = −9/490 (the degree-2 sector theorem's rate, already
rigorous in `l2_overlap_chain`); and the TRIPLE mode r₃ = 3/4900 = the labeled
r3 formula 2(p−2)(s−m)/(p·s(s−1)(s−2)) at p=10, s=50, m=5.  So the "degree-mode
ladder" seen in floats is an exact rational fact: λ₂ and r₃ are roots of χ_k at
*every* degree (verified by exact evaluation, not just division), and Q₃ = 1
(χ₃ splits completely).

**Finding 2 — the ladder is CUMULATIVE (exact).**  Q₃ | Q₄ | Q₅ | Q₆ | Q₇ | Q₈
exactly (polynomial gcd, zero remainder, every step).  Hence Q_k = Q_{k−1}·R_k
with R_k := Q_k/Q_{k−1} the "genuinely-new degree-k" factor, and the whole
spectrum nests — every eigenvalue of degree k−1 is an eigenvalue of degree k.

**Finding 3 — IDENTIFICATION of ρ_k (resolves the b5006ae ambiguity).**  The
review's W_k-quotient rate is the **top-modulus root of R_k = Q_k/Q_{k−1}**, NOT
of Q_k.  (The top root of Q_k is *constant* = ρ₄ for all k by the nesting — which
is exactly why the earlier "2nd modulus of the full chain" reading gave a
k-independent rate, the b5006ae negative result.  The genuinely-k-card decay is
isolated in the successive quotients R_k.)  We reproduce BOTH review data points:

| k | deg R_k | ρ_k (top \|R_k\|)        | review ρ_k | (1.1/√s)^k | c_k = √s·ρ_k^{1/k} |
|---|---------|--------------------------|------------|------------|---------------------|
| 4 | 2       | **4.1035940518e-4 RIG**  | 4.1e-4 ✓   | 5.86e-4    | 1.0064              |
| 5 | 2       | **1.8421697e-5 RIG**     | —          | 8.70e-5    | 0.7990              |
| 6 | 4       | 1.078066e-5 (float)      | —          | 1.34e-5    | 1.0510              |
| 7 | 4       | 6.163219e-7 (float)      | —          | 2.07e-6    | 0.9169              |
| 8 | 7       | 3.252334e-7 (float)      | 3.25e-7 ✓  | 3.43e-7    | 1.0927              |

R₄ and R₅ are quadratics, so ρ₄ and ρ₅ carry **rigorous** intervals (exact
quadratic formula + rational bisection of the discriminant, width < 1e-16
relative): ρ₄ ∈ [4.10359405153e-4, 4.10359405181e-4], ρ₅ = 1.8421697e-5.  The
k=8 value 3.252334e-7 matches the review's independent 3.25e-7 to 3 sig figs
(the deg-7 R₈ root is a float diagnostic, but the agreement is strong).

**Finding 4 — the conjecture holds with an explicit constant.**  ρ_k ≤ (c/√s)^k
for all 4 ≤ k ≤ 8 with **c = 1.0927** (binding degree k=8, near-tight); rounded
up **c = 1.1**, matching the review's 0.155^k ≈ (1.1/√s)^k.  Per-degree minimal
constants c_k peak at k=8 (1.093); k=5,7 even admit c < 1.  Pair-product
constants: ρ₄/λ₂² = 1.216, ρ₈/λ₂⁴ = 2.857 (slowly growing C_k), i.e.
ρ_k ≈ C_k·λ₂^{k/2} ≈ C_k·s^{−k/2} — the "clusters of size ≥ 2, pairs dominate"
cumulant mechanism, now with exact factors and rigorous low-degree rates.

**Finding 4b — the fixed-c conjecture may NOT extend to all k (c_k is growing).**
The per-degree minimal constant c_k = √s·ρ_k^{1/k} is *increasing* in k, not
settling: even degrees c₄ = 1.0065, c₆ = 1.0512, c₈ = 1.0927 (≈ +4% per 2
steps); odd degrees c₅ = 0.799, c₇ = 0.917 (also rising).  Equivalently the
2-step decay ratio ρ_{k+2}/ρ_k grows (ρ₆/ρ₄ = 0.0263, ρ₈/ρ₆ = 0.0302), so ρ_k
decays *more slowly* at higher k.  If this trend continues, ρ_k^{1/k} does not
converge below a fixed c/√s and the conjecture ρ_k ≤ (c/√s)^k with a single
constant c would FAIL for large enough k — i.e. the review's "k > K research
core" may not be merely unproved but possibly false as stated (a genuine C_k
blow-up), or it may require a larger / k-dependent constant.  This is an
extrapolation from k ≤ 8 (ρ₈ is float but matches the review's independent
3.25e-7); whether c_k converges (conjecture survives with a bigger c) or blows
up (conjecture false) is exactly the k > K structural question.  **Computational
note:** k = 9 is OUT OF REACH by exact Faddeev–LeVerrier over ℚ (the 30×30
Fraction char-poly blows up superpolynomially — >5 min, no result), so the k > K
regime cannot be settled by pushing the degree; it needs the structural
cumulant/Schur argument (proof item iii), not more sampling.

**Proof-program state.**  Item (i) — rigorous top-rung bound — is now ACHIEVED at
the calibration degrees (rigorous ρ₄, ρ₅ via exact quadratic + bisection), and
the object is exactly identified (ρ_k = top root of R_k).  What remains for the
theorem: (i′) extend the rigorous bound to all k (Sturm/exact root isolation on
R_k for k ≥ 6, or a Schur test on the W_k block); (ii) the C_k bound for k ≤ K
from the pair-product comparison (a cluster of a ≥ 2 cards disperses at the
hypergeometric cumulant rate s^{−(a−1)} ≤ λ₂·const — provable from the exact
`_group_dest_dist` law); (iii) the k > K isolation.  The cumulative-ladder
structure (Q_{k−1} | Q_k) is itself a candidate structural theorem: if it holds
for all k (not just the headline table), the genuine degree-k rates are isolated
in the quotients R_k, which is exactly the object the certificate needs.
**Generality check (this commit):** the factorization AND the cumulative ladder
hold on three further instances — p=5/s=50/m=10, p=4/s=20/m=5, p=6/s=30/m=5 —
with the TABLE-SPECIFIC universal factors λ₂ = −(s−m)/(s(s−1)) and
r₃ = 2(p−2)(s−m)/(p·s(s−1)(s−2)) (verified by exact division, k=3..6).  Pinned
by `TestLadderGenerality` (p=5/s=50).  So the ladder is a structural property of
the shape chain, not an artifact of the 10×50 headline table — strengthening its
status as a theorem candidate (a filtration of the shape-chain state space).

**Caveats.**  (1) Exact arithmetic carries huge Fraction denominators by k=8
(deg Q₈ = 19); factorization and divisibility are exact regardless, but the k ≥ 6
root VALUES are float diagnostics.  (2) The shape chain is a lumping of the
labeled chain, so its rates are evidence/lower bounds for the labeled W_k radii;
the labeled-sector quotient bound is the matching rigorous object.  (3) This
entry TESTS the stated conjecture at the headline instance (sanctioned by the
review); the proof items (i′)–(iii) remain the deliverable.

**Status: NOT COMPLETE.  Certified intervals UNCHANGED: N=500 [228, 230496] s
(ε=1/1000), [228, 190476] s (ε=1/100); N=99 [33, 482]/[33, 296]; N=52
[15, 269]/[15, 434]; N=100 [—, 305]/[—, 482]; N=6 [9,24]/[9,33]; N≤4 OPTIMAL.
The residual leg is proved (`tv_apply_le_of_fixpoint`, bd59e48); the chain term
(n-1)γ^R remains the sole conjectural gap, and its degree-tail leg (c) now has
its object EXACTLY identified (ρ_k = top root of R_k = Q_k/Q_{k−1}), BOTH review
points reproduced, rigorous low-degree rates, and the constant fitted (c = 1.1).
Next: (1) extend the rigorous bound to all k (Sturm / Schur test on R_k);
(2) the C_k pair-product comparison proof for k ≤ K; (3) the (n-1) constant
assembly (gap (a)); (4) k > K isolation; (5) B2 rate lower bound (untouched).**

---

## 2026-12-21 — (A) INTEGER fraction-free F–L breaks the k=9 wall (exact χ₉, χ₁₀; Q₈|Q₉, Q₉|Q₁₀); fixed-c conjecture FAILS at k=10 (c₁₀ = 1.2323 > 1.1); (B) LADDER MECHANISM FOUND: the random-card-REMOVAL kernel intertwines the shape chains, M_k P_k = P_k M_{k−1} exactly — the cumulative ladder becomes a THEOREM

> **CORRECTED later the same day by rigorous certification (entry below).**
> The values ρ₁₀ = 2.583890e-8 and c₁₀ = 1.2323 in this entry are FLOAT
> Durand–Kerner artifacts. Exact-rational Sturm + dominant-bound certification
> gives ρ₁₀ = 1.1073923798e-8 (the float DK value exceeds the rigorous
> dominant bound 1.1095e-8 — impossible — and is off by 2.33×) and
> c₁₀ = 1.132179. The "fixed-c FAILS at k=10" conclusion survives only in
> weakened form (c₁₀ = 1.132 > 1.1 by 2.9%, not 12%); the "explosive growth /
> 3× jump / ρ₁₀/ρ₈ = 0.0794 / decay slower than s^{−k/2} by factor 3.1"
> narrative is REFUTED — the true two-step ratio is ρ₁₀/ρ₈ = 0.03405. The
> Caveats' claim that conclusions are "robust to few-% DK error" was wrong:
> the DK error at k=10 is 133% and changes the conclusion qualitatively.

**Artifacts.** `dev/human_shuffle_planner/shape_chain_int_ladder.py` (integer
fraction-free Faddeev–LeVerrier + removal-kernel intertwining + ladder checks) and
`tests/test_shape_chain_int_ladder.py` (11 tests, 8 s: int/frac F–L agreement at
k=4..6; intertwining + injectivity at k=4..7 headline and k=4..5 at p=5/s=50;
kernel = explicit card-removal formula).  Probe default run reproduces every
previously committed rate (ρ₅ = 1.842170e-5, ρ₆ = 1.078066e-5,
ρ₇ = 6.163219e-7, ρ₈ = 3.252334e-7) and extends the intertwining to k=8.

**(A) The k=9 wall was a REPRESENTATION problem, not a size problem.**  The
Fraction Faddeev–LeVerrier (`_char_poly`) blew up superpolynomially at n=30
because every entry is a Fraction reduced by gcd at every step.  The integer
version scales the shape matrix by d = lcm of entry denominators (A = d·M), runs
the F–L recursion over **Z** — M_j = A·M_{j−1} + c_j·I, c_j = −tr(A·M_{j−1})/j,
divisions EXACT over Z because c_j = ±e_j(eigenvalues of A) is an integer
polynomial in the entries (asserted at every step) — and recovers
χ_M(x) = d^{−n}·χ_A(d·x), i.e. the x^{n−j} coefficient is q_j/d^j (one Fraction
per coefficient, reduced once).  All intermediate arithmetic is big-int
multiply/add with NO per-entry gcd.  VALIDATED: identical to the Fraction F–L at
k = 4..8 (cross-checked both ways).  Results at the headline 10×50 table:

| k | n = p(k) | build | intFL | deg Q_k | ladder | deg R_k | ρ_k (float DK) | c_k = √s·ρ_k^{1/k} |
|---|---------|-------|-------|---------|--------|---------|----------------|----------------------|
| 9 | 30 | 91 s | **0.32 s** | 27 | Q₈\|Q₉ EXACT | 8 | 2.266489e-8 | **1.0002** |
| 10 | 42 | 308 s | **1.8 s** | 39 | Q₉\|Q₁₀ EXACT | 12 | 2.583890e-8 | **1.2323** |

(k=9 previously took > 5 min and was abandoned; the integer method does the
whole 30×30 char-poly in 0.32 s.)  Factorization by the universal factors
(x−1)(x+9/490)(x−3/4900) is EXACT at k=9, 10; the top roots are near-real
complex conjugate pairs (DK float; the exact factorization/divisibility are
rigorous regardless).

**THE FIXED-c CONJECTURE FAILS AT k=10.**  c₁₀ = 1.2323 > 1.1 (the review's
conjectured constant) and > every constant tested so far; (1.1/√s)^10 =
8.3e-9 < ρ₁₀ = 2.58e-8, a factor 3.1 short.  The per-degree constants split by
PARITY and both series GROW:

- even k: c₄ = 1.0064, c₆ = 1.0510, c₈ = 1.0927, c₁₀ = **1.2323**
  (increments +0.045, +0.042, +0.140 — the k=8→10 jump is 3× the earlier ones);
- odd k: c₅ = 0.7990, c₇ = 0.9169, c₉ = **1.0002** (+0.118, +0.083).

Two-step decay ratios grow: ρ₆/ρ₄ = 0.0263, ρ₈/ρ₆ = 0.0302, ρ₁₀/ρ₈ = **0.0794**.
The genuinely-new rates are decaying SLOWER than s^{−k/2}.  Consequences:
(1) no fixed-c bound ρ_k ≤ (c/√s)^k can hold with c ≤ 1.23, and if the even
series keeps growing at this rate the bound fails for EVERY c; (2) the bound
must carry a growing prefactor, ρ_k ≤ C_k·s^{−k/2}, and the open question is
sharpened: is C_k polynomial in k (benign — the TV sum Σ_k dim(W_k)ρ_k^{2R}
still converges) or exponential (fatal)?  k=11, 12 are being computed now
(integer F–L makes them feasible) to see whether the series converges or blows up.

**(B) THE LADDER MECHANISM: the random-card-REMOVAL kernel.**  The cumulative
divisibility Q_{k−1} | Q_k was an exact OBSERVATION with no explanation.  The
mechanism is a purely combinatorial, TABLE-INDEPENDENT kernel:

> P_k(λ → μ) = (#cards of shape λ whose removal yields μ) / k,  λ ⊢ k, μ ⊢ k−1

(remove one card from a block of size a: the block shrinks to a−1, or vanishes
if a = 1; re-sort).  P_k is row-stochastic, supported exactly on the Young
lattice's "remove one box" relation.  Then, EXACTLY over Q:

> **M_k · P_k = P_k · M_{k−1}**

verified at k = 4..8 (headline 10×50; rank P_k = p(k−1), injective, at every
level) and k = 4..6 at p=5/s=50/m=10 and p=4/s=20/m=5.  The Sylvester system
M_kΦ = ΦM_{k−1} has nullspace dimension exactly p(k−1) at k−1 = 3, 4, 5 (all
shared eigenvalues simple), and the nonnegative injective solution it contains
IS the removal kernel — found by solving the system, then recognized entrywise.

**Mechanism — BOTH LEGS NOW PROVED (mathematically).**

*Leg 1 (intertwining identity).*  Each block's destination-count law is the
multivariate hypergeometric — sampling WITHOUT replacement.  The classical
exchangeability/marginal property: removing a uniformly random element of a
sample without replacement leaves a uniform sample of size one less (a uniform
g-subset with a uniformly chosen element removed is a uniform (g−1)-subset).
Blocks live in distinct source piles, hence route independently; a uniform card
removal therefore decouples blockwise — the removed card's block drops from g
to g−1 cards (still hypergeometric(g−1), by the marginal property, the removal
being independent of the routing draw) and the other blocks are unchanged —
exactly the (k−1)-chain's law on the reduced shape.  Hence "route k cards, then
remove a random card" (LHS of M_kP_k = P_kM_{k−1}) equals "remove a random
card, then route k−1 cards" (RHS) in law on shapes: the shape is a function of
the total destination-count vector, and conditionally on the removed card's
block the two procedures produce identical joint laws on count vectors.  ∎
(Verified exactly at every tested level and table; the argument is now written.)

*Leg 2 (injectivity of P_k — dominance-maximality).*  Write U = k·P_k, so
(Ux)(λ) = Σ_{b ∈ λ} x(λ − b) for x on states(k−1).  Suppose Ux = 0 with x ≠ 0;
let μ* be dominance-maximal in supp(x), and take λ = μ* + a box in ROW 1 (always
a valid extension; w(λ, μ*) = μ*_1 + 1).  Any other subpartition μ' ⊂ λ arises
by removing one box from row a ≥ 2 of λ.  CLAIM: μ' ⊵ μ* strictly in dominance.
Proof of the claim: as a multiset μ' = μ* with +1 in row 1 and −1 in row a;
sorting, the row-1 surplus persists through the partial sums until the run of
rows equal to μ_a is exhausted, then cancels — so S_j(μ') = S_j(μ*) + 1 for
j before the run's end and S_j(μ') = S_j(μ*) after, with strict inequality at
j = 1 (μ'_1 = μ*_1 + 1).  Hence μ' ⊵ μ* and μ' ≠ μ* (row 1 differs), so
μ' > μ*.  Maximality of μ* then forces x[μ'] = 0 for all of them, leaving
(Ux)(λ) = (μ*_1 + 1)·x[μ*] = 0, so x[μ*] = 0 — contradiction.  Hence P_k is
injective for EVERY k and EVERY table (purely combinatorial; verified
empirically at p(k−1) = 3, 5, 7, 11, 15).  ∎

**Consequence — the ladder is a THEOREM.**  P_k injective + M_kP_k = P_kM_{k−1}
gives (M_k − λ)^n P_k = P_k (M_{k−1} − λ)^n, so
P_k maps the generalized λ-eigenspace of M_{k−1} into that of M_k injectively:
every eigenvalue of M_{k−1} is an eigenvalue of M_k with at least its
multiplicity.  Hence χ_{k−1} | χ_k over Q (cumulative ladder, with mechanism),
spec(M_k) = spec(M_{k−1}) ⊔ roots(R_k), and ρ_k — the review's W_k-quotient
rate — is the top-modulus root of R_k = Q_k/Q_{k−1}, the genuinely-new "degree-k
modes" sector.  This also explains WHY the naive "2nd modulus of the full chain"
reading gave a k-independent rate (the b5006ae puzzle): the full-chain second
modulus is the persistent pair mode λ₂; the decreasing ρ_k lives in the
successive quotients.

**Updated proof program.**  (i′) rigorous ρ_k for all k: the object is R_k's
top root; k=9, 10 roots are float DK (near-real pairs) — exact root isolation
(Sturm on R_k, or factorization if R_k splits over Q) is the remaining rigor
step; (ii) C_k bound for k ≤ K from the exact `_group_dest_dist` hypergeometric
law — now REFRAMED by (B): ρ_k lives in the quotient M_k/im P_k (the "new card"
sector), so the cumulant/Schur argument should target that quotient directly;
(iii) k > K isolation — now sharpened by (A): the fixed-c form is FALSE as
conjectured; the deliverable is the growth law of C_k (polynomial vs
exponential), with k=11, 12 data incoming; (iv) ~~combinatorial proof that
rank P_k = p(k−1)~~ **DONE** (dominance-maximality argument, above — Leg 2);
(v) ~~written hypergeometric intertwining proof~~ **DONE as a mathematical
argument** (Leg 1, above); the REMAINING deliverable is the Lean formalization
of both legs (target: multivariate-hypergeometric marginal property ⇒
M_kP_k = P_kM_{k−1}, and the dominance-maximality injectivity ⇒ χ_{k−1} | χ_k
in the library).

**Caveats.**  (1) ρ₉, ρ₁₀ are float Durand–Kerner values (the exact χ₉, χ₁₀ and
the divisibility are rigorous); the c_k conclusions are robust to the few-% DK
error (the growth is 4–14% per step).  (2) The parity split of c_k is empirical
— no explanation yet; it may reflect two competing mode families in the
quotients.  (3) The intertwining identity and the injectivity of P_k are now
both proved as mathematical arguments (Legs 1–2 above) and verified exactly at
the tested levels/tables; the Lean formalization is the remaining step.
(4) The shape chain remains a lumping of the labeled chain: its rates are
evidence/lower bounds for the labeled W_k radii.

**Status: NOT COMPLETE.  Certified intervals UNCHANGED: N=500 [228, 230496] s
(ε=1/1000), [228, 190476] s (ε=1/100); N=99 [33, 482]/[33, 296]; N=52
[15, 269]/[15, 434]; N=100 [—, 305]/[—, 482]; N=6 [9,24]/[9,33]; N≤4 OPTIMAL.
The residual leg is proved (`tv_apply_le_of_fixpoint`, bd59e48); the chain term
(n-1)γ^R remains the sole conjectural gap.  This entry: the k=9/10 wall is
broken (integer F–L), the ladder is a THEOREM with BOTH legs proved
(removal-kernel intertwining via hypergeometric exchangeability + injectivity
via dominance-maximality; Lean formalization remaining), and the fixed-c
conjecture is REFUTED at k=10 (c₁₀ = 1.2323), reframing the k>K deliverable as
the growth law of C_k.  Next: (1) k=11, 12 c_k data (running); (2) rigorous
root isolation for R₉, R₁₀; (3) ~~rank-P_k all-k proof~~ DONE (Leg 2); (4)
Lean formalization of Legs 1–2; (5) C_k quotient-targeted cumulant argument;
(6) (n−1) constant
assembly; (7) B2 rate lower bound (untouched).**

## 2026-12-21 — RIGOROUS CERTIFICATION of ρ₉, ρ₁₀, ρ₁₁: float Durand–Kerner REFUTED at k=10, 11; exact-rational toolkit (Rouché + Sturm + power sums) pins ρ to ~1e-20 absolute; all roots of R₅..R₁₁ are real; c₁₀ = 1.1322 (not 1.2323), c₁₁ = 1.0655 (not 1.8181)

**Artifacts.** `dev/human_shuffle_planner/rigorous_roots.py` (exact-rational
root certification toolkit: Rouché dominant bound via dyadic bisection, trace
bound, Newton power-sum bound, Sturm chain + real-root isolation, Rouché disk
test via Taylor shift at complex-rational centers; self-tests pass including
the 14-clustered-complex-roots regime) and
`dev/human_shuffle_planner/certify_r_ladder.py` (driver: loads exact Q_k/R_k
from `data/`, runs the full pipeline, prints rigorous ρ_k and c_k intervals).
Exact ladder polynomials persisted in
`dev/human_shuffle_planner/data/ladder_polys_k9_k11.py` (Q₈..Q₁₁, R₉..R₁₁)
and `data/ladder_polys_k5_k8.py` (R₄..R₈; R₄ = monic Q₄, since Q₃ is a
nonzero constant), ascending (num, den) pairs.

**THE FLOAT DK PIPELINE IS REFUTED AT k ≥ 10.**  The prior entry's ρ₁₀ =
2.583890e-8 and ρ₁₁ = 3.246328e-7 are Durand–Kerner artifacts on ill-conditioned
monic polynomials whose roots cluster at 1e-8..1e-10 scale.  Rigorous
certification (all exact rational arithmetic, no floats in any decision):

- **R₉ (deg 8):** Sturm finds 8 real roots.  Dominant bound ρ₉ < 2.266505e-8.
  Isolation pins the max-modulus root (NEGATIVE side) to
  ρ₉ ∈ [2.2664894485922037e-8, 2.2664894485942650e-8) — width 2.1e-20.
  c₉ = 1.000184.  The float DK value 2.266489e-8 was CORRECT (confirmed).
- **R₁₀ (deg 12):** Sturm finds 12 real roots.  Dominant bound ρ₁₀ <
  1.109520e-8 — the float DK value 2.583890e-8 EXCEEDS this bound and is
  IMPOSSIBLE (off by 2.33×).  Isolation pins ρ₁₀ ∈
  [1.1073923798352131e-8, 1.1073923798362223e-8) — width 1.0e-20, max-modulus
  root on the NEGATIVE side.  **c₁₀ = 1.132179** (not 1.2323).  Rouché disk
  tests at the DK seeds CONFIRMED 0 roots at all δ — the test correctly
  refuses bogus seeds (non-vacuous).
- **R₁₁ (deg 14):** Sturm finds 14 real roots.  Dominant bound ρ₁₁ <
  9.109545e-10 — the float DK value 3.246328e-7 is off by **357×**.
  Isolation pins ρ₁₁ ∈ [9.0961875994602043e-10, 9.0961875994684896e-10) —
  width 8.3e-22, max-modulus root on the POSITIVE side.  **c₁₁ = 1.065524**
  (not 1.8181).  R₁₁ has a rational root at 0 (constant term = 0): M₁₁ is
  singular — a new structural fact at k=11.  Disk tests confirmed 0 roots at
  the DK seeds (correctly refused).
- **R₅..R₈** (previously float-verified) now also rigorously certified with
  the same toolkit: ρ₅ ∈ [1.84216972271077e-5, 1.84216972271245e-5),
  ρ₆ ∈ [1.07806554401162e-5, 1.07806554401260e-5),
  ρ₇ ∈ [6.16321861154463e-7, 6.16321861155024e-7),
  ρ₈ ∈ [3.25233431889386e-7, 3.25233431889682e-7).  All roots real (Sturm
  2/2, 4/4, 4/4, 7/7).

**CORRECTED c_k SERIES (rigorous, 12+ digits).**  The "explosive growth"
narrative from the float DK artifacts is DEAD.  The true series grows GENTLY
and splits by parity:

- even k: c₄ = 1.006413, c₆ = 1.050975, c₈ = 1.092721, c₁₀ = **1.132179**
  (increments +0.045, +0.042, +0.039 — decelerating, NOT accelerating);
- odd k: c₅ = 0.799008, c₇ = 0.916885, c₉ = **1.000184**, c₁₁ = **1.065524**
  (increments +0.118, +0.083, +0.065 — decelerating).

Two-step decay ratios (rigorous): ρ₆/ρ₄ = 0.0263, ρ₈/ρ₆ = 0.0302,
ρ₁₀/ρ₈ = **0.03405** (NOT 0.0794); ρ₇/ρ₅ = 0.0335, ρ₉/ρ₇ = 0.0368,
ρ₁₁/ρ₉ = **0.0401**.  The ratios grow slowly and smoothly — consistent with
ρ_k ~ s^{−k/2}·C_k where C_k grows polynomially or sub-exponentially, NOT
the exponential blowup the float artifacts suggested.

**Fixed-c status — two questions separate.**  c₁₀ = 1.132179 > 1.1 — the
fixed-c ≤ 1.1 form is still refuted at k=10, but by 2.9% (not 12%), and the
odd series (c₉ = 1.000184, c₁₁ = 1.065524) is still below 1.07.  Both parity
series have DECELERATING increments (+0.045→+0.042→+0.039 even;
+0.118→+0.083→+0.065 odd), consistent with c_k converging to a limit ≤ ~1.2 —
but 4 points per parity is thin; k=12, 13 data settle the trend.  (Q1,
sharpness — the cluster-regime deliverable): does a fixed c exist with
ρ_k ≤ (c/√s)^k for all k?  The data say yes with c ≈ 1.2; the old c = 1.1 is
dead.  (Q2, TV convergence — what the certificate needs): the summand scale is
(c_k/√s)^{2kR}·dim(W_k); with √s ≈ 7.07 and c_k ≈ 1.13, ρ_k ≈ 0.16^k decays
fast, so the TV sum is comfortable by a wide margin for ANY c_k bounded below
~7 — Q2 is not in doubt from the data.  Only Q1 (the sharp constant) remains
the research question; the prior entry's "polynomial C_k vs exponential
(fatal)" framing conflated the two and was too strong.

**Structural findings.**  (1) ALL roots of R₅..R₁₁ are real (Sturm counts
match degrees exactly) — the "near-real complex conjugate pairs" from float DK
at k=9,10 were artifacts.  (2) The max-modulus root of R₉, R₁₀ is on the
NEGATIVE side; R₁₁'s is positive.  (3) R₁₁ has a root at 0 (M₁₁ singular,
nullity 1) — the first singular shape matrix in the ladder.  (4) The Rouché
disk test is non-vacuous: it confirmed 8 disks for R₉ (true roots) and 0 for
R₁₀, R₁₁ (bogus DK seeds), exactly as the rigorous isolation predicts.

**Updated proof program.**  (i′) rigorous ρ_k: DONE for k=4..11 (12+ digits);
k=12 build running (Q₁₂ persistence, ~48 min).  (ii) C_k bound: reframed — the growth is
gentle and decelerating; the cumulant/Schur argument should target the
quotient M_k/im P_k with the corrected data.  (iii) k > K isolation: the
fixed-c form is FALSE at c=1.1 but the growth is polynomial-looking; the
deliverable is a proof that c_k ≤ C for some C ≤ 1.2, or a polynomial bound
on C_k.  (iv) Legs 1–2: proved mathematically (prior entry); Lean
formalization remaining.  (v) The certification toolkit itself is now a
reproducible pipeline: `python3 dev/human_shuffle_planner/certify_r_ladder.py`
regenerates every interval above in 38 s.

**Caveats.**  (1) ρ₄ was certified after the main run: R₄ = monic Q₄ (Q₃ is
constant) is persisted in `data/ladder_polys_k5_k8.py`; ρ₄ ∈
[4.10359405178336e-4, 4.10359405178710e-4), both roots real, c₄ = 1.006413 —
the ENTIRE k=4..11 table is now rigorous.  (2) The parity split of c_k remains
empirical.  (3) The c_k intervals are computed from the rigorous ρ_k intervals
via float exponentiation for the final display — the ρ_k bounds themselves are
exact rationals.

**Status: NOT COMPLETE.  Certified intervals UNCHANGED: N=500 [228, 230496] s
(ε=1/1000), [228, 190476] s (ε=1/100); N=99 [33, 482]/[33, 296]; N=52
[15, 269]/[15, 434]; N=100 [—, 305]/[—, 482]; N=6 [9,24]/[9,33]; N≤4 OPTIMAL.
The chain term (n−1)γ^R remains the sole conjectural gap.  This entry: float DK
refuted at k=10,11; rigorous ρ₄..ρ₁₁ certified to 12+ digits; c₁₀ = 1.1322,
c₁₁ = 1.0655 (both corrected down from float artifacts); all roots of R₄..R₁₁
real; R₁₁ singular.  Next: (1) k=12 rigorous (Q₁₂ build running); (2) c_k
growth-law proof (polynomial vs exponential — data now says gentle); (3) Lean
formalization of Legs 1–2; (4) C_k quotient-targeted cumulant argument;
(5) (n−1) constant assembly; (6) B2 rate lower bound (untouched).**

## 2026-12-21 — A2 ladder extended to k=12: ρ₁₂ RIGOROUSLY certified [4.20023262280717e-10, 4.20023262281105e-10], c₁₂ = 1.169745 (new max, refutes fixed c ≤ 1.1 by 6.3%); C_k = ρ_k/λ₂^{k/2} GROWS FAST (1.22→10.94) superseding the float "slow growth" claim; c_k still converges gently (Q1 open, Q2 secure); certification complexity wall at k=12

**Task (review priority 2):** extend the rigorous ladder to k=12 and test the
stated conjecture ρ_k ≤ (c/√s)^k at k=12.  Q₁₂ build completed (2800 s, n=77
shapes): integer fraction-free Faddeev–LeVerrier → χ₁₂ deg 77; universal factors
(x−1)(x+9/490)(x−3/4900) divide χ₁₂ EXACTLY → Q₁₂ deg 74; ladder Q₁₁ | Q₁₂
EXACT (zero remainder, re-verified from the persisted data) → R₁₂ = Q₁₂/Q₁₁
deg 21.  Persisted as `data/ladder_polys_k12.py`; `certify_r_ladder.py` now
auto-discovers every `ladder_polys_*.py`, so extending the ladder is a
data-only change (default `--kmax 11` run still fast; `--kmax 12` adds R₁₂).

**Rigorous certification of R₁₂ (exact rationals only; ~12 min — see cost note):**
rational roots {0} mult 1 (R₁₂ singular like R₁₁; the zero mode is harmless for
TV — it decays instantly); dominant (Rouché) bound ρ < 4.260518e-10; Sturm
**21 real roots of 21** (ALL real, as every R₄..R₁₁); isolation to relative
width 1e-12 gives **ρ₁₂ ∈ [4.20023262280717e-10, 4.20023262281105e-10]**
(width 3.9e-21), **c₁₂ = √50·ρ₁₂^{1/12} = 1.169745** — the new maximum of the
c_k series.  ρ₁₀, ρ₁₁ re-certified identically in the same run.

**Updated c_k series (rigorous, headline 10×50, s = 50):**

| k | ρ_k (certified) | c_k |   k | ρ_k (certified) | c_k |
|---|---|---|---|---|---|
| 4  | 4.10359405178e-4 | 1.006413 | 8  | 3.25233431889e-7 | 1.092721 |
| 5  | 1.84216972271e-5 | 0.799008 | 9  | 2.26648944859e-8 | 1.000184 |
| 6  | 1.07806554401e-5 | 1.050975 | 10 | 1.10739237984e-8 | 1.132179 |
| 7  | 6.16321861155e-7 | 0.916885 | 11 | 9.09618759946e-10 | 1.065524 |
|    |                  |        | 12 | 4.20023262281e-10 | **1.169745** |

Even k: 1.006413 → 1.050975 → 1.092721 → 1.132179 → 1.169745 (increments
+0.0446, +0.0417, +0.0395, +0.0376 — decelerating).  Odd k: 0.799008 →
0.916885 → 1.000184 → 1.065524 (increments +0.118, +0.083, +0.065 —
decelerating).  Fixed c ≤ 1.1 is refuted by 6.3% (c₁₂ = 1.1697; the earlier
c₁₀ refuted it by 2.9%).  Data points to c ≈ 1.2–1.3 for k ≤ 12, but c_k is
still increasing.

**Two-step ratios (rigorous):** ρ₆/ρ₄ = 0.0263, ρ₈/ρ₆ = 0.0302, ρ₁₀/ρ₈ =
0.0341, **ρ₁₂/ρ₁₀ = 0.0379** — an INCREASING sequence.  ρ_k decays more
slowly than the early ratios suggested; the "explosive growth" narrative stays
dead, but the decay is not a single geometric rate either.

**C_k = ρ_k/λ₂^{k/2} (the pair-product constant) GROWS FAST:** C₄ = 1.216,
C₆ = 1.740, C₈ = 2.858, C₁₀ = 5.298, C₁₂ = 10.94 (two-step ratios 1.43, 1.64,
1.85, 2.06 — increasing).  This SUPERSEDES the earlier float-based claim that
"C_k grows SLOWLY (1.22 → 2.86 over k = 4→8)" — that was a k ≤ 8 range
artifact.  BUT the conjecture's quantity is c_k = √s·ρ_k^{1/k} =
√(450/490)·C_k^{1/k} = 0.9583·C_k^{1/k}, and C_k^{1/k} = 1.050 → 1.095 →
1.139 → 1.181 → 1.221 converges GENTLY (decelerating increments).  So c_k
converges gently even though C_k itself grows fast — the pair-product picture
is refined, not refuted.

**Q1 (sharp constant) / Q2 (TV convergence):**
- **Q1 open:** does a fixed c with ρ_k ≤ (c/√s)^k for ALL k exist?  c_k
  increases with gently decelerating increments; convergence to c∞ (rough
  1.2–1.8 if the increments decay geometrically) versus slow unbounded growth
  is UNDETERMINED from k ≤ 12.  k=13,14 would inform it, but the review says
  stop sampling small k — the growth law needs a proof, not more points.
- **Q2 secure (what the certificate needs):** the degree-sum summand for the
  ladder degrees k ≥ 4 is dim(W_k)·ρ_k^{2R} with ρ_k = (c_k/√s)^k ≈ 0.166^k
  at c_k ≈ 1.17, √s ≈ 7.07.  ρ_k^{2R} = 0.166^{8k} (R=4) decays far faster
  than dim(W_k) (partition-number growth) rises — the k ≥ 4 ladder terms are
  controlled by a wide margin for ANY c_k bounded below ~7, and remain
  controlled even if c_k grows gently (log or small power) in the cluster
  regime k ≤ K.  NOT in doubt.  (The degree-2 term is the chain term
  (n−1)γ^R — the conjectural gap (a), separate from Q2.)

**Certification complexity wall (practical constraint):** R₁₂ (deg 21,
coefficients of hundreds of digits) took ~12 min of exact-rational Sturm
isolation versus 38 s for the whole k=4..11 table.  The 1e-12-isolation
certification hits a complexity wall at k=12; k ≥ 13 will be worse.
Consequences: (a) k=12 is certified by the driver (`--kmax 12`) but NOT pinned
in the fast test suite (which stays at k=4..11, 47 s); (b) extending the
rigorous ladder much past k=12 needs a faster certification — targeted
top-interval bisection when all roots are real (≈20× fewer Sturm evaluations
than full isolation), or a Schur/norm bound instead of isolation.  This
reinforces the review's push from "test against data" toward a proof.

**Status: NOT COMPLETE.  Certified intervals UNCHANGED: N=500 [228, 230496] s
(ε=1/1000), [228, 190476] s (ε=1/100); N=99 [33, 482]/[33, 296]; N=52
[15, 269]/[15, 434]; N=100 [—, 305]/[—, 482]; N=6 [9,24]/[9,33]; N≤4 OPTIMAL.**
The chain term (n−1)γ^R remains the sole conjectural gap.  This entry: rigorous
ladder extended to k=12; c₁₂ = 1.1697 (new max, refutes c ≤ 1.1 by 6.3%);
C_k growth supersedes the float "slow growth" claim; Q2 (TV convergence) secure,
Q1 (sharp constant) open.  Next: (1) the cluster-regime ρ_k bound proof
(labeled-sector quotient — the research core); (2) a faster certification for
k ≥ 13 (targeted bisection / Schur bound); (3) Lean formalization of Legs 1–2;
(4) the (n−1) constant assembly; (5) B2 rate lower bound (untouched).**

## 2026-12-22 — Certification complexity wall BROKEN: Sturm-count bisection (`certify_k_fast`) certifies R₁₂ in 38 s vs 590–638 s full isolation (~16×), reproducing EVERY enclosure k=4..12 exactly; labeled brute-force at the headline p=10 found INFEASIBLE (research core must be structural)

**The fast path.** The certificate needs only the ENCLOSURE of the max-modulus
root of R_k, not full isolation of all roots. `certify_r_ladder.certify_k_fast`
(`--fast` flag; default path unchanged) does, when one Sturm count shows ALL d
roots real: top = sup{t : count((t, rb]) ≥ 1} and bottom = min{t : count(−rb, t]
≥ 1} by bisection with Sturm counts on the FIXED chain (~40 counts/side, O(d²)
Horner evals, no taylor_shift, no recursion), then
ρ_k ∈ [max(lo_t, −hi_b), max(hi_t, −lo_b)] — CLOSED and rigorous.

**Validation (the whole ladder, not just k=12).** `--kmax 12 --fast` reproduces
every certified interval and c_k of the 2026-12-21 table EXACTLY:
ρ₄..ρ₁₂ and c₄..c₁₂ = 1.006413 / 0.799008 / 1.050975 / 0.916885 / 1.092721 /
1.000184 / 1.132179 / 1.065524 / **1.169745**. R₁₂: 38 s fast vs 590 s (first
run) / 638 s (repeat) full isolation — **~16×**. Full-isolation timing
re-confirmed twice (independent runs, 590.9 s and 638.0 s).

**Two traps the validation caught (both fixed; recorded so they are not
re-walked).**
1. **Naive sign bisection is INVALID**: a sign change in [mid, hi] does not
   imply a root there when ≥ 2 roots lie in the region (two positive roots
   cancel signs). The first prototype converged to ≈ rb/2 (a false boundary),
   NOT the top root. Sturm COUNTING is the rigorous primitive.
2. **Direction inversion**: count((mid, hi]) ≥ 1 means the top root is ABOVE
   mid (set lo = mid), not below. And **R₉'s max-modulus root is NEGATIVE**
   (−2.2665e-8) while its top positive root is only 4.43e-9 — the enclosure
   must bisect BOTH sides and take max modulus, exactly as certify_k_fast does.

**Test.** `tests/test_shape_chain_int_ladder.py::TestRigorousRoots::test_fast_path_k10_k12`
pins ρ₁₀ and ρ₁₂ via the fast path (37.9 s; suite now ~630 s). The fast path
is the route to k ≥ 13: the Sturm count decides applicability (all-real), and
the fallback to full isolation is automatic.

**Feasibility finding (redirects the research core).** Brute-force labeled
chains at the headline p=10 are COMPUTATIONALLY INFEASIBLE: labeled_k_chain
has p^k states and the char poly is O((p^k)^4) Fraction ops — k=3 (1000
states) is ~10^12 ops, k≥4 astronomically more. Three launched probes were
killed after 20–35 min at 100% CPU with no output. The historical C(k,2)
multiplicity law and χ(shape)|χ(labeled) divisibility were verified at SMALL p
(p=3,4,6; n≤64). CONSEQUENCE: the labeled-sector quotient bound — the object
the certificate needs — must come as a STRUCTURAL theorem (S_p × S_k
isotypic decomposition, orbit/block analysis of the equivariant kernel), not
a headline computation. This sharpens review priority 2: the cluster-regime
ρ_k ≤ (c/√s)^k proof and the labeled-sector bound are ONE structural object.

**Status: NOT COMPLETE. Certified intervals UNCHANGED: N=500 [228, 230496] s
(ε=1/1000), [228, 190476] s (ε=1/100); N=99 [33, 482]/[33, 296]; N=52
[15, 269]/[15, 434]; N=100 [—, 305]/[—, 482]; N=6 [9,24]/[9,33]; N≤4 OPTIMAL.**
Chain term (n−1)γ^R sole conjectural gap. Next: (1) the structural
labeled-sector/cluster-regime theorem (research core, now with the feasibility
boundary mapped); (2) k=13 data build + fast certification (the wall is broken,
the data-only extension path is open); (3) Lean Legs 1–2; (4) (n−1) constant
assembly; (5) B2 rate lower bound (untouched).**

## 2026-12-22 — Fiber mechanism CONSTRUCTED: pair-collision modes are exact λ₂ eigenfunctions in closed form (theorem + 7-instance verification to n=625); λ₂ eigenspace = pair span exactly (dim C(k,2), n≤243); r₃ eigenspace ⊆ collision-indicator flag at (3,6) k=4,5

**The theorem.** Deck split into p uniform piles of s cards (s = pm); M_lab the
labeled k-card membership chain on ordered pile k-tuples (k ≤ s). For each pair
{a,b} ⊆ [k], v_{ab}(τ) = 1[τ_a = τ_b]. Then with λ₂ = −m(p−1)/(s(s−1)),
c = m/s, β = c/(1−λ₂) = m(s−1)/(s(s−1)+m(p−1)):
(1) M_lab v_{ab} = λ₂ v_{ab} + c·1 exactly; (2) f_{ab} = v_{ab} − β·1 is an
exact λ₂ eigenvector; (3) dim ker(M_lab − λ₂ I) = C(k,2), {f_{ab}} a basis.
**Proof of (1), three lines:** τ_a = τ_b → one group of 2 from the source pile,
m cards per destination → P(both→w) = m(m−1)/(s(s−1)), summed over p
destinations: p·m(m−1)/(s(s−1)); τ_a ≠ τ_b → two independent size-1 groups:
p·(m/s)² = m/s. Difference = m(1−p)/(s(s−1)) = λ₂ (pm = s). ∎

**Verification (exact Fractions).** Formula (1)+(2) at SEVEN instances including
headline scale: (3,6) k=3,4,5 (n=27,81,243; λ₂=−2/15, c=1/3, β=5/17); (2,8)
k=4 (n=16; −1/14, 1/2, 7/15); (2,6) k=5 (n=32; −1/10, 1/2, 5/11); (5,10) k=3,4
(n=125,625; −4/45, 1/5, 9/49). λ₂ = −2/15 at (3,6) matches the shape-chain
universal-factor value exactly. Kernel dimension = C(k,2) verified at n = 16,
27, 32, 81, 125, 243 (O(n³) Fraction elimination; n=625 kernel infeasible,
formula exact there).

**Isotypic accounting now CONSTRUCTED, not counted.** Σ_{a<b} f_{ab} =
(#colliding pairs) − C(k,2)β is S_k-invariant → a function of shape only →
the pullback of the shape λ₂ mode; the quotient span{f}/⟨sym⟩ has dimension
C(k,2)−1 = the ledger's fiber multiplicity law. The "candidate mechanism" of
the 2026-12-22 isotypic note is now a theorem.

**r₃ sector (bonus).** At (3,6) k=4,5: dim ker(M_lab − r₃ I) = C(k,3) (4, 10)
and EVERY r₃ eigenvector lies in the span of {w_{abc} = 1[τ_a=τ_b=τ_c], v_{ab},
1} (11 and 21 functions; exact zero projection residuals). Collision indicators
span an M-invariant flag containing the r₃ modes — the general r₃ fiber basis
should follow: w-modes modulo the lower flag.

**What remains (the actual bottleneck).** (a) RATE DOMINANCE: prove no
eigenvalue of M_lab exceeds |λ₂| outside the trivial sector — empirical k≤5
small-p, structural proof open; (b) extras' fiber content (λ₂²/2, 1/25,
−1/225 — no general formula, ledger); (c) general-k r₃ fiber basis. Proof
details + reproduction snippet: docs/planning/proof-strategies/
2026-12-22-labeled-isotypic-decomposition.md (updated this entry).

**Status: NOT COMPLETE. Certified intervals UNCHANGED: N=500 [228, 230496] s
(ε=1/1000), [228, 190476] s (ε=1/100); N=99 [33, 482]/[33, 296]; N=52
[15, 269]/[15, 434]; N=100 [—, 305]/[—, 482]; N=6 [9,24]/[9,33]; N≤4 OPTIMAL.**
Chain term (n−1)γ^R sole conjectural gap. Next: (1) rate-dominance structural
proof (the bottleneck the pair modes feed into); (2) k=13 data build + fast
certification (in flight, background job); (3) Lean Legs 1–2; (4) (n−1)
constant assembly; (5) B2 rate lower bound (untouched).**

## 2026-12-22 (addendum) — The labeled chain is REVERSIBLE: detailed balance holds exactly with stationary distribution π(τ) = Π_v (s)_{n_v(τ)}/(N)_k (uniform-deck pile-assignment law); verified at 5 instances (n = 16..125)

π_i M_ij = π_j M_ji checked in exact Fractions at (3,6) k=3,4; (2,8) k=4;
(2,6) k=5; (5,10) k=3. π identified in closed form as the ordered-placement
distribution (falling factorials), matching the solved stationary vector at
every state. Consequences: (1) the spectrum is REAL — the ledger's complete
rational-split spectra at small p are structural, not curious; (2) M_lab is
self-adjoint on ℓ²(π), so χ²(P^t_x‖π) = Σ μ_i^{2t} c_i(x) with c_i(x) ≥ 0 is
rigorous for every t — the certificate's TV ≤ √χ² step needs no
non-reversible workaround; (3) RATE DOMINANCE acquires a variational form:
λ₂ = max{⟨f,Mf⟩_π : f ⊥_π 1} ⟺ the negative-correlation inequality
E_π[f(τ)f(τ′)] ≤ λ₂E_π[f(τ)²] for all mean-zero f — the pair modes are its
equality cases. This is the precise target of the bottleneck proof.

**Status: NOT COMPLETE. Certified intervals UNCHANGED (see entry above).
Next: (1) the negative-correlation inequality proof (rate dominance, now with
variational form + reversibility); (2) k=13 data build + fast certification
(in flight); (3) Lean Legs 1–2; (4) (n−1) constant assembly; (5) B2 rate lower
bound (untouched).**

## 2026-12-22 (addendum 2) — Projective family THEOREM: the labeled chains intertwine EXACTLY under forgetting a card, M_k∘F* = F*∘M_{k−1} (zero correction at (3,6) k=3,4; (2,8) k=4; (5,10) k=3); F* is an ℓ²(π) isometry; rate dominance reduces to a single new-card-sector statement

**The theorem.** Uniform piles (s = pm); F_k: [p]^k → [p]^{k−1} drops the
k-th card. Then M_k∘F_k* = F_k*∘M_{k−1} EXACTLY (pullback on functions), and
F_k*: ℓ²(π_{k−1}) → ℓ²(π_k) is an isometry (marginal of π_k under F_k is
π_{k−1}). Consequences: (1) im F* is M_k-invariant, spec(M_{k−1}) ⊆ spec(M_k);
(2) ℓ²(π_k) = im F* ⊕ S_k orthogonal, S_k = {f : E_π[f|τ₁..τ_{k−1}] = 0} the
new-card sector (dim p^{k−1}(p−1)), both summands M_k-invariant by
reversibility; (3) **spec(M_k) = spec(M_{k−1}) ⊎ spec(M_k|S_k)** — rate
dominance at k reduces to rate dominance at k−1 (base: degree-2 sector
theorem, hand proof) PLUS a bound on the new-card sector.

**Proof (group consistency).** Within a group of g cards from a source pile
(s cards going m-per-destination by a uniformly random partition), the
destination labels of any g′ < g cards have exactly the uniformly random
g′-subset law — sampling without replacement is consistent under
marginalization (the hypergeometric falling-factorial law is closed under
group-size reduction). Card k joining a group only changes g; the marginal is
g-independent, so the correction vanishes. The critical diagonal case (group
of 3 with m=2 per destination at (3,6)) was verified entry-by-entry:
P(card1→k, card2→l) marginalizes to the g=2 hypergeometric exactly.

**Relation to the removal kernel.** The shape P_k (e987d03) averages over
WHICH card is removed; the labeled chain needs no averaging (labels break the
symmetry) — the labeled intertwining is exact and simpler. S_k is the labeled
counterpart of the shape "new card" sector (Q_k, R_k, ρ_k certified to k=12).

**Where the pieces live.** Pair modes among cards 1..k−1: im F* (old-card,
inductive). Pair modes involving card k, f_{ak} = v_{ak} − β: NOT in im F*
(E[f_{ak}|τ₁..τ_{k−1}] ≠ 0 — group-structure correlation) — they live in S_k,
where the shape quotient is Q_k with rate ρ_k << |λ₂|. Expected picture:
top of spec(M_k|S_k) is |λ₂| (the k modes f_{ak}), everything else Q_k-shaped
and much faster. **The sharpened research-core statement:
spec(M_k|S_k) ⊆ [−|λ₂|, |λ₂|] with equality on the k pair modes f_{ak}.**

**Status: NOT COMPLETE. Certified intervals UNCHANGED (see entries above).
Next: (1) the new-card-sector bound (sharpened bottleneck); (2) k=13 data
build + fast certification (in flight); (3) Lean Legs 1–2; (4) (n−1) constant
assembly; (5) B2 rate lower bound (untouched).**

## 2026-12-22 (addendum 3) — B1 PER-CARD SUPPORT GROWTH: L at N=500 moves 228 s → **330 s** (first L increase since the knapsack bound); N=1000 513 s → **1260 s**. Paper proof + exact arithmetic; Lean formalization is the named follow-up

**The theorem.** In the ideal grammar (stochastic actions = riffle(pile, r),
deterministic = split/stack/move_chunk), the support S_t of one fixed card's
deck-position law after t riffle actions satisfies **S_t ≤ 1 + (cap−1)·t**.
Proof in five steps (full write-up:
[`proof-strategies/2026-12-22-per-card-support-lower-bound.md`](proof-strategies/2026-12-22-per-card-support-lower-bound.md)):
(1) the ordered deck gives initial support 1; (2) TV(deck) ≤ ε forces
TV(card position) ≤ ε by data processing, and TV ≥ 1 − |S|/N gives
|S| ≥ (1−ε)N; (3) deterministic actions permute positions, preserving |S|;
(4) a riffle on pile P occupying contiguous range R (|R| ≤ cap) has a
**full-support** one-pass position kernel
`L[x,y] = C(y,x)/2^(y+1)` (x ≤ y) `+ C(s−1−y, s−1−x)/2^(s−y)` (x ≥ y) —
first term > 0 for x ≤ y, second for x ≥ y (formula = literal GSR kernel
for s=2..8 by test; derivation for all s) — so mass in R spreads over all
of R and mass outside R is untouched: new support (S∖R) ∪ R, growth
≤ cap−1 per action regardless of pass count r;
(5) combine: t ≥ ((1−ε)N − 1)/(cap−1). Every card needs ≥ r_min
participations, each action supplies ≤ cap, so riffles ≥ N·r_min/cap and
time ≥ 3·riffles at the reference price.

**Headline numbers (exact arithmetic, verified by runnable snippet in the
doc).** N=500, cap=50: (1−ε)N = 499.5 / 495 → **r_min ≥ 11 at both ε**,
riffles ≥ 110, **L ≥ 330 s** (was 228 s — the deck-level support knapsack,
76 riffles × 3 s; U/L tightens to ~698x / ~577x). N=1000: r_min ≥ 21,
riffles ≥ 420, **L ≥ 1260 s both ε** (was 513 s). N=100: per-card gives
12 s / 18 s — **subsumed** by the existing knapsack L = 33 s (matrix.json
records "support knapsack (ideal model)" for both ε since 2026-12-15; the
headline table's "—" was an omission, corrected 2026-12-22). N=52, N=99,
N=6: bound weaker than the existing L (no change). N=503 cap=47: r_min ≥ 11 and ≥ 118 riffle
actions **combinatorially**, but the certified rows use the size_dependent
profile (L = 921/2 s), so the time bound needs that profile's per-size
pricing — wiring into `bounds.py` is the follow-up; the reference-price
figure (354 s) is NOT comparable to that row.

**Why additive beats multiplicative here.** The knapsack bound grows deck
support multiplicatively (×(2^50 − 50) per riffle) against the astronomically
large target (1−ε)·500! ≈ 2^3767 → 76 riffles. The per-card bound grows one
card's support additively (≤ 49 positions) against the tiny target of 500
positions → 110 riffles. Crossover with cap: at cap=100 the knapsack wins
(114 s vs 90 s); certified L = **max of the two bounds**, and at cap=50 that
is 330 s. The 110 riffles automatically satisfy the deck-support constraint
((2^50)^110 = 2^5500 ≫ 2^3767), so the knapsack is subsumed at the headline.
This satisfies the campaign's B1 move criterion (`r_min ≥ 8` ⟹ 10·r_min·3 s
> 228 s) with r_min ≥ 11.

**Evidence status.** Paper proof + exact-arithmetic verification (kernel
full support and all bound arithmetic reproducible from the doc's snippet).
Same certification level as the knapsack bound it improves: Lean
formalization of the additive bound is the next formalization step (ingredients
exist: `SingleRiffleMarginal.lean`, `PositionKernel.lean`,
`ProjectionTVExclusion.lean`).

**Status: NOT COMPLETE.** Certified intervals (reference profile, ideal
model): N=500 ε=1/1000 **[330, 230496] s, U/L ≈ 698**; ε=1/100 **[330,
190476] s, ≈ 577**; N=1000 ε=1/1000 **[1260, 1705276] s, ≈ 1353**; ε=1/100
**[1260, 1417156] s, ≈ 1125**; N=99 [33, 482] / [33, 296]; N=52 [15, 269] /
[15, 434]; N=100 [33, 305] / [33, 482]; N=6 [9, 24] / [9, 33]; N≤4 OPTIMAL.
Next: (1) Lean formalization of the additive bound (B1); (2) wire per-profile
pricing into `bounds.py` (decides N=503); (3) exact r_min achievability
(∈ [11, ~17]); (4) Q₁₃ ladder + (2,8) k=6 spectrum (in flight, background);
(5) A2 new-card-sector bound; (6) forced-cut-time additive combination;
(7) B2 rate lower bound (untouched).

## 2026-12-22 (addendum 4) — Refined participation pricing: N=503 cap=47 L moves 921/2 s → **6713/10 s = 671.3 s** (both ε) under the size_dependent profile

**The refinement.** For a profile that prices riffles by pile size
(`size_dependent_example`: `riffle = 1 + s/10` per pass, cap = 47), charge
each riffle action a ≥ 1 + s_a/10 (r_a ≥ 1 passes) and let P = Σ_a s_a be the
total participation count. The addendum-3 theorem forces P ≥ N·r_min (each
card participates in ≥ r_min actions), each action supplies ≤ cap
participations, so A ≥ ⌈P/cap⌉ and

```
time ≥ A + P/10 ≥ ⌈P/cap⌉ + P/10,
```

nondecreasing in P, minimized at P = N·r_min. At N=503, cap=47: r_min ≥ 11 at
both ε (support ≥ 503 / 498), P ≥ 5533, A ≥ 118, **L ≥ 118 + 5533/10 =
6713/10 s** — improving the certified deck-knapsack bound 921/2 = 460.5 s at
both thresholds (U/L ≈ 634x / 766x). Tightness: P ≥ 5547 forces A ≥ 119 and
≥ 673.6 s, so 671.3 s is the exact minimum over P ≥ 5533. Certified L = max
of the two bounds; a joint (deck-support × participation) DP is the tighter
follow-up. The reference profile is unaffected (constant price: time ≥
3·⌈P/cap⌉ = the addendum-3 counts). No other matrix row improves: N=100
(knapsack 33 s > per-card 18/12 s), N=200 (75 > 60), N=52 (15 > 9),
N=99 (33 > 12), N=6 (9 > 3), N=50 (15 > 3), slow_riffles N=52 (40 > 24),
slow_handling (10 > 6).

**Evidence.** Exact arithmetic verified (runnable snippet in
[`proof-strategies/2026-12-22-per-card-support-lower-bound.md`](proof-strategies/2026-12-22-per-card-support-lower-bound.md),
"Refined pricing" section; asserts 6713/10 > 921/2). Same certification level
as addendum 3: paper proof + exact arithmetic, Lean pending.

**Status: NOT COMPLETE.** Certified intervals now: N=500 ε=1/1000
[330, 230496] s ≈ 698x; ε=1/100 [330, 190476] s ≈ 577x; N=1000 [1260,
1705276] s ≈ 1353x / [1260, 1417156] s ≈ 1125x; N=503 cap=47
(size_dependent) [6713/10, 425616.48] s ≈ 634x / [6713/10, 514248.813] s ≈
766x; N=99 [33, 482] / [33, 296]; N=52 [15, 269] / [15, 434]; N=100 [33,
305] / [33, 482]; N=6 [9, 24] / [9, 33]; N≤4 OPTIMAL. Next: (1) Lean
formalization of the additive bound + participation pricing (B1); (2) joint
knapsack × participation DP; (3) exact r_min achievability; (4) Q₁₃ ladder +
(2,8) k=6 spectrum (in flight); (5) A2 new-card-sector bound; (6)
forced-cut-time additive combination; (7) B2 rate lower bound.

## 2026-12-22 (addendum 5) — Q₁₃ ladder CERTIFIED: ρ₁₃ = 3.963897343e-11, c₁₃ = 1.120316. Q1 RESOLVED: c_k does NOT keep rising monotonically — parity oscillation, both subsequences rising, even−odd gap shrinking (0.207 → 0.049); certified sup remains c₁₂ = 1.169745. New phenomenon: R₁₃ has a double root at 0; certify fast path made multiplicity-aware

**Task:** addendum 4 next step (4) — the Q₁₃ ladder certification (review
priority 2 data: does c_k keep rising past c₁₂ = 1.169745, refuting any fixed
c ≤ 1.1?).

**(1) Build + ladder.** Q₁₃ = χ₁₃/((x−1)(x−λ₂)(x−r₃)), deg χ₁₃ = 101 (n = 101
labeled states), deg Q₁₃ = 98, universal factors EXACT (2-hour background
build: char-poly 7238 s, integer FL 137 s). Ladder **Q₁₂ | Q₁₃ EXACT** —
independently re-verified from the persisted data by the certify driver's own
ladder check ("ladder check: Q_12 | Q_13: EXACT"); the build log's "Q_12 |
Q_12" label was a print bug in the one-off save script (the assertion at
save_q13.py:96–98 divides Q₁₃ by the repo's persisted Q₁₂ and fails the build
otherwise). Data committed: `dev/human_shuffle_planner/data/ladder_polys_k13.py`
(Q₁₃, R₁₃ = Q₁₃/Q₁₂, deg 24, ascending (num, den) pairs).

**(2) New phenomenon — first R_k with a rational root.** R₁₃ has a **double
root at 0** (rational-root test: (0, multiplicity 2)); Sturm counts 23
DISTINCT real roots in [−r_hi, r_hi]. The fast path's strict all-real check
(`n_real != d`) misread this as a complex root and fell into full Sturm
isolation (runaway: >13 min at deg 24 with ~1000-digit coefficients, killed).
Parity settles it: non-real roots come in conjugate pairs, so 24 − 23 = 1
(odd) cannot be a complex pair — the "missing" root is exactly the double
root at 0, and **all 24 roots are real**. Fix committed in
`certify_r_ladder.py`: the all-real check is now multiplicity-aware
(`n_real == d − excess`, excess = Σ rational multiplicities − 1) in both
`certify_k_fast` and `certify_k`, and rational roots enter as exact ρ
lower-bound candidates.

**(3) Certified (fast Sturm-count bisection, exit 0).**

    rho_13 in [3.96389734305715e-11, 3.96389734306083e-11]
    c_13   = sqrt(50) rho_13^(1/13) = 1.120316

The dominant-modulus root is the NEGATIVE bottom root (−3.9639e-11); the top
positive root is +1.24525936874e-11. Full certified ladder table (s = 50,
`certify_r_ladder.py --kmax 13 --fast`, all intervals rigorous):

| k | deg R_k | ρ_k certified            | c_k = √s·ρ_k^{1/k} |
|---|---------|--------------------------|--------------------|
| 4 | 2       | 4.1035940518e-4          | 1.006413           |
| 5 | 2       | 1.8421697227e-5          | 0.799008           |
| 6 | 4       | 1.0780655440e-5          | 1.050975           |
| 7 | 4       | 6.1632186115e-7          | 0.916885           |
| 8 | 7       | 3.2523343189e-7          | 1.092721           |
| 9 | 8       | 2.2664894486e-8          | 1.000184           |
| 10| 12      | 1.1073923798e-8          | 1.132179           |
| 11| 14      | 9.0961875995e-10         | 1.065524           |
| 12| 21      | 4.2002326228e-10         | 1.169745           |
| 13| 24      | 3.9638973431e-11         | 1.120316           |

**(4) Q1 RESOLVED — c_k is not monotone; parity oscillation.** c₁₃ =
1.120316 < c₁₂ = 1.169745: the literal question "does c_k keep rising?" is
answered NO. The structure is a two-parity oscillation: even subsequence
1.006413, 1.050975, 1.092721, 1.132179, 1.169745 (increments +0.0446,
+0.0417, +0.0395, +0.0376 — slowly decaying); odd subsequence 0.799008,
0.916885, 1.000184, 1.065524, 1.120316 (increments +0.1179, +0.0833,
+0.0653, +0.0548 — decaying). The even−odd gap c_{2m} − c_{2m+1} shrinks
monotonically: 0.2074, 0.1341, 0.0925, 0.0667, 0.0494. Finding 4b's blow-up
worry is NOT confirmed: the shrinking gap and decaying increments are
consistent with convergence to a finite c_∞, but five points per parity do
not distinguish convergence from slow creep. The certified sup over k = 4..13
remains **c₁₂ = 1.169745** (refutes any fixed c ≤ 1.1 by 6.3%); the general
theorem ρ_k ≤ (c/√s)^k needs c ≥ 1.169745 or a k-dependent constant. The
discriminating data is c₁₄ (does the even trend continue?) and c₁₅.

**(5) ρ parity structure.** ρ_{2m}/ρ_{2m−1} ≈ 0.46–0.49 while
ρ_{2m+1}/ρ_{2m} ≈ 0.07–0.09 (e.g. ρ₁₂/ρ₁₁ = 0.462, ρ₁₃/ρ₁₂ = 0.094) — a
two-scale alternation consistent with the macro = two-round architecture
(the R-even assembly). The sign structure also alternates: ρ₁₃'s dominant
root is negative while its top positive root is 3.2× smaller.

**Impact on the U route.** No certified interval moves — this is A2 ladder
data feeding the chain term (n−1)γ^R of the conjectural N=500 U route
(4156–4396 s). The residual leg of that route is already provable
(2026-12-21 lever-1 entry); the chain leg needs the general-k dominance
theorem, whose constant question is now sharper: c ≥ 1.169745 certified,
convergence plausible, k=14/15 builds the next data.

**Status: NOT COMPLETE.** Certified intervals unchanged: N=500 ε=1/1000
[330, 230496] s ≈ 698x; ε=1/100 [330, 190476] s ≈ 577x; N=1000 [1260,
1705276] s / [1260, 1417156] s; N=503 cap=47 (size_dependent) [6713/10,
425616.48] s / [6713/10, 514248.813] s; N=99 [33, 482] / [33, 296]; N=52
[15, 269] / [15, 434]; N=100 [33, 305] / [33, 482]; N=6 [9, 24] / [9, 33];
N≤4 OPTIMAL. Next: (1) Q₁₄/Q₁₅ builds to discriminate c_k convergence (even
subsequence trend); (2) (2,8) k=6 spectrum (in flight, background); (3) A2
cluster-regime structural proof of ρ_k ≤ (c/√s)^k with the certified constant
floor; (4) B1 Lean formalization (additive bound + participation pricing);
(5) single-injection telescope Lean formalization (residual leg); (6) B2 rate
lower bound.

## 2026-12-22 (addendum 6) — Single-injection telescope MACHINE-CHECKED in Lean: persistence + list + protocol forms in PileTelescope.lean; the ~rounds× slack of the summed telescope is now a proved theorem (conditional on per-pile fixity `I·K_i = I`, the pile-level GSR-stationarity discharge is the named follow-up)

> **WITHDRAWN IN PART 2026-12-22 (review §2, addendum 16).** The Lean
> theorems 1–5 above are true as stated, but the *interpretation* that they
> remove the residual slack is false: theorem 5's `hfix` (per-pile fixity of
> the ideal one-round state) **cannot be discharged across a route** — a routed
> pile is a stack of slices from different source piles carrying source
> information, so the ideal state is not uniform-within-piles after routing
> (exact N=4 counterexample in the 2026-12-21 lever-1 entry's withdrawal
> note). The review's stop list cancels the `hfix` follow-up and items (5)
> below. The "~4× loose, sharp `q3 + 1·bound`" remark (theorem 5 and the
> lever-1 entry) is unsupported — withdrawn. The conjectural U = 4156–4396 s
> figures are dropped (4156 used the false smaller residual; 4396's plan has
> only 3 mixing routes). The **flat** residual `(R+1)·Σ_i d_{n_i}(r)` is valid
> and is what the Plancherel trace-certificate planner family (addendum 16)
> uses. The intervals in the status line below are superseded by addendum 16.

**What landed.** Five theorems appended to `Shufflemath/FiniteDeck/PileTelescope.lean`
(gate: `lake build Shufflemath` + `./dev/verify_next_phase.sh`, all green):

1. `tv_apply_kernel_le_of_kernel_fixes` — **persistence**: `I·K = I` ⟹
   `TV(A·K, I) ≤ TV(A, I)` (Dobrushin contraction + fixity rewrite). The
   single-kernel step of the lever-1 proof.
2. `tv_comp_le_of_both_fix` — the ledger's **key inequality** in its literal
   2026-12-21 form: `K`, `J` both fix `I` ⟹ `TV(A·K, I·J) ≤ TV(A, I)`. The
   phase-`j` triangle split: first term contracts, second vanishes since
   `I·K = I·J`.
3. `pileCompKernels_fixes` — composition fixity: pointwise fixity ⟹ fixity of
   any `pileCompKernels` composition.
4. `tv_apply_pileCompKernels_le_of_each_fixes` — **list form**: every kernel in
   a chain fixes `I` ⟹ `TV(μ·chain, I) ≤ TV(μ, I)` (induction; the deviation is
   injected once at the start and never accumulates). Contrast
   `pileTelescope_list`, which charges `∑ phases bound_i`.
5. `pileProtocol_tv_le_single_injection` — **protocol form (slack removal)**:
   with `I = μ·Jround` the ideal one-round state and every per-pile ACTUAL
   kernel fixing `I`, then for ANY continuation `tail` of per-pile kernels,
   `TV(μ·(actual round · tail), I) ≤ pileTelescopeBound p n a` — the ONE-round
   row-bound sum. The iterated summed telescope would charge
   `rounds × pileTelescopeBound`; this is the machine-checked form of the
   2026-12-21 lever-1 finding that the 99 family's `4·pileTelescopeBoundExact`
   is ~4× loose (sharp: `1·`).

**Honest hypothesis status.** Theorem 5's `hfix` (per-pile fixity of the ideal
one-round state) is exactly the mathematically verified step "riffle of
uniform-within-pile is uniform" (GSR stationarity at the pile level, through
`embedOneDeck`), verified informally in the 2026-12-21 lever-1 entry but NOT
yet machine-checked — discharging it needs the pile-level product structure
(local embed machinery) and is the named follow-up. The remaining Lean work for
the full residual leg is therefore: (a) discharge `hfix` for the concrete
riffle-only chain, (b) the cut/slice-uniformity step for multi-round protocols
(slices of independently-uniform-within-piles states are uniform — needs the
precise "uniform within piles" state definition), (c) assembly into the
N=500 U-route residual term `p·d_s(r)` with `r ≥ 19`.

**Impact on the U route.** No certified interval moves — this is machinery for
the conjectural U = 4156–4396 s at N=500 (residual leg), removing the
~rounds× slack that currently forces the conservative `4·`-style assemblies.
The chain leg `(n−1)γ^R` remains conjectural pending the general-k dominance
theorem (constant floor c ≥ 1.169745 certified; Q₁₄ build in flight).

**Status: NOT COMPLETE.** Certified intervals unchanged: N=500 ε=1/1000
[330, 230496] s ≈ 698x; ε=1/100 [330, 190476] s ≈ 577x; N=1000 [1260,
1705276] s / [1260, 1417156] s; N=503 cap=47 (size_dependent) [6713/10,
425616.48] s / [6713/10, 514248.813] s; N=99 [33, 482] / [33, 296]; N=52
[15, 269] / [15, 434]; N=100 [33, 305] / [33, 482]; N=6 [9, 24] / [9, 33];
N≤4 OPTIMAL. Next: (1) Q₁₄/Q₁₅ builds to discriminate c_k convergence (in
flight); (2) (2,8) k=6 spectrum (in flight); (3) A2 cluster-regime structural
proof of ρ_k ≤ (c/√s)^k; (4) B1 Lean formalization; (5) discharge `hfix`
(pile-level GSR stationarity) + cut/slice-uniformity for the full residual leg;
(6) B2 rate lower bound.

## 2026-12-22 (addendum 7) — Ladder mechanism leg 2 CLOSED: rank P_k = p(k−1) PROVED for all k (dominance lemma + maximality argument). Pure table-independent rank pinned k=2..13; dominance lemma pinned to n=14 (2040 pairs). The ladder theorem's injectivity leg is now a theorem — only the intertwining formalization (Lean, open item 2) remains; the growth-law quotient (open item 3) is now known to have dimension exactly p(k)−p(k−1) at every level

**What landed.** Complete proof in
`docs/planning/proof-strategies/2026-12-22-removal-kernel-full-rank.md`,
closing open item (1) of the ladder mechanism
(`dev/human_shuffle_planner/shape_chain_int_ladder.py`):

- **Dominance lemma.** For any partition μ and λ = μ + e₁ (a box added to row
  1), every one-box removal μ′ = sort(λ − e_a), a ≥ 2, satisfies
  S₁(μ′) = S₁(μ) + 1 and S_j(μ′) ≥ S_j(μ) for all j: the row-1 surplus offsets
  the −1 from row a in every partial sum (case split: entry reduced-and-kept
  vs entry-dropped-when-1; the dropped-1 case loses at most 1, compensated by
  the next entry ≥ 1 or absorbed in the total). Hence μ′ strictly dominates μ.
- **Maximality argument.** A hypothetical nonzero kernel vector x of P_k has a
  dominance-maximal support shape μ*; the row λ* = μ* + e₁ has μ* in its
  support (removing the row-1 box, coefficient ≥ (μ*₁+1)/k > 0) and every
  other support shape strictly dominates μ*, hence carries x = 0; the single
  surviving term forces x_{μ*} = 0, a contradiction. So rank P_k = p(k−1) for
  ALL k — table-independent, no computation in the proof itself.

**Verification extended to match** (`tests/test_shape_chain_int_ladder.py`):
new `TestPureRankAllPartitions` pins the pure-combinatorial rank over ALL
partitions for k=2..13 using the production `removal_kernel` (previous pin:
k=4..7 through the table-dependent kernel), plus the row-support maximality
ingredient per (k, μ) for k=2..10; `TestDominanceClaim` gains
`test_dominance_holds_all_partitions_upto_14` pinning 2040 (μ*, a) pairs with
the strengthened partial-sum statements (previous pin: 399 pairs to n=10).
The mechanism docstring's OPEN list is replaced by the STATUS block.

**Why it matters.** The ladder theorem (χ_{k−1} | χ_k over ℚ,
spec(M_k) = spec(M_{k−1}) ⊎ roots(R_k), ρ_k = top-modulus root of R_k) was
conditional on the numerically verified rank at k=4..7. Its injectivity leg is
now a theorem for all k; the only remaining gap is the formal proof of the
intertwining `M_k P_k = P_k M_{k−1}` itself (open item 2, Lean target — the
hypergeometric exchangeability marginal property). Consequences now exact at
every level: `im P_k` has dimension exactly p(k−1); the genuinely-new factor
R_k has degree exactly p(k) − p(k−1) (2, 2, 4, 4, 7, 8, 12, 14, … for
k = 4, 5, …, 11); and the "new card" quotient ℚ^{p(k)}/im P_k on which the
growth-law argument (open item 3) must operate has dimension exactly
p(k) − p(k−1) — nondegenerate at every level.

**Impact on the U route.** No certified interval moves — structural A2 work.
It strengthens the chain leg `(n−1)γ^R` machinery by removing the rank
conditionality and fixing the quotient degrees the c_k/ρ_k growth law must
explain (the ledger's standing instruction: "the growth law needs a proof, not
more points"). The Q₁₄ build (in flight) and the (2,8) k=6 spectrum (in
flight) remain the pending data points.

**Status: NOT COMPLETE.** Certified intervals unchanged: N=500 ε=1/1000
[330, 230496] s ≈ 698x; ε=1/100 [330, 190476] s ≈ 577x; N=1000 [1260,
1705276] s / [1260, 1417156] s; N=503 cap=47 (size_dependent) [6713/10,
425616.48] s / [6713/10, 514248.813] s; N=99 [33, 482] / [33, 296]; N=52
[15, 269] / [15, 434]; N=100 [33, 305] / [33, 482]; N=6 [9, 24] / [9, 33];
N≤4 OPTIMAL. Next: (1) Q₁₄/Q₁₅ builds to discriminate c_k convergence (in
flight); (2) (2,8) k=6 spectrum (in flight); (3) A2 growth law on the now
well-defined new-card quotient (cumulant/Schur argument); (4) Lean
formalization of the intertwining (open item 2); (5) B1 Lean formalization;
(6) discharge `hfix` (pile-level GSR stationarity) + cut/slice-uniformity for
the full residual leg; (7) B2 rate lower bound.

## 2026-12-22 (addendum 8) — Ladder mechanism leg 3 CLOSED informally: intertwining M_k P_k = P_k M_{k−1} PROVED (exchangeability coupling + hypergeometric leave-one-out lemma). The ladder theorem now stands on BOTH legs informally; the remaining work is the Lean formalization (open item 2′) and the growth law (open item 3)

**What landed.** A complete informal proof of the shape-chain intertwining
`M_k P_k = P_k M_{k−1}` in
`docs/planning/proof-strategies/2026-12-22-shape-chain-intertwining-exchangeability.md`:

- **Leave-one-out lemma (the exchangeability core).** If `c ~ MH(s; cnts; g)`
  is the destination count vector of a uniform g-subset S of the s source
  cards, and J is the destination of a uniformly-chosen card X of S, then
  `c − e_J ~ MH(s; cnts; g−1)`. Proof: S∖{X} is a uniform (g−1)-subset
  (P(S∖{X}=T) = (s−g+1)·(1/C(s,g))·(1/g) = 1/C(s,g−1), using
  C(s,g−1) = C(s,g)·g/(s−g+1)), and the destination counts of a uniform
  (g−1)-subset are exactly MH(s; cnts; g−1).
- **Coupling.** Experiment A (route k groups by multivariate-hypergeometric,
  then remove one uniform card) and Experiment B (remove one uniform card,
  then route the remaining k−1) agree in law on final shape: conditional on
  the losing source group i (weights g_i/k in both experiments), A's final
  occupancy is (c_i − e_{J_i}) + Σ_{l≠i} c_l with c_i − e_{J_i} ~
  MH(s;cnts;g_i−1) by the lemma and independent of the other groups, which
  is exactly B's c_i′ + Σ_{l≠i} c_l. Mixing over i gives the identity.
- **Scope.** Uniform component of the chain only (residual mass 1−α is the
  separate telescope term); balanced identical-row tables; k ≥ 2. Numerically
  exact over ℚ at k = 4..7 through the production kernels (unchanged pins).

**Why it matters.** With addendum 7's rank theorem, the full ladder mechanism
is now proved informally: χ_{k−1} | χ_k over ℚ, spec(M_k) = spec(M_{k−1}) ⊎
roots(R_k), R_k = Q_k/Q_{k−1} genuinely new of degree exactly p(k) − p(k−1),
and ρ_k (the W_k-quotient rate the residual leg must bound) is the
top-modulus root of R_k. This is the machinery for the A2 chain leg and the
growth-law question: ρ_k lives in the new-card quotient ℚ^{p(k)}/im P_k, now
known to be nondegenerate (dimension p(k) − p(k−1)) at every level.

**Impact on the U route.** No certified interval moves — structural A2 work.
It closes open item (2) at the informal level; the standing instruction that
"the growth law needs a proof, not more points" now has both mechanism legs
available for the quotient-targeted cumulant/Schur argument (open item 3).

**Status: NOT COMPLETE.** Certified intervals unchanged: N=500 ε=1/1000
[330, 230496] s ≈ 698x; ε=1/100 [330, 190476] s ≈ 577x; N=1000 [1260,
1705276] s / [1260, 1417156] s; N=503 cap=47 (size_dependent) [6713/10,
425616.48] s / [6713/10, 514248.813] s; N=99 [33, 482] / [33, 296]; N=52
[15, 269] / [15, 434]; N=100 [33, 305] / [33, 482]; N=6 [9, 24] / [9, 33];
N≤4 OPTIMAL. Next: (1) Q₁₄ build in flight — record c₁₄ (discriminator: does
the even subsequence creep toward c_inf or reverse; fixed-c refuted needs c
≥ 1.169745); (2) (2,8) k=6 spectrum in flight — check S_6 dim = 32 and the
C(k,4) tetrahedral law; (3) Lean formalization of the intertwining (open
item 2′); (4) A2 growth law on the new-card quotient (cumulant/Schur, open
item 3); (5) A2 residual telescope structural proof + N=500 projection-charge
bound (review priority 3 — the N=500 U-route); (6) B1 per-card support bound
Lean formalization; (7) B2 rate lower bound.

## 2026-12-22 (addendum 9) — New-card-sector DECOMPOSITION pinned as a test: projective family χ(M_{k−1}) | χ(M_k) + sector λ₂ multiplicity EXACTLY k−1, verified at (2,8) k=4, (3,6) k=3, (2,6) k=5 (new), (2,8) k=5. The research core's Route-B inductive skeleton now has test coverage

**What landed.** `tests/test_labeled_spectrum.py::TestNewCardSectorDecomposition` pins the Route-B inductive skeleton exactly (via the `nz_poly` rank-trick char poly, exact rational division, no float):

- **Projective-family divisibility:** the (k−1)-chain nonzero char poly divides the k-chain's — spec(M_{k−1}) embeds in spec(M_k) through the forgetful-map isometry (M_k F_k* = F_k* M_{k−1}).
- **Sector dimension = rank gap** (deg Q_S = rank_k − rank_{k−1}).
- **The new-card sector Q_S = χ_k/χ_{k−1} carries λ₂ = −(s−m)/(s(s−1)) with multiplicity EXACTLY k−1** — the pair modes f_{ak} = v_{ak} − β involving card k (C(k,2) − C(k−1,2) = k−1) — and not k.

Instances: (2,8) k=4, (3,6) k=3, (2,6) k=5, (2,8) k=5. An independent exact probe (`labeled_k_chain` + full Fraction char poly) confirmed the same bound spec(M_k|S_k) ⊆ [−|λ₂|,|λ₂|] at all three probed instances with the extras' max modulus strictly below |λ₂| (at (3,6) k=3 the extras max is exactly r₃ = 1/45, the triple mode). Full suite: 14 tests OK (118 s).

**Why it matters.** The research core (review priority 2) is rate dominance: every non-trivial eigenvalue of M_lab satisfies |μ| ≤ |λ₂|. Route B reduces it inductively to the new-card-sector bound spec(M_k|S_k) ⊆ [−|λ₂|,|λ₂|]. The sector λ₂-multiplicity-k−1 law is the backbone of that induction — the "top of S_k is the k pair modes, everything else faster" claim. It was previously only discussed in the isotypic-decomposition note ((3,6) k=4,5); it is now pinned across four instances including a fresh one. The full spectra, C(k,2) multiplicity law and rate dominance were already pinned (TestK2..K6, TestStructuralLaws); this adds the sector refinement the induction actually consumes.

**Impact on the U route.** No certified interval moves — structural A2 work. It strengthens the evidence base for the rate-dominance proof. The remaining open structural content is that the sector's EXTRAS are rate-dominated in general (the variational / negative-correlation inequality, Route A) — not the λ₂ top, which is now constructed and pinned.

**Status: NOT COMPLETE.** Certified intervals unchanged: N=500 ε=1/1000
[330, 230496] s ≈ 698x; ε=1/100 [330, 190476] s ≈ 577x; N=1000 [1260,
1705276] s / [1260, 1417156] s; N=503 cap=47 (size_dependent) [6713/10,
425616.48] s / [6713/10, 514248.813] s; N=99 [33, 482] / [33, 296]; N=52
[15, 269] / [15, 434]; N=100 [33, 305] / [33, 482]; N=6 [9, 24] / [9, 33];
N≤4 OPTIMAL. Next: (1) Q₁₄ build in flight — record c₁₄ (even-subsequence
discriminator); (2) (2,8) k=6 S_6 sector job in flight (full spectrum already
pinned: rank 32, {λ₂¹⁵, (9/490)¹⁵, (−1/98)¹}; sector λ₂ mult 5 = k−1
derivable); (3) structural rate-dominance proof (sector-extras
negative-correlation inequality, Route A) — the genuine bottleneck; (4) Lean
formalization of the intertwining + projective family; (5) A2 growth law on
the new-card quotient (cumulant/Schur); (6) A2 residual telescope + N=500
projection-charge bound (review priority 3 — the N=500 U-route); (7) B1
per-card support bound Lean formalization; (8) B2 rate lower bound.

## 2026-12-22 (addendum 10) — RATE DOMINANCE CERTIFIED AT k=6: exact Sturm bounds (no root enumeration) prove the degree-32 leftover lies inside [−|λ₂|,|λ₂|] at BOTH (3,6) and (3,12). Closes increment-4 open item (e) "rigorous eigenvalue BOUNDS" at k=6; first enumeration-free certificate beyond degree 5

The recorded gap: after stripping the law factors {λ₂^C(k,2), r₃^C(k,3),
(λ₂²/2)³⁰, (−λ₂²/(s−2))²⁴} from χ(M₆)\{0}, the deg-32 leftover defeated
rational-root enumeration (2.3M-candidate set), so rate dominance was
"NOT confirmed for the leftover" at k=6. Sturm's theorem counts DISTINCT
REAL ROOTS in any interval exactly, with no enumeration.

**Result (2026-12-22, `/tmp/sturm_p3s{6,12}_log.txt`):
RATE_DOMINANCE_CERTIFIED(p3s6) = True, RATE_DOMINANCE_CERTIFIED(p3s12) =
True.** Pipeline per instance (dev/human_shuffle_planner/sturm_rate_dom.py):
(1) χ_nz via the rank trick — rank 122 at BOTH instances (1912 s / 2979 s);
(2) q = χ/(x−1), deg 121; (3) strip law factors to maximal multiplicity —
identical structure at both: {λ₂:15, r₃:20, λ₂²/2:30, −λ₂²/(s−2):24},
leftover deg 32; (4) squarefree part sf = q/gcd(q,q'), deg 9 (gcd deg 112);
(5) exact entrywise detailed balance πᵢMᵢⱼ = πⱼMⱼᵢ (430,920 nonzero pairs
at (3,6), 531,000 at (3,12)) — reversibility ⇒ M self-adjoint on ℓ²(π) ⇒
ALL eigenvalues real; (6) Sturm on sf with the boundary root −c (= λ₂
itself; +c is NOT a root) factored out: distinct real roots total 8, inside
(−c,c) 8, **OUTSIDE = 0** ⇒ every leftover root obeys |μ| ≤ |λ₂|; (7)
cross-check: sf splits over ℝ (9 distinct real vs deg 9), establishing
realness independently of detailed balance. Certified = (6) ∧ ((5) ∨ (7)).

**Why it matters:** rate dominance is now a proved fact at k=6 for both p=3
instances, leftover included — not just the ≤ k=5 fully-enumerated cases.
This is the first attack on A2 increment-4 open item (e) (rigorous
root isolation / eigenvalue BOUNDS) that does not enumerate roots, and the
method scales: the char polys are saved, the verification is exact rational
arithmetic. The structural RD statement (Route A/C of the general rate
theorem, docs/planning/proof-strategies/2026-12-22-a2-general-rate-theorem.md)
still needs a k-uniform proof; this certifies instances, and the Sturm
pipeline is the template for extending it to larger k.

**Pinned artifacts:** dev/human_shuffle_planner/sturm_rate_dom.py
(certification module); dev/human_shuffle_planner/data/labeled_chi_k6_p3s6.py
and ..._p3s12.py (saved monic deg-122 nonzero char polys, rank 122, exact
Fractions); tests/test_labeled_spectrum.py::TestSturmRateDominance
(re-runs the polynomial pipeline from the saved coefficients in seconds +
re-verifies detailed balance from the chain — new k=6 pins; suite 16 tests
OK, 145 s). The 1912 s / 2979 s char-poly computations are not redone by
the tests.

**Certified state: UNCHANGED** (structural evidence for the RD leg of A2,
not a U improvement): N=500 [330, 230496] s / [330, 190476] s; N=1000
[1260, 1705276] / [1260, 1417156]; N=503 cap=47 [6713/10, 425616.48] /
[6713/10, 514248.813]; N=99 [33, 482] / [33, 296]; N=52 [15, 269] /
[15, 434]; N=100 [33, 305] / [33, 482]; N=6 [9, 24] / [9, 33]; N≤4
OPTIMAL.

Next: (1) Q₁₄ ladder build in flight — record c₁₄; (2) (2,8) k=6 S₆ sector
job in flight (full spectrum pinned; sector λ₂ mult 5 = k−1 derivable);
(3) extend the Sturm certification to the k=7 instances / headline-10×50
shape matrices (item (e) at scale); (4) structural rate-dominance proof
(Route A deficit bound, Route B sector bound) — the genuine bottleneck;
(5) Lean formalization of the intertwining + projective family; (6) A2
residual telescope + N=500 projection-charge bound; (7) B1 per-card
support bound Lean formalization; (8) B2 rate lower bound.

## 2026-12-22 (addendum 11) — B1 PER-CARD SUPPORT BOUND: Lean core FORMALIZED (`PerCardSupportBound.lean`, aggregator-green, gate-verified). TV support exclusion, support-track growth `1 + (cap−1)·t`, `rMin` ceiling spec, all headline scalars, and the participation double-counting lemma are now machine-checked theorems. Deck-grammar bridge is the named next increment

**What is now proved in Lean** (new module `Shufflemath/FiniteDeck/PerCardSupportBound.lean`,
registered in the `Shufflemath.lean` aggregator; `lake build Shufflemath` green, 19265 jobs;
full gate `./dev/verify_next_phase.sh` green):

1. **TV support exclusion** `tv_ge_one_sub_card_ratio`: for any `ν : Dist (Fin N)` and any
   `S ⊇ supp ν`, `1 − |S|/N ≤ TV(ν, uniform)` — proved from the library's
   `vectorTV_sum_le_positive_set` + `vectorTV_eq_positive_set` + `mass_uniformDist`
   (no new TV machinery). Contrapositive `card_ge_of_tv_le`: `TV ≤ ε` forces
   `(1 − ε)·N ≤ |S|`.
2. **Support-track combinatorics**: `PosAction` (deterministic permutation / range riffle),
   `riffCount`, `riffleSupportStep` (touching → `R ∪ (S\R)`, disjoint → unchanged),
   `supportTrack`. Theorems: `riffleSupportStep_card_le` (one riffle grows support by
   `≤ cap − 1`), `supportTrack_card_le` (`|track| ≤ |S| + (cap−1)·riffCount`, via
   `Finset.card_image_of_injective` for det steps).
3. **Minimum riffle count** `rMin N cap ε = toNat ⌈((1−ε)N − 1)/(cap−1)⌉` with spec
   `rMin_le_of_support_bound` (`1 + (cap−1)·t ≥ (1−ε)N ⟹ rMin ≤ t`, via `Int.ceil_le`
   minimality) and the combination `rMin_le_riffCount_of_card` (a track from a singleton
   reaching cardinality `≥ (1−ε)N` contains `≥ rMin` riff actions).
4. **Headline scalars, all by `norm_num`**: `rMin 500 50 (1/1000) = rMin 500 50 (1/100) = 11`;
   `rMin 1000 50 (1/1000) = rMin 1000 50 (1/100) = 21` (note: 989/49 = 20.18 → ceil 21,
   correcting an earlier slip of 20 for the 1/100 case — the arithmetic is machine-checked
   now); `rMin 503 47 (1/1000) = rMin 503 47 (1/100) = 11`;
   `rMin 100 50 (1/1000) = 3`, `rMin 100 50 (1/100) = 2`; participation counts
   `500·11/50 = 110`, `1000·21/50 = 420`.
5. **Participation double-counting** `participation_double_count`: any decidable
   card/riff incidence with every riff meeting `≤ cap` cards and every card meeting
   `≥ rMin` riffles satisfies `N·rMin ≤ cap·A` (exact `Finset.sum_comm` double count).
6. **Kernel-level transfer semantics** (the bridge's target shape):
   `IsRangeRiffleKernel` (zero pattern: mass moves only inside `R` or stays put),
   `evolveStep`, and the two support-transfer theorems
   `support_subset_image_evolveStep` / `support_subset_riffleSupportStep_evolveStep` —
   these say exactly that a kernel with the range-riffle zero pattern transfers support
   along `riffleSupportStep`, so the combinatorial bound applies to any real strategy once
   its kernels are connected.

**What remains (deck-grammar bridge, explicitly scoped next increment).**
- Construct the range-riffle position kernel from `singleRiffleLaw` (order-embedding of a
  contiguous range into the GSR word model) and prove it satisfies `IsRangeRiffleKernel`;
  connect grammar action lists to composed position kernels (`posMatrix` composition law
  already exists in `PositionKernel.lean`).
- Close the **touching-vs-actual-participation** subtlety: the per-card support bound
  rigorously lower-bounds *touching* count `τ_c` (riff ranges meeting the card's current
  support); the participation identity `Σ_c part(c) = Σ_j |R_j| ≤ cap·A` is exact for
  *actual* participation (exactly `|R_j|` cards occupy positions in `R_j` per riff), and
  `E[part(c)] ≤ τ_c` runs the wrong way — the bridge needs the direct argument that each
  card participates `≥ rMin` times (or a touching-weighted variant of the double count).
- Note the kernel formula convention: the repo's proved closed form
  `singleRiffleLaw_singleCard_position_marginal` (SingleRiffleMarginal.lean:662) is
  canonical; the proof-strategy doc's two-case formula uses a different index convention.
  The B1 bound needs only the zero pattern, not exact entries.

**Certified state: UNCHANGED** (this is formalization of the existing L=330 certificate,
not a U improvement): N=500 [330, 230496] s ≈698× / [330, 190476] ≈577×; N=1000
[1260, 1705276] / [1260, 1417156]; N=503 cap=47 [6713/10, 425616.48] /
[6713/10, 514248.813]; N=99 [33, 482] / [33, 296]; N=52 [15, 269] / [15, 434];
N=100 [33, 305] / [33, 482]; N=6 [9, 24] / [9, 33]; N≤4 OPTIMAL.

**Toolchain notes for the next increment:** `Int.ceil` on `Rat` needs
`Mathlib.Algebra.Order.Floor.Defs` + `Mathlib.Data.Rat.Floor` (the repo previously had no
ceil usage); `decide` gets stuck on Rat ceiling (kernel reduction) — use `norm_num [rMin]`
for scalars; `Finset.natCast_card_filter` (not `sum_boole`) is the filter-card/indicator-sum
bridge when casts intrude; `if_pos`/`if_neg` are deprecated in favor of
`ite_eq_left`/`ite_eq_right`.

Next: (1) deck-grammar bridge increment (range-riffle kernel construction + participation
bridge); (2) Q₁₄ ladder build in flight — record c₁₄; (3) (2,8) k=6 S₆ sector job in
flight; (4) Sturm extension to k=7 / headline shapes; (5) structural rate-dominance proof
(Route A deficit bound, Route B sector bound) — the genuine bottleneck; (6) Lean
formalization of the intertwining + projective family; (7) A2 residual telescope;
(8) B2 rate lower bound.

## 2026-12-22 (addendum 12) — SOUNDNESS REVIEW: the per-card bound's participation join (addenda 3/4) is NOT justified; the certified L=330 (N=500) / 6713/10 (N=503) rest on an incomplete step. Operator raised

**The finding.** The per-card support bound (addendum 3) and the refined participation
pricing (addendum 4) both end with the join: "every card participates ≥ r_min times; each
action supplies ≤ cap; hence A ≥ N·r_min/cap." This join is **not justified** by the
support-growth argument. Addendum 11 already flagged the underlying subtlety as open for
the bridge; this addendum records that the *paper* proof of addenda 3/4 inherits the same
gap, so the L=330 / 6713/10 entries are not yet soundly proved.

**Why.** The support argument establishes, per card c, that its position-law support is
*touched* by ≥ r_min riffles: `τ_c := #{j : μ_{c,j-1}(R_j) > 0} ≥ r_min` (a ≤ cap-range
riffle grows the support by ≤ cap−1 only when the law has mass in its range; reaching
support (1−ε)N from 1 forces ≥ r_min such touches). But the two candidate charges for the
double count each fail on one side:

1. **Touch-count charge.** `Σ_c τ_c ≤ cap·A` would give `A ≥ N·r_min/cap`, but the supply
   side is false: one riffle's range can be touched by more than cap cards' supports.
   Concrete legal configuration (N=10, cap=3): after a riffle on {1,2,3}, cards 1,2,3 have
   supports spread over {1,2,3}; a following riffle on {3,4,5} is touched by cards 1,2,3
   (mass at 3) plus cards 4,5 (point masses) = **5 > cap = 3** cards. (Total support growth
   that action is 10 > cap, so a growth-weighted variant of the charge fails too.)
2. **Expected-actual-participation charge.** `E[part_c] := Σ_j μ_{c,j-1}(R_j)` has the
   exact supply `Σ_c E[part_c] = Σ_j |R_j| ≤ cap·A` (bijection conservation: exactly |R_j|
   cards occupy R_j per realization). But the per-card *lower* bound is missing:
   `E[part_c] ≤ τ_c` (each touch contributes ≤ 1), and a card can ride many riffles with
   vanishing mass — the full-support kernel spreads a tiny mass q across the whole range,
   growing the support by ≤ cap−1 while adding only q to `E[part_c]`. So `E[part_c] ≥ r_min`
   does **not** follow from `τ_c ≥ r_min`; the support bound is an *upper* bound on
   `E[part_c]`, the wrong direction.

So the chain `N·r_min ≤ Σ_c(charged) ≤ cap·A` is missing its left inequality under every
reading of "participation." The bound `A ≥ 110` may still be true, but the current proof
does not establish it.

**Consequences.** The certified L=330 s (N=500, both ε) and L=6713/10 s (N=503) — added
today in addenda 3/4 — are NOT yet soundly proved. The prior certified L (deck-support
knapsack, 228 s at N=500; 921/2 s at N=503) is a *different* (multiplicative) argument and
is unaffected by this finding, but its own soundness should be re-verified before it is
relied on as the headline L. Until the join is repaired, the honest certified L at N=500 is
at most the knapsack value, and the optimality gap [L, U] should not quote 330 as proved.

**Resolutions (both open).** (A) Find a correct per-card argument charging a quantity that
is simultaneously ≥ r_min per card and ≤ cap per action — e.g. a mass/spreading potential
using the deck conservation `Σ_c μ_{c,j}(x) = 1`, or a touching-weighted double count where
each touch is charged by the support growth it produces. (B) Construct a legal schedule
achieving TV ≤ ε with expected participation < r_min for some card (refuting the bound),
which would lower L. Neither is done yet.

**Status.** This does NOT change the certified intervals quoted in addendum 11 (they are
unchanged as *records*), but it flags that the L=330/6713/10 entries lack a complete proof.
The goal remains NOT COMPLETE; the optimality gap at N=500 is [330 (unproved join),
230496] / [330 (unproved join), 190476] pending resolution. Operator raised.

## 2026-12-22 (addendum 13) — Q14 ladder built and certified (fast): c₁₄ = 1.205718; even subsequence creeping upward

`dev/human_shuffle_planner/data/ladder_polys_k14.py` (Q₁₄ = chi₁₄ / ((x−1)(x−lam2)(x−r3)),
lam2 = −9/490, r3 = 3/4900; deg Q₁₄ = 132, deg chi₁₄ = 135, deg R₁₄ = 34) is committed and
certified by `certify_r_ladder.py --kmax 14 --fast` (CERT_EXIT=0). Headline certified rates
(s = 50):

| k | rho_k | c_k = √s·rho_k^(1/k) |
|---|-------|----------------------|
| 12 | 4.2002326228e-10 | 1.169745 |
| 13 | 3.9638973431e-11 | 1.120316 |
| 14 | 1.7565051831e-11 | **1.205718** |

**Reading for A2.** c₁₄ = 1.205718 is the new largest per-mode constant. Both subsequences
are increasing: even (c₁₂=1.1697 → c₁₄=1.2057), odd (c₁₁=1.0655 → c₁₃=1.1203). So the c_k
are **creeping upward**, not settling at a small fixed value. This is consistent with the
A2 target rho_k ≤ (c/√s)^k needing c ≥ sup_k c_k, and the sup is at least 1.205718 and
still growing with k. The "fixed-c refuted" discriminator (c ≥ 1.169745 threshold) is
triggered: any conjecture that a *small* fixed c (below ~1.2) uniformly bounds all c_k is
refuted by c₁₄. Whether c_k converges to a finite c_inf or diverges is still open — more
k needed — but the uniform constant cannot be taken below 1.205718.

**Not a headline mover by itself.** This is a rate-theory (A2) datapoint; it does not change
the certified [L, U] at N=500. The L side is blocked on the addendum-12 soundness repair;
the U side is unchanged (chain-free all-pairs 121476 s ε=1/1000 / 81456 s ε=1/100
incumbents, measured+DP-verified but not yet proven). Next: extend the ladder to k=15,16 to
see whether c_k saturates or keeps creeping, and attempt resolution (A) of addendum 12.

## 2026-12-22 (addendum 14) — addendum-12 resolution (A) "touching-weighted double count" is CLOSED: the support-growth charge is the trivial N·cap bound, not ≤ cap

Addendum 12 left resolution (A) open with two suggested charges: a mass/spreading potential,
or "a touching-weighted double count where each touch is charged by the support growth it
produces." This addendum closes the **touching-weighted** branch with an explicit computation.

**The charge.** For a legal track, charge each riffle `j` the total *new-position* growth it
produces across all cards, `Q_j := Σ_c |R_j \ S_{c,j-1}|` (each touched card's support grows
to `R_j ∪ (S\R_j)`, adding `|R_j \ S_{c,j-1}|` positions — exactly the `riffleSupportStep`
growth in `PerCardSupportBound.lean`). A correct resolution (A) would need `Q_j ≤ cap` per
riffle so that `Σ_c Σ_j Q_{c,j} ≥ N·r_min` forces `A ≥ N·r_min/cap`.

**The computation (N=10, cap=3, contiguous-range schedule `{0,1,2},{2,3,4},{4,5,6},{7,8,9}`).**
Per-riffle new-position charge `Q_j`: **27, 25, 23, 27** — i.e. `≈ N·cap`, the *trivial*
bound (each of N cards can contribute up to `cap` new positions), never `≤ cap`. The touched-
card count per riffle is 3, 5, 7, 3 (the addendum-12 counterexample's 5 > cap appears here as
the second riffle). So the supply side `Q_j ≤ cap` fails by a factor of ~N, exactly as the
addendum-12 touch-count critique predicts: the support-growth charge inherits the same
oversupply, because a single ≤ cap-range riffle is touched by up to N cards' supports and
each contributes new positions.

**Consequence.** The touching-weighted / support-growth branch of resolution (A) is
**dead**: no normalization of the per-touch support growth can bring the per-riffle supply
down to `cap`, because the growth is a per-card set operation summed over all N cards. The
only charge with the correct supply (`Σ_c w_{c,j} = |R_j| ≤ cap` exactly, by the deck
conservation `Σ_c μ_{c,j}(x) = 1`) is the **mass weight** `w_{c,j} = μ_{c,j-1}(R_j)`, whose
defect is the *missing per-card lower bound* `Σ_j w_{c,j} = E[part_c] ≥ r_min` (a card can
ride riffles with vanishing mass, so `E[part_c] ≤ τ_c` runs the wrong way). Resolution (A)
therefore reduces to a single open question: **can the mixing requirement force a per-card
lower bound on the accumulated mass-charge `E[part_c]`?** The L2/TV/entropy potentials were
checked and all inherit the same defect (their per-riffle decrease/growth is proportional to
the mass in the range, hence vanishes for a low-mass rider). Resolution (B) (counterexample
schedule) and the mass-potential question remain open. The honest certified L at N=500 stays
the deck-support knapsack (228 s); the per-card 330 s remains unproved.

## 2026-12-22 (addendum 15) — mass-charge semantics pinned against the production oracle; per-card question cleanly reformulated; first exhaustive probe inconclusive

> **SUPERSEDED 2026-12-22 (review §1, addendum 16).** The per-card question is
> not open — it is **refuted**: the N=500 plan with 4 routes has 50 riffle
> actions with every card participating exactly 5 times and TV <= 5.2e-4, so
> "TV <= eps forces part_c >= r_min = 11" is false. Support adds over branches,
> not along a card's path. There is no repair; the per-card 330/1260/671.3 s
> figures are not bounds. Certified L is the deck-support knapsack (228/513/921-2 s).

Addendum 14 reduced resolution (A) to one open question: can the mixing requirement force a
per-card lower bound on the accumulated mass-charge `E[part_c] = Σ_j w_{c,j}`? This addendum
(i) pins the exact semantics of the mass weight `w` against the production oracle, (ii)
confirms the supply side is exact, and (iii) records the status of the first exhaustive probe.

**Semantics (from `experiments/human_shuffle/oracle.py`).** The state is `(layout, law)`, where
`law` is a distribution over deck permutations (position → card) carried in integer-mass form.
`_riffle_step(entries, bits, start, s)` reorders only the position range `[start, start+s)` of
each law entry by the literal forward binary-GSR pile transitions; `cut` is explicitly
"deterministic; the law is untouched" (it splits the pile's labels, cards do not move);
`stack`/`move` remap law positions through `_relabel_piles` (the injective deck-position map the
rearrangement induces). So the riffle range `R_j` is the riffled pile's contiguous deck-position
range, and the mass weight is `w_{c,j} = μ_{c,j-1}(R_j) = P(card c's position lies in R_j)`
under the current law.

**`w` is genuinely fractional, not a participation count.** If no cut has split a riffled pile,
a card's position mass is confined to one pile's range, so `w_{c,j} ∈ {0,1}` (the card is in the
riffled pile or not) and the mass-charge reduces to an integer participation count. But after a
cut splits a previously riffled pile, the card's spread position mass straddles the new sub-pile
boundary and `w_{c,j}` is fractional. The mass-potential question is therefore genuinely about a
fractional charge; it does **not** reduce to the combinatorial participation count. (An early
probe that accumulated `part_c += 1` per riffle of the containing pile was therefore wrong once
cuts appear; the corrected probe computes `w` from the law.)

**Supply is exact.** `Σ_c w_{c,j} = s_j ≤ cap`: the range `R_j` has `s_j` positions occupied by
exactly `s_j` cards in every realization, so `Σ_c 1_{c ∈ R_j} = s_j` pointwise, and deck
conservation (`Σ_c μ_{c,j-1}(x) = 1` for each `x`) gives the expectation `s_j`. This is the only
charge considered in addenda 12/14 whose supply is `≤ cap` exactly.

**Clean reformulation.** Resolution (A) is: does full-deck `TV ≤ ε` force
`part_c := Σ_j w_{c,j} ≥ r_min = ⌈((1−ε)N − 1)/(cap−1)⌉` for every card `c`? If so, summing over
cards gives `N·r_min ≤ Σ_c part_c = Σ_j s_j ≤ cap·A`, i.e. `A ≥ N·r_min/cap`, and the per-card
knapsack price (currently the unproved 330 s at N=500) becomes sound. Regime structure: for
`cap ≥ N`, `r_min = 1` and the bound is trivial (every card must be riffled at least once; a
probe measured all card marginals at `TV ≤ 0.069` after 3 whole-deck passes at N=8, ε=1/10,
while `r_min = 1` there). The genuine question is `cap ≪ N` (the headline regime N=500 cap=50,
`r_min = 11`), where whole-deck riffles are illegal and a card could in principle "ride" with
small mass.

**Probe status (inconclusive).** An exhaustive beam-search probe was built (per-card chain over
exact fractional `w`, deck TV tracked) at n=6, cap=3, ε=1/10 (`r_min = 3`). Two gaps remain:
(1) the probe's `stack`/`move` did not yet remap law positions (the `_relabel_piles` analogue),
so schedules using them were mis-evolved; (2) the greedy TV-descent beam reached only
`TV ≈ 0.59` within 14 actions, short of feasibility, so no verdict on `min_c part_c` was
produced. The probe is not yet decisive; the per-card question stays open. The honest certified L
at N=500 remains the deck-support knapsack (228 s); the per-card 330 s remains unproved.

## 2026-12-22 (addendum 16) — RECORD CORRECTION + trace-certificate wiring: per-card 330/1260/671.3 s bounds REFUTED (no repair exists); "residual does not accumulate" FALSE; Plancherel trace certificate wired into the planner — N=500 ε=1/1000 U 230496 s → **5176 s** (paper proof + exact Python, Lean pending); certified L restored to knapsack 228/513/921-2 s; new main gap is the L side (~22.7x at N=500)

**Governance.** [`reviews/2026-12-22-progress-review.md`](reviews/2026-12-22-progress-review.md)
(Claude Opus 5.6) replaces the 2026-12-21 review's priorities; derivation in
[`proof-strategies/2026-12-22-plancherel-routing-certificate.md`](proof-strategies/2026-12-22-plancherel-routing-certificate.md).

**1. The per-card bound is dead, not open.** Addendum 12 correctly found the gap;
addenda 14-15 kept looking for a repair. There is none: the N=500 plan with 4 routes
has **50 riffle actions, every card taking part in exactly 5**, and TV <= 5.2e-4,
refuting "TV <= eps forces part_c >= r_min = 11". Support adds up over *branches* of
the routing tree, not along a card's path — two participations already reach
50*50 > 500 positions. This refutes the *derivation*, not the number: no plan under
330 s is known, but 330 s has no proof and cannot be reported as a bound.
Record corrections applied this session:

- `planner._knapsack_lower` no longer takes the max with
  `profile_per_card_time_lower_bound`; CLI verified: N=500 ε=1/1000 prints
  `lower_bound_seconds: 228`, source "support knapsack (ideal model)".
- `tests/test_human_shuffle_bounds.py`: the tests pinning 330 / 6713/10 as certified
  values replaced by `test_per_card_bound_is_refuted_not_certified` (pins the restored
  228 / 33 / 921/2 knapsack values through `_knapsack_lower`); `bounds.py` docstrings
  for `per_card_participation_lower` / `profile_per_card_time_lower_bound` marked
  ***REFUTED — NOT a valid lower bound***, kept for the historical record only.
- Headline table above: certified L restored to **228 s** (N=500), **513 s** (N=1000),
  **921/2 s** (N=503); addenda 3/4/11/14/15's 330 / 1260 / 6713/10 figures are not
  bounds. The Lean support-growth lemmas remain fine *as lemmas*; `participation_double_count`
  has a hypothesis real plans do not satisfy.
- The stop list cancels the per-card participation repair (and the Q15+ ladders,
  labelled spectra, and `hfix`); the k=15 ladder build and the (2,8) k=6 spectrum job
  were stopped this session.

**2. "The residual does NOT accumulate" is false.** The 2026-12-21 lever-1 entry and
addendum 6 claimed TV(actual_R, ideal_R) <= TV(actual_1, ideal_1); the proof wrongly
assumes the ideal state stays uniform-within-piles after routing. A routed pile is a
stack of slices from different source piles carrying source information; a finite
riffle does not fix it. Exact counterexample (N=4, two piles of 2, one pass, swap one
card per pile): TV(actual, ideal) by round = 0.3125, **0.4258**, 0.3701, 0.2527.
`pileProtocol_tv_le_single_injection` is true but only covers more riffling on the
*same* piles; its `hfix` cannot be discharged across a route — stop trying. The
99-card-telescope "~4x loose, sharp `q3 + 1·bound`" remark is withdrawn. The flat
residual is valid. The 4156 s figure (smaller residual) is dropped; 4396 s is not a
target (its plan's 4th route follows the final riffle, so only 3 routes mix).
Withdrawal banners added to both entries.

**3. Trace certificate wired in (review step 2).** The Plancherel routing trace
certificate moved from `dev/human_shuffle_planner/plancherel_routing_bound.py`
(now a CLI/API shim re-exporting it) into the library at
`experiments/human_shuffle/plancherel.py` (mechanism by Claude Opus 5.6, derivation
and authorship preserved); `planner.plan()` merges `plan_plancherel_routing` as an
ideal-model candidate labelled "paper proof + exact Python checker, Lean pending —
NOT machine-checked". Robustness fixes over the original script: skip pile counts
with p > n or any pile < 2 (riffle needs 2 <= s <= cap), guard `interpret` with
PlanError, tie-break on the first six fields only. The reviewer's validation suite
(`tests/test_plancherel_routing_bound.py`, brute-force-verified traces/h/dimension
bounds on small decks) passes through the shim; planner suites green (59 tests).
Verified values (all reproduce the review's table exactly):

| Row | L (knapsack) | U legacy family | U trace certificate | U/L |
|---|---|---|---|---|
| N=500, 1/1000 | 228 s | 230496 s | **5176 s** (p=10, 4 routes, r=22, TV <= 5.157e-4) | 22.7x |
| N=500, 1/100 | 228 s | 190476 s | **3576 s** (p=10, 3 routes, r=18, TV <= 7.487e-3) | 15.7x |
| N=200, 1/1000 | 75 s | 23564 s | **1212 s** (p=4, 3 routes, r=21) | 16.2x |
| N=200, 1/100 | 75 s | 18956 s | **1020 s** (p=4, 3 routes, r=17) | 13.6x |
| N=503 cap47, 1/1000 | 921/2 s | 514248.8 s | **12232.1 s** (p=11, 5 routes, r=22, TV <= 6.218e-4) | 26.6x |
| N=503 cap47, 1/100 | 921/2 s | 425616.5 s | **10760.9 s** (p=11, 5 routes, r=18, TV <= 9.146e-3) | 23.4x |
| N=1000, both | 513 s | 1705276 / 1417156 s | not yet certified | — |

Planner CLI verified end-to-end at N=500 ε=1/1000: status BOUNDED, [228, 5176],
ratio 1294/57, incumbent note carrying the Lean-pending label. N=1000 needs only the
sharper dimension bound (guide §5.4: hook formula `d_(N-k,mu) = C(N,k) f^mu
prod_j (N-k-j+1)/(N-k-j+1+mu'_j)`; ln(1/pi) = 470, relaxed bound gives ln d >= 139
at k > 300 where ~580 is needed).

**Status: NOT COMPLETE.** Certified intervals (reference profile unless noted):
N=500 ε=1/1000 **[228, 5176] ≈ 22.7x** (U paper+Python, Lean pending); ε=1/100
[228, 3576] ≈ 15.7x; N=200 [75, 1212] / [75, 1020]; N=503 cap47 (size-dep.)
[921/2, 12232.1] / [921/2, 10760.9]; N=1000 [513, 1705276] / [513, 1417156]
(trace certificate not yet covering); N=99 [33, 482] / [33, 296]; N=52 [15, 269] /
[15, 434]; N=100 [33, 305] / [33, 482]; N=6 [9, 24] / [9, 33]; N<=4 OPTIMAL.
**The L side is now the main gap** (~23x at N=500 ε=1/1000). Next steps, in review
priority order: (1) N=1000 dimension bound via the hook formula (guide §5.4);
(2) tighten U — mixed pass counts per pile/round, other tables, a 3-route ε=1/1000
plan (degree-2 direct L1 bound, guide §5.3); (3) Lean: trace certificate, then the
general two-pile theorem (A4 riffle-convention bridge still owed); (4) **B2 lower
bound**: one GSR pass on s cards keeps each originally adjacent pair adjacent-and-in
order with probability exactly 1/2 + 2^-s (enumeration-checked s=2..11); with
phi(g) the probability gap g holds an original adjacent pair, a pass costs at most
one bit per gap (sum log2 phi falls <= s-1) and uniformity forces sum phi <~ 1 +
499 eps — ~86 passes / 258 s at ε=1/1000 with NO cuts; cuts destroy gaps directly
and must be charged; treat as an ingredient to combine with the support knapsack,
and **test any new bound against the 50-action N=500 plan before formalizing**.

## 2026-12-22 (addendum 17) — Hook-length dimension bound CLOSES guide §5.4: N=1000 certified by the Plancherel trace certificate, U 1705276 s → **24556 s** (ε=1/1000) / 1417156 s → **19996 s** (ε=1/100), ~70x below; N=503 cap47 U 12232.1 → **10398.17 s** / 10760.9 → **7460.82 s**; N=200 ε=1/1000 L corrected 75 → **78 s** (dyadic subsumes knapsack). Supersedes the N=1000/N=503/N=200 rows of addendum 16.

**Mechanism.** The relaxed-polytope dimension bound (`min_dim_lower`) gives
ln d ≥ 139 at k > 300 for n=1000, but the chi2 tail at R routes needs
ln d ≥ (94 + 470R)/(R−1) ≈ 585 at R=6.  The hook-length formula (validated
EXACT for all N ≤ 12 against hook-length dimensions, 0 mismatches) gives

    d_(n−k,μ) = C(n,k) f^μ ∏_{j=1..ℓ(μ′)} (a−j+1)/(a−j+1+μ′_j),   a = n−k.

`dim_lower_hook` combines three independent rational lower bounds per degree k
by max: **B1** (2k ≤ n: μ′_j ≤ p−1 ⇒ penalty ≥ C(a,k)/C(a+p−1,k), so
d ≥ C(n,k)C(a,k)/C(a+p−1,k)); **B2′** (3k ≤ n: penalty ≥ exp(−Σμ′_j/(a−j+1))
≥ exp(−k/(a−k+1)) since Σμ′ = k and j ≤ μ_1 ≤ k, and e^{−x} ≥ 1−x, so
d ≥ C(n,k)(n−3k+1)/(n−2k+1) — **tight at two-row shapes**: k=201, n=1000
gives e^497.9 = the exact d_(799,201) = (599/800)C(1000,201)); **B2**
(2k > n: d ≥ C(n,k)/C(a+p−1,p−1)); and **polyV** (d ≥ n!·v_min(p)/max_λ
∏(λ_j+p−1−j)! with the polytope restricted to λ_1 ≤ a; v_min(p) = ∏_δ(p−δ)^δ,
e^227.8 at p=20).  `min_dim_lower_hook(n,p,top)` is the min of
`dim_lower_hook` over k ∈ [n−top, n(p−1)/p]; `RoutingBound.chi2` takes the max
with the old `min_dim_lower` (max of two valid lower bounds is valid).
Validated against exact hook-length dimensions for every n ≤ 31, p ≤ 9, every
top, every partition with k ≥ 1 (1.1M cases, 0 mismatches;
`test_dim_lower_hook_against_exact`).

**Effect at n=1000, p=20** (ln(1/π) = 470): the h_k trace bound (J ≤ 500)
closes degrees to k ≈ 290 at R=6 (wall at k≈300 where the lo-term hits e^0.1);
the hook tail lifts the min dimension over k ≥ 291 from e^130 (relaxed) to
**e^598** (B2′ at k=291), so the dimension tail at R=6 is ≤ e^{94+2820−5·598}
= e^{−86}.  best_plan: ε=1/1000 → p=20, R=7, r=23, TV ≤ 9.95e-4,
**U = 24556 s**; ε=1/100 → p=20, R=6, r=20, TV ≤ 6.56e-3, **U = 19996 s**.
Both ~70x below the legacy family.

**Effect at N=503 cap47 (size-dependent):** the same hook bound cuts the route
count 5 → 3/4: ε=1/1000 → p=11, R=4, r=23, **U = 10398.17 s**; ε=1/100 →
p=11, R=3, r=20, **U = 7460.82 s**.  N=500/200/99 unchanged (the relaxed bound
already sufficed; the trace certificate had already closed them).

**N=200 L correction.** The dyadic-granularity exclusion is ε-dependent: at
ε=1/1000 it gives 78 s (subsumes the deck-support knapsack 75 s), at ε=1/100
it gives 75 s (= knapsack).  The planner reports L = max(knapsack, dyadic), so
the N=200 ε=1/1000 row is **[78, 1212] ≈ 15.5x**; the ε=1/100 row stays
[75, 1020].

**Status: NOT COMPLETE.** Updated certified intervals (reference profile unless
noted): N=500 ε=1/1000 **[228, 5176] ≈ 22.7x** (U paper+Python, Lean pending);
ε=1/100 [228, 3576] ≈ 15.7x; N=200 ε=1/1000 **[78, 1212] ≈ 15.5x**, ε=1/100
[75, 1020] ≈ 13.6x; N=503 cap47 (size-dep.) ε=1/1000 **[921/2, 10398.17] ≈
22.6x**, ε=1/100 **[921/2, 7460.82] ≈ 16.2x**; N=1000 ε=1/1000
**[513, 24556] ≈ 47.9x**, ε=1/100 **[513, 19996] ≈ 39.0x** (all U paper+Python,
Lean pending); N=99 [33, 482] / [33, 296]; N=52 [15, 269] / [15, 434];
N=100 [33, 305] / [33, 482]; N=6 [9, 24] / [9, 33]; N<=4 OPTIMAL.  **The L side
remains the main gap** (~23x at N=500, ~48x at N=1000).  Next steps, review
priority order: (1) tighten U — mixed pass counts per pile/round, other tables,
a 3-route ε=1/1000 plan (degree-2 direct L1 bound, guide §5.3); (2) Lean: trace
certificate (now with the hook dimension bound), then the general two-pile
theorem (A4 riffle-convention bridge still owed); (3) **B2 lower bound**
(gap-probability support bound, validated against the 50-action N=500 plan
before formalizing).

## 2026-12-22 (addendum 18) — Mixed per-pile pass counts (guide §5.2): N=500 ε=1/1000 U 5176 → **5041 s**, ε=1/100 3576 → **3528 s**; N=200 1212 → **1188** / 1020 → **984**; N=1000 ε=1/100 19996 → **19744**; N=503 cap47 10398.17 → **10231.7** / 7460.82 → **7305.2**. Supersedes the N=500/200/1000/503 rows of addendum 17.

**Mechanism.** Guide §5.2: let the per-route riffle count vary by pile.
The flat residual bound `(R+1) Σ_i d_{n_i}(r_i)` is unchanged — one `r`
per pile, identical across rounds — so per-pile variation is exactly the
endorsed residual evaluated at different pass counts, and the residual
formula's separability lets the pass vector be chosen to minimize the
total number of riffle actions. `best_plan` now solves, for each
(p, R), the separable problem

    minimize Σ_i r_i   subject to   Σ_i d_{n_i}(r_i) ≤ (ε − chain_R)/(R+1)

by exact dynamic programming over (pile index, total passes), value =
minimum residual sum (`_mixed_passes`).  Greedy water-filling is INVALID
here and was the first attempt's bug: `d(s, r)` is not convex in r — it
sits at 1.0 below the mixing threshold (~1.5·log2 s) and then decays
steeply — so marginal gains *increase* before they decay, and
largest-marginal-gain-first concentrates all passes on one pile (the
probe returned (26×9, 19), 253 actions, worse than uniform 220).  The
DP is exact up to float rounding of the residual sums; a relative
1e-9 margin absorbs that, and `best_plan` re-verifies every candidate
with exact rational arithmetic (`tv = chain + (R+1) Σ d(s_i, r_i)`,
skipped if `tv > ε`), so float noise can only cost a candidate, never
soundness.  The uniform-r candidate is kept alongside, and the winning
row is the min over both under the production pricing.

**Effect** (`best_plan`, paper proof + exact Python, Lean pending;
`python3 -m experiments.human_shuffle.plancherel`):

| Instance | Old U | New U | Winning vector |
|---|---|---|---|
| N=500 ε=1/1000 (p=10, R=4) | 5176 s | **5041 s** | 9 piles r=21 + 1 pile r=22 (211 actions/route vs 220) |
| N=500 ε=1/100 (p=10, R=3) | 3576 s | **3528 s** | mixed r=17-18 |
| N=200 ε=1/1000 (p=4, R=3) | 1212 s | **1188 s** | mixed r=20-21 |
| N=200 ε=1/100 (p=4, R=3) | 1020 s | **984 s** | mixed r=16-17 |
| N=1000 ε=1/100 (p=20, R=6) | 19996 s | **19744 s** | mixed r=19-20 |
| N=1000 ε=1/1000 (p=20, R=7) | 24556 s | 24556 s | uniform r=23 already optimal |
| N=503 cap47 ε=1/1000 (p=11, R=4) | 10398.17 s | **10231.7 s** | mixed r=22-23 |
| N=503 cap47 ε=1/100 (p=11, R=3) | 7460.82 s | **7305.2 s** | mixed r=19-20 |

The N=500 ε=1/1000 vector (211 actions/route, residual 1.883e-4 ≤
budget 1.960e-4, uniform 21 infeasible at 1.982e-4) matches the guide's
§5.2 estimate of 5032 s to within pricing noise; ε=1/100 gives 3528 s
against the guide's 3531 s.  N=99/52/100/6 headline rows are unchanged —
their certified U comes from other planner families (deterministic99,
A3 two-pile, exact single-pile incumbent), and the Plancherel family at
those sizes is now within 2 s of or below them but not below the
ledger rows (N=99 ε=1/1000: Plancherel 484 s vs ledger 482 s; N=100
ε=1/100: 307 s vs 305 s; N=52 ε=1/100: 307 s vs 269 s).

**Status: NOT COMPLETE.** Updated certified intervals (reference profile
unless noted): N=500 ε=1/1000 **[228, 5041] ≈ 22.1x** (U paper+Python,
Lean pending); ε=1/100 [228, 3528] ≈ 15.5x; N=200 ε=1/1000
**[78, 1188] ≈ 15.2x**, ε=1/100 [75, 984] ≈ 13.1x; N=503 cap47
(size-dep.) ε=1/1000 **[921/2, 10231.7] ≈ 22.2x**, ε=1/100
**[921/2, 7305.2] ≈ 15.9x**; N=1000 ε=1/1000 **[513, 24556] ≈ 47.9x**,
ε=1/100 **[513, 19744] ≈ 38.5x** (all U paper+Python, Lean pending);
N=99 [33, 482] / [33, 296]; N=52 [15, 269] / [15, 434]; N=100
[33, 305] / [33, 482]; N=6 [9, 24] / [9, 33]; N≤4 OPTIMAL.  **The L side
remains the main gap** (~22x at N=500, ~48x at N=1000).  Next steps,
review priority order: (1) Lean: trace certificate (with the hook
dimension bound and now the mixed-r residual), then the general two-pile
theorem (A4 riffle-convention bridge still owed); (2) **B2 lower bound**
(gap-probability support bound, validated against the 50-action N=500
plan before formalizing); (3) further U tightening only via a rigorous
degree-2 L1 bound (guide §5.3) — multiplicity tightening of Σ C(N,k) h_k^R
is research-level and the naive Σ h_k^R drop is REFUTED (N=6 (2,2,2):
exact chi2(1) = 10.25 > Σ h_k).

## 2026-12-22 (addendum 19) — Lean trace-certificate increment 1 (`PlancherelTrace.lean`) + B2 ingredient PROVEN (structural adjacent-pair survival); N=200 merge confirmation 1188 s re-verified

**Lean (review step 5, increment 1).** New module
`Shufflemath/FiniteDeck/PlancherelTrace.lean` (registered in the
`Shufflemath.lean` aggregator and the `dev/verify_next_phase.sh` targeted
list), building cleanly on `Shufflemath.TotalVariation`:

- `chi2 μ ν = Σ_x (mass μ x − mass ν x)² / mass ν x` (Rat, Fintype);
- `chi2_nonneg`, `chi2_eq_zero_iff` (χ² = 0 ↔ μ = ν, via
  `Finset.single_le_sum` term extraction);
- **`two_tv_sq_le_chi2`: `(2·TV)² ≤ χ²`** — the final conversion step of the
  Plancherel certificate, proved over ℚ with Mathlib's Engel-form
  Cauchy–Schwarz (`Finset.sq_sum_div_le_sum_sq_div`) plus `Dist.sum_mass`
  (Σν = 1) and `sq_abs`; no sqrt needed for the algebra;
- `tv_le_sqrt_chi2_div_two`: `TV ≤ √χ²/2` (the certificate-facing form,
  via `Real.sq_sqrt` + `exact_mod_cast`).

This is the assembly step that turns any χ² upper bound into a TV bound;
the operator-norm bound `χ²(δ_xP^R, U) ≤ Σ_k C(N,k) h_k^R + tail` (W_k
decomposition, hook-length estimates) is the next Lean increment. Gate ran
with the module in the targeted list.

**B2 ingredient (review step 6): the exact adjacent-pair survival fact is
now PROVEN for all s, not just enumerated for s = 2..11.**

    One GSR pass on an s-card pile keeps any adjacent-and-in-order pair
    adjacent-and-in-order with probability exactly 1/2 + 2^-s, at every
    position.

Structural proof (`dev/human_shuffle_planner/plancherel_b2_lower_bound.py`,
tests `tests/test_plancherel_b2_adjacent_pair.py`): condition on the cut
c = #zeros of the driving word; the event is "the letter emitting card x is
immediately followed by the letter emitting card x+1"; three cases give word
counts C(s−1,c−1) (both left, Vandermonde), 1 (boundary: the unique word
0^c 1^(s−c)), C(s−1,c) (both right); the two binomial tails CANCEL via
Pascal, leaving 2^(s−1)+1 words, independent of x. Verified: closed form
exact for s = 2..30 at all positions; brute-force 2^s-word enumeration
agrees for s = 2..18 (extends the review's s = 2..11).

**The reviewer's "~86 passes / 258 s" accounting is RECONSTRUCTED exactly**
(earlier note here called it unreproducible; superseded). φ(g) = P(gap g
holds some original adjacent pair, in order); initially Σφ = 499, TV ≤ ε
forces Σφ ≤ 499/500 + 499ε = 1.499 at ε=1/1000; Jensen gives
Σ log2 φ ≤ 499·log2(1.499/499) = −4181.3 bits; each 50-card pile pass
lowers each gap's −log2 φ by < 1 bit (survival fact), ≤ 49 bits/pass;
4181.3/49 = 85.33 → **86 passes = 258 s**; ε=1/100 → 65 passes = 195 s.
Pinned in `bit_accounting_passes` + test.

**The gain term is RESOLVED — pair transition law closed form.** f(s,a,b) =
P(card at start position a lands immediately before card at b in one pass)
depends only on (a,b) (the emitting letter is determined by (a, cut)), with
f(s,a,a+1) = 1/2+2^-s, f(s,a,a−1) = 2^-s, f(s,a,b) = C(s−1,|b−a|−1)/2^s
for |b−a| ≥ 2 (mixed-source cases only; mixed-case Vandermonde
Σ_k C(a+k,a)C(s−2−a−k,d−1−k) = C(s−1,d−1)); verified all (a,b), s = 2..14.
Gain term β_s = C(s−1,⌊(s−1)/2⌋)/2^s ≈ 0.056 at s=50 — NOT exponentially
small. But the accounting survives gain: φ′ ≤ αφ + gain only REDUCES the
net decrease of −log2 φ, so the 86-pass figure is internally valid as a
no-cuts accounting.

**[CORRECTED 2026-12-23 — review 2026-12-23 correction 1, addendum 37: the
"REFUTED" claim below was a UNITS ERROR. The 50-action plan has 50 riffle
ACTIONS, each consisting of r = 22 passes — 1100 passes total (1055 in the
current mixed-r plan), not 50. It does not contradict the 86-pass no-cuts
accounting, and B2 is NOT blocked. The paragraph below is kept for the
historical record only; its "resolution" and "research core" framing is
superseded. What survives of the worry: (i) the no-cuts argument says nothing
about plans WITH cuts; (ii) the per-gap gain step "φ′(g) ≤ αφ(g) + gain" is
not a per-gap statement — a surviving pair moves to another gap. Both are
repaired by the doubly stochastic potential of guide 2 §1.2 (A = aM, every
row and column sum a = 1/2 + 2^-s), which charges a pass on s cards < s−1
bits and a cut ≤ K bits for every K ≥ 1; with #stacks = #cuts and
≥ ceil(n/cap) − 1 cuts this gives N=500 ε=1/1000 L = 83 passes + 9 cuts =
285 s — paper proof + exact Python checker, NOT independently reviewed, Lean
pending; certified L stays 228 until it is verified and wired in (item C).]**

**The 50-action test RUNS: the no-cuts accounting is REFUTED as a theorem.**
The 50-action N=500 plan (review §1: 4 routes, 50 riffle actions = 50 pile
passes, every card in exactly 5, TV ≤ 5.2e-4) achieves ε with 50 passes <
86. Resolution: the plan's 4 deterministic ROUTES destroy original-pair
adjacency en masse (≥ 4181 − 50·49 = 1731 bits); the accounting charged
only riffle passes. The review's rough cut-charged estimate does not beat
228 s either. **B2 stands or falls on a rigorous, tight charge for
cuts/routes/stacks** — deterministic actions change φ by unbounded amounts
(φ→0 at a cut line). This is the research core of B2; stall rule applied,
switching to the next highest-value item.

**N=200 merge confirmation.** The full planner merge at N=200 ε=1/1000
(reference profile) completed: `incumbent_seconds = 1188`, ratio 198/13 —
matches the addendum-18 row exactly. (CLI exit code 1 is the nonzero-gap
convention, not a failure; JSON complete.)

**Status: NOT COMPLETE.** Intervals unchanged: N=500 ε=1/1000
**[228, 5041] ≈ 22.1x**, ε=1/100 [228, 3528] ≈ 15.5x; N=200 ε=1/1000
**[78, 1188] ≈ 15.2x**, ε=1/100 [75, 984] ≈ 13.1x; N=503 cap47 ε=1/1000
**[921/2, 10231.7] ≈ 22.2x**, ε=1/100 [921/2, 7305.2] ≈ 15.9x; N=1000
ε=1/1000 **[513, 24556] ≈ 47.9x**, ε=1/100 [513, 19744] ≈ 38.5x; N=99
[33, 482] / [33, 296]; N=52 [15, 269] / [15, 434]; N=100 [33, 305] /
[33, 482]; N=6 [9, 24] / [9, 33]; N≤4 OPTIMAL.  The L side remains the
main gap.  Next steps: (1) Lean increment 2 — the operator-norm/χ² bound
(W_k conditional-expectation argument per guide §5.5) feeding
`two_tv_sq_le_chi2`; (2) B2 — gain term resolved (pair transition law
closed form), no-cuts accounting refuted by the 50-action plan [SUPERSEDED,
addendum 37: units error — 1100 passes, not 50; B2 unblocked; rigorous
charging in hand as the charged-cuts potential, guide 2 §1, paper + exact
Python, Lean pending]; the remaining piece is wiring that charging in; (3) further U tightening
only via a rigorous degree-2 L1 bound (guide §5.3).

## 2026-12-22 (addendum 20) — Lean increment 2 layer 2 LANDED (`PlancherelRelabel.lean`); U-side 3-route probe: balanced table is h2-optimal, gap needs the degree-2 bound

**Lean (review step 5).** `Shufflemath/FiniteDeck/PlancherelRelabel.lean`
committed (ad7469a, gate exit=0): the relabelling action
`g • A := A.val ∘ g⁻¹` on `Allocation N p n`, its `MulAction` instance,
fiber cardinality `n i`, and **transitivity** (`perm_smul_transitive`:
any two same-profile allocations lie in one orbit, glued fiberwise via
`Equiv.sigmaFiberEquiv`/`sigmaCongrRight`).  These are exactly the
`htrans` hypothesis `PlancherelSymmetry.chi2_kernel_row_const_of_transitive`
needs.  Registered in the aggregator and the gate's targeted list.

**U-side probe (review step 4 residue: "other tables, the 3-route
eps=1/1000 plan").**  Exact probes of `RoutingBound` at N=500:

- R=3 chain = **1.0943e-3 > eps = 1e-3** — the 3-route eps=1/1000 plan
  misses by 9.4% on the chain alone, dominated by the exact degree-2 term
  C(500,2)·h2^3 = 4.79e-6 (h2 = (9/490)^2 for the balanced all-5 table).
- **Table search is a dead end:** random transportation tables give
  h2 ≈ 1.4–8.4 (4 orders worse); single 4-cell moves improve h2 by at
  most 1.1% (chain 1.077e-3, still > eps); pile counts p=11,12,13 have
  h1 > 0 and chain(3) ≥ 6.1e-3.  The balanced all-5 table at p=10 is the
  h2 optimum to within 1%.
- Pile counts: p=10 (all-50) is forced by cap=50 and is the unique
  h1 = 0 layout; R=4 with mixed r=21/22 (5041 s) is the family optimum —
  the residual (R+1)Σd ≈ 9.5e-4 consumes 95% of the eps budget, so a
  worse table cannot be traded for cheaper routes at R=4.
- **Conclusion:** the 3-route eps=1/1000 plan (~1000 s saving) requires a
  sharper degree-2 bound — the guide §5.3 "direct L1 bound on degree 2"
  idea, which the review marked speculative ("could make it work").  No
  sound shortcut found; do not re-run the table probe.

Intervals unchanged: N=500 ε=1/1000 **[228, 5041] ≈ 22.1x**, ε=1/100
[228, 3528]; N=1000 ε=1/1000 [513, 24556] ≈ 47.9x.  **NOT COMPLETE** —
L side the main gap; B2 still blocked on rigorous cut/route charging.  [superseded 2026-12-23, addendum 37: units error — B2 unblocked.]

---

## 2026-12-22 (addendum 21) — Lean increment 2 layer 2b LANDED (`PlancherelRouting.lean`): start-independence of chi2 for ANY position-action kernel — the routing certificate's structural core, machine-checked

**Lean (review step 5).** `Shufflemath/FiniteDeck/PlancherelRouting.lean`
(gate exit=0, zero warnings, registered in the aggregator and the gate's
targeted list): the routing round is a position-permutation noise law — an
instance of `permutationActionKernel` — and layer 2b proves deck
relabelling commutes with the position action:

- `deck_perm_transitive` — `Deck N = Equiv.Perm (Fin N)` under the regular
  left action `g • d = g * d` is transitive: `d₂ * d₁⁻¹` carries `d₁` to
  `d₂` (`mul_assoc`, `inv_mul_cancel`, `mul_one`).
- `mass_map_deck_relabel` — the fiber of `q ↦ g * q` at `z` is exactly
  `{g⁻¹ * z}` (group iff `g * x = z ↔ x = g⁻¹ * z`), so
  `mass (μ.map (q ↦ g * q)) z = mass μ (g⁻¹ * z)` via
  `Dist.map_mass_eq_univ_fiber` + `Finset.sum_eq_single_of_mem`.
- `permutationActionKernel_commutes` — reassociation
  `trans p (g * d) = g * (d * p)` through `StdSimplex.map_comp` gives
  `K (g * d) = (K d).map (q ↦ g * q)`, hence the commutation relation
  `mass (K (g•d)) z = mass (K d) (g⁻¹•z)` in the exact `hcomm` shape.
- `rowSq_permutationActionKernel_const` / `chi2_permutationActionKernel_const`
  — the row sum-of-squares (and chi2 against `GSR.uniformDist`) of ANY
  `permutationActionKernel` is start-independent: the `hcomm` + `htrans`
  pair `chi2_kernel_row_const_of_transitive` needs now holds for the whole
  position-action family, since the ideal riffle/deal round is a
  state-independent law of POSITION permutations.  The Plancherel trace
  certificate's start-independence step is machine-checked for every such
  kernel.

**Pin notes.** `Equiv.Perm.mul_apply`/`mul_def`/`inv_def` exist in this pin
(the PositionAction docstring's missing-lemma claim is outdated);
`Monoid.toMulAction` makes `•` = `·*·` on `Deck N` (bridged via
`smul_eq_mul`/`show` at default transparency); `if_neg`/`if_pos` are
deprecated → `ite_eq_right`/`ite_eq_left`; no constructive `DecidableEq`
instance exists for `Deck N`/`Equiv` types → `Classical.decEq _` + plain
`have` (Prop-valued; the style linter prefers `have` over `haveI`).

**Next Lean item (review step 5b): the general two-pile theorem (A3
certification).**  Scoped: the riffle side is fully general (`rifflePassTV`,
`tv_powConv_singleRiffleLaw_eq_localTV`, `pileTelescopeBoundExact_finTwo`,
`physicalPileProtocol`, `pileIdealProtocol`, `twoPileCap`), and `q3`
(Gate6FiniteGSR.lean:78) is a concrete instance of the general
exchange-count-chain TV — it equals `commander_tv_after_three_exchange25`
(BernoulliLaplace) exactly, whose `transitionNumerator (N m k x y)` is
already general in (N m k x y) and matches Python `fixed_exchange_tv(n,m,k,t)`
cell-for-cell (`ell−m+x = (N−m)−(m−x)`, unique `b` from `(x−a)+b = y`).
Missing piece: a general `exchangeChainTV (n m k X)` with general
row-stochasticity and hypergeometric-stationarity proofs (double
Vandermonde: `Σ_a C(x,a)C(m−x,k−a) = C(m,k)` and
`Σ_b C(m−x,b)C(ell−(m−x),k−b) = C(ell,k)` factor the numerator), then the
general telescope assembly mirroring
`deterministic99Family148_physical_vs_ideal_tv_le` +
`deterministic99IdealList_tv_le_q3`.  The A4 riffle-convention bridge
(M-form vs K-form transpose) stays owed before any forward-marginal
formalization.

Intervals unchanged: N=500 ε=1/1000 **[228, 5041] ≈ 22.1x**, ε=1/100
[228, 3528]; N=1000 ε=1/1000 [513, 24556] ≈ 47.9x.  **NOT COMPLETE** —
L side the main gap; B2 still blocked on rigorous cut/route charging.  [superseded 2026-12-23, addendum 37: units error — B2 unblocked.]

## 2026-12-22 (addendum 22) — Lean increment 2, A3 increment 1 LANDED (`TwoPileExchange.lean`): the general two-pile exchange chain, row-stochastic on feasible rows, q3 bridge machine-checked

New module `Shufflemath/FiniteDeck/TwoPileExchange.lean` (namespace
`Shufflemath.FiniteDeck`), registered in the aggregator and in
`dev/verify_next_phase.sh`.  This is the first piece of the **general
two-pile theorem** (review step 5b / A3 certification), replacing the
specialized `Fin 50` Commander engine as the foundation for the exact
exchange-chain tail bound.

**New general definitions** (all general in `(n m k X)`):

- `ExchangeState m := Fin (m+1)` — macrostate = number `x` of original-left
  cards in the left pile of an `n`-card deck split `m` / `n−m`.
- `exchangeMatrix n m k` — exact exchange kernel =
  `BernoulliLaplace.transitionWeight n m k x.val y.val`.
- `exchangeTarget n m` — hypergeometric stationary law
  `C(m,x)·C(n−m,m−x)/C(n,m)`.
- `exchangeInitial m` — complete segregation point mass at `x = m`.
- `exchangeChainTV n m k X` — exact TV after `X` exchanges from segregation,
  computed by the materialized array engine (`exchangeTable` /
  `stepExchangeArray` / `runExchangeArray` / `exchangeRun`, the
  `commanderRun25` pattern) so `native_decide` stays cheap.

**Structural core (fully proved, no `native_decide`):**

- `nat_vandermonde`: `Σ_{i≤r} C(p,i)C(q,r−i) = C(p+q,r)` via Mathlib's
  `Nat.add_choose_eq` (antidiagonal form) +
  `Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk`.  (Correction to the
  addendum-21 scoping note: Mathlib *does* have binomial Vandermonde, at
  `Data/Nat/Choose/Vandermonde.lean`; the earlier search only hit the
  determinant-flavored `LinearAlgebra/Vandermonde.lean`.)
- `sum_g_aux` (private): the guarded double-count sum over target states
  collapses to the unguarded sum over return counts, by window
  `⊆ range` (`sum_subset`), guard cleanup (`sum_congr` + `split_ifs`), and
  the bijection `y ↦ y−(x−a)` (`sum_bij`); degenerate cases `a > x` or
  `k−a > m−x` vanish because the corresponding binomial factor is zero.
  Needs `hx : x ≤ m` (without it the identity is false: e.g. `x−a > m`
  leaves the window empty while `C(m−x,k−a) = C(0,0) = 1` survives).
- `exchange_transitionNumerator_sum`: for feasible `x` (`x ≤ m`,
  `m−x ≤ n−m`) the numerators sum to the denominator `C(m,k)·C(n−m,k)` —
  `sum_comm` swaps the sums, `sum_g_aux` collapses each inner sum,
  `mul_sum`/`sum_mul` factor, then two `nat_vandermonde` applications with
  `x+(m−x) = m` and `(m−x)+((n−m)−(m−x)) = n−m` (omega).
- `exchangeMatrix_rowStochastic` (`hk : k ≤ min m (n−m)`): every feasible
  row sums to `1` — `sum_div`, `Nat.cast_sum`, `exchange_sum_range` (Fin →
  range reindex via `sum_bij`), the numerator-sum theorem, and `div_self`
  with the nonzero denominator from `Nat.choose_ne_zero_iff`.

**Instance certificates (`native_decide`):**

- `exchangeTarget_fixed_point_99_50_25`: the hypergeometric target is a
  fixed point of one 99/50/25 exchange step (general stationarity deferred;
  detailed balance is a nontrivial binomial identity).
- `exchangeChainTV_99_50_25_3_eq_q3`: **the bridge** — the general chain TV
  after three 25-card exchanges from complete segregation equals `q3`
  (Gate6FiniteGSR.lean:78), which `tests/test_deterministic_fixed_cut.py`
  already pins to Python `fixed_exchange_tv(99, 50, 25, 3)`.  So the general
  definition inherits the Python-verified scalar at the headline instance.

**Build notes (reusable):** cross-module `native_decide` needs
`public meta import` of every module whose declarations appear in the
compiled term (`Shufflemath.BernoulliLaplace`, `Shufflemath.TotalVariation`,
`Shufflemath.FiniteDeck.Gate6FiniteGSR` here) — the `TerminalReset.lean`
pattern; without it the compiler leaves unresolvable external symbols
("Could not find native implementation of external declaration").  Also
`simp only` will not infer the `ℕ → ℕ → M` summand function for
`sum_antidiagonal_eq_sum_range_succ` (higher-order matching); use the
`_mk` variant with `rw`, or Mathlib's `Nat.add_choose_eq` directly.

Deferred (increment 2): `exchangeTarget_sum` (target is a distribution),
general stationarity, and the telescope assembly mirroring
`deterministic99Family148_physical_vs_ideal_tv_le` +
`deterministic99IdealList_tv_le_q3`, then per-headline-instance exports
(N = 52/99/100 rows).  The A4 riffle-convention bridge (M-form vs K-form
transpose) stays owed before forward-marginal formalization.

Intervals unchanged: N=500 ε=1/1000 **[228, 5041] ≈ 22.1x**, ε=1/100
[228, 3528]; N=1000 ε=1/1000 [513, 24556] ≈ 47.9x.  **NOT COMPLETE** —
L side the main gap; B2 still blocked on rigorous cut/route charging.  [superseded 2026-12-23, addendum 37: units error — B2 unblocked.]
Next step: increment 2 — general telescope assembly on
`exchangeChainTV` + per-headline exports.

## 2026-12-23 (addendum 23) — Lean increment 2, A3 increment 2a LANDED (`TwoPileExchangeBridge.lean`): the array-engine TV **is** the `Dist`-level TV — the macro bridge to the G2 machinery, machine-checked

New module `Shufflemath/FiniteDeck/TwoPileExchangeBridge.lean`
(namespace `Shufflemath.FiniteDeck`), registered in the aggregator and in
`dev/verify_next_phase.sh`.  This closes the addendum-22 deferral "target is
a distribution + bridge" and connects increment 1's `native_decide`-able
array engine to the general Bernoulli–Laplace (G2) machinery: the main
theorem

- **`exchangeChainTV_eq_tv_run`**: `exchangeChainTV n m k X =
  Dist.tv (FiniteKernel.run (blExchangeKernel (exchangeAdm n m k …)) X
  (pointMass (segState n m …))) (blStationaryDist (exchangeAdm n m k …))`
  for `0 < m < n`, `0 < k ≤ min m (n−m)`.

  G2.13 `two_physical_perfect_exchanges_uniform_deck`
  (BLDisintegration.lean:179) has exactly this RHS at `p = exchangeAdm`,
  `x0 = segState`, so the bridge is the missing link between the exchange
  chain and the uniform-deck disintegration route.

**Ingredients (all proved, no `native_decide`):**

- `exchangeAdm n m k hm hmn hk0 hk : ExchangeAdmissible` (N=n, m=m, r=m) +
  rfl projections; `segState` (all-`m`-special segregated macrostate);
  `blStateOf` (feasible `ExchangeState m` → `BLState n m m`, feasibility
  `m − x ≤ n − m` is exactly the lower window bound once `blLo`/`blHi`
  unfold).
- Pointwise identities, all `rfl` (definitional):
  `transitionWeight_gen_eq_3arg`, `blStationary_eq_exchangeTarget`,
  `exchangeMatrix_eq_mass_kernel` (kernel entry = `Dist.mass` of the
  `blExchangeKernel` entry).
- Window closure: `transitionNumerator_below_window` and
  `exchangeMatrix_below_window` — `m − y > n − m` forces
  `C(n−m, m−y) = 0` (`Nat.choose_eq_zero_of_lt` + omega).
- Arrayification compatibility: `exchangeArrayGet_ofFn`,
  `exchangeTable_getElem`, and the pos/zero split step lemmas
  `stepExchangeArray_mass_pos` / `_zero` (one array step = one
  `FiniteKernel.apply` mass on the window, `0` outside, via
  `sum_subset` + `sum_bij` with `blStateOf`), generalized by
  `runExchangeArray_mass_rep` (induction over `X`, conjunction of the
  window and outside-window statements, matching `run`'s recursion), with
  `exchangeInitialArray_mass_pos` / `_zero` and hence
  `exchangeRun_mass_pos` / `_zero`.
- TV transport: the `X`-step sum localizes to the feasible window on both
  sides (`sum_subset` + `sum_bij` over the window), giving the bridge; the
  final alpha-equivalence (`BLState n m m` vs the elaborated kernel state
  space) closes by `rfl`.
- `exchangeTarget_sum` (`m ≤ n`): the hypergeometric target sums to `1` —
  deferred increment-1 item, via `nat_vandermonde` + `sum_bij` reindex +
  `sum_div` + `div_self`.
- Instance export `tv_run_blExchangeKernel_99_50_25_3_eq_q3`: at the
  N=99 headline the `Dist`-level three-exchange TV from segregation equals
  the pinned literal `q3` (bridge + increment-1 `native_decide`).

**Build notes (reusable):**

- **`rw`/`simp` pattern matching fails on projection-typed arguments**:
  `blExchangeKernel p` expects `BLState p.N p.m p.r`, but an argument
  elaborated at `BLState n m m` leaves unreduced projections
  `(exchangeAdm …).N` that the rw matcher will not see through.  The
  identities are still *definitional* (`mass ∘ ofFun` is `rfl`), so use
  **`rfl`, not `rw`**, for mass→scalar chains.
- **omega atomizes projections of anonymous constructors**
  (`(⟨z.val, ⋯⟩).val` becomes an opaque atom it cannot connect to
  `z.val`): hoist the omega proof into a `have` about `z.val` directly;
  the elaborator's defeq check at default transparency does iota-reduce
  the projection when the finished proof term is passed.
- `x ∉ univ.filter p` → `¬ p x` via
  `Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeas⟩` (the `intro x _ hinf`
  hypothesis is not directly the negation).
- `((T[x]!)[y]!)` must be parenthesized — `![` is vector notation and
  swallows the first `[`.
- `simp only` cannot see through `blLo`/`blHi`; unfold
  (`simp only [blLo, blHi]`) before omega.
- A multi-rewrite `rw [hL, hR]` can leave an alpha-equivalent goal that
  its trailing `rfl` does not close (different but defeq binder types);
  add an explicit `rfl`.

Intervals unchanged: N=500 ε=1/1000 **[228, 5041] ≈ 22.1x**, ε=1/100
[228, 3528]; N=1000 ε=1/1000 [513, 24556] ≈ 47.9x.  **NOT COMPLETE** —
L side the main gap; B2 still blocked on rigorous cut/route charging.  [superseded 2026-12-23, addendum 37: units error — B2 unblocked.]
Next step: increment 2b — general family telescope (swapLawGen +
membership effect, absorption chain, ideal-leg identities) on the bridged
`exchangeChainTV`, then 2c per-headline exports (N=52/99/100).

## 2026-12-23 (addendum 24) — Increment 2b-step-1 LANDED: the general deck-level two-pile exchange-chain theorem + all headline scalar pins

**Commit:** increment 2b-step-1 (this addendum's companion code commit).
**Status:** NOT COMPLETE. Intervals unchanged: N=500 ε=1/1000 **[228, 5041] ≈ 22.1x**,
ε=1/100 [228, 3528]; N=200 ε=1/1000 [78, 1188], ε=1/100 [75, 984];
N=503 cap47 ε=1/1000 [921/2, 10231.7], ε=1/100 [921/2, 7305.2];
N=1000 ε=1/1000 **[513, 24556] ≈ 47.9x**, ε=1/100 [513, 19744];
N=99 [33, 482]/[33, 296]; N=52 [15, 269]/[15, 434]; N=100 [33, 305]/[33, 482];
N=6 [9, 24]/[9, 33]; N ≤ 4 OPTIMAL.  L side remains the main gap; B2 remains
blocked on rigorous cut/route charging (stall rule; test against the 50-action
N=500 plan first).  [superseded 2026-12-23, addendum 37: units error — B2
unblocked; the "test" premise was the misreading.]  U-side 3-route ε=1/1000 plan: blocked/dead-end (do not re-run).

**What landed (code):**

1. `Shufflemath/FiniteDeck/TwoPileExchangeBridge.lean`:
   - `two_pile_physical_exchange_chain_tv_eq_exchangeChainTV (n m k X)`:
     **the general `(n, m, k, X)` two-pile exchange-chain theorem, deck level** —
     `Dist.tv (run (exchangeThenLocalReset (membership n m) (localLift n m)
     (rawExchange (exchangeAdm n m k …))) X (pointMass (segState n m)) ∘
     (uniformCountFiberMembership ∘ localLift)) (GSR.uniformDist (Deck n))
     = exchangeChainTV n m k X`.  This is review-§4's "general Lean theorem over
     (n, m, k, X)" — the generic G2.13 deck-uniform headline composed with the
     2a array↔Dist bridge: `exact h1.trans h2.symm`, where `h1` is
     `two_physical_perfect_exchanges_uniform_deck (exchangeAdm …) (segState …) X`
     and `h2` is `exchangeChainTV_eq_tv_run`.  The defeq analysis done in advance
     held on the first build (the goal's `n/m`-written LHS is definitionally the
     projected `exchangeAdm` form; `exact` checks at default transparency).
2. `Shufflemath/FiniteDeck/TwoPileExchange.lean` — five new `native_decide`
     scalar pins (Lean authoritative; Python `fixed_exchange_tv` cross-checks
     exact at each) and their ε-close lemmas (`rw [eq]; norm_num`):
     - `exchangeChainTV_99_50_25_2_eq` = 12255318415559330995522631403472464258192877 /
       4933350368865509640837610315994582805439728012 ≈ 0.00248418 (< 1/100).
     - `exchangeChainTV_100_50_25_2_eq` = same rational (the (99 vs 100, same
       m,k) equality holds structurally at t = 1,2,3 — verified by two
       independent Python implementations before pinning).
     - `exchangeChainTV_52_8_7_2_eq` = 50395704683 / 15816640257600 ≈ 0.00318625 (< 1/100).
     - `exchangeChainTV_52_7_6_3_eq` = 8295301138016077 / 48538085318431233525 ≈ 0.00017090 (< 1/1000).
     - `exchangeChainTV_100_50_25_3_eq_q3` (equals `q3` ≈ 2.576e-5, < 1/1000).
     These are exactly the exchange-chain (`q_X`) legs of the headline
     two-pile family rows: N=99 ε=1/100 (50,49) k=25 X=2; N=100 ε=1/100
     (50,50) k=25 X=2; N=52 ε=1/100 (8,44) k=7 X=2; N=52 ε=1/1000 (7,45)
     k=6 X=3; N=100 ε=1/1000 (50,50) k=25 X=3.

**Why this matters:** the exchange leg of every headline row (N=52, 99, 100) is
now machine-checked *at the deck level* against the general theorem — not just
the N=99 ε=1/1000 row's ideal-leg `q3`.  What remains for a full family
certificate (steps 2b-2..4): generalize the per-phase riffle telescope
(`physicalPileProtocol_tv_le_telescopeBoundExact_powerTwo`), generalize the
ideal-leg identity (route through G2.13 + this bridge instead of the
99-specialized `TerminalReset`), and assemble family costs.

**Next step:** 2b-step-2 — the general per-phase telescope lemma; then the
family assembly for N=52/99/100.  In parallel, B2's only remaining piece stays
blocked pending rigorous cut/route charging (ingredient test vs the 50-action
N=500 plan).  [superseded 2026-12-23, addendum 37: units error — B2
unblocked; the "ingredient test" premise was the misreading.]  **NOT COMPLETE.**

## 2026-12-23 (addendum 25) — Increment 2b-step-2: the general two-pile family descent (`TwoPileFamily.lean`) — induction over phases, validated against the certified 99-card bound

**Status:** NOT COMPLETE. Intervals unchanged: N=500 ε=1/1000 **[228, 5041] ≈ 22.1x**,
ε=1/100 [228, 3528]; N=200 ε=1/1000 [78, 1188], ε=1/100 [75, 984];
N=503 cap47 ε=1/1000 [921/2, 10231.7], ε=1/100 [921/2, 7305.2];
N=1000 ε=1/1000 **[513, 24556] ≈ 47.9x**, ε=1/100 [513, 19744];
N=99 [33, 482]/[33, 296]; N=52 [15, 269]/[15, 434]; N=100 [33, 305]/[33, 482];
N=6 [9, 24]/[9, 33]; N ≤ 4 OPTIMAL.  L side remains the main gap; B2 remains
blocked on rigorous cut/route charging (stall rule).  U-side 3-route ε=1/1000
plan: blocked/dead-end (do not re-run).

**What landed (code):** `Shufflemath/FiniteDeck/TwoPileFamily.lean` (new module,
in the aggregator + gate list):

1. `twoPilePhaseStep (N) (n) (hsum) (t) (hn) (m1) (m2)`: the generalized
   `hphase` step of the 99 certificate — one physical phase (riffles at
   `2 ^ t i` labels) plus one ideal phase moves TV by at most the exact
   telescope `pileTelescopeBoundExact 2 n t` (triangle + exact per-row
   telescope + Dobrushin contraction), now for every `N`, split and depths.
2. `twoPileInterleave` / `twoPileInterleaveIdeal`: the `j`-fold interleaving
   `(phase, cut)^j` as kernels, built trailing-cut-exposed for the induction.
3. `twoPileInterleave_tv_le`: **general two-pile family descent** — the
   `j`-fold interleaving from any start law is within
   `j * pileTelescopeBoundExact 2 n t` of the ideal interleaving.  Induction
   on `j`: base `tv μ μ = 0`; step = cut TV-invariance (hypothesis `hcut`,
   satisfied by any injective deterministic kernel) + phase step + IH.
   Replaces the hand-written four-step calc of
   `deterministic99Family148_physical_vs_ideal_tv_le` with one induction for
   every phase count.
4. `twoPileFamily_phases_tv_le`: the `(j + 1)`-phase family protocol (the
   interleaving followed by a final phase) is within
   `(j + 1) * pileTelescopeBoundExact 2 n t` — the bound shape of the
   certified 148-riffle protocol, generalized.
5. `family99_fourPhase_via_general`: **validation instantiation** — at
   `N = 99`, `j = 3`, split `twoPileCap99`, depths `family99PhaseCounts`,
   with the fixed cut's TV-invariance hypothesis proved inline
   (`Dist.tv_map_eq_injective` + `fixedCutDeck_injective`), the general
   machinery reproduces exactly the certified
   `4 * pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts` budget.

**Cross-check established:** Python's `single_tv(s, r)` (the per-phase term of
the A3 family bound formula `q_X + Σ (X+1)(d_m(r0) + d_o(r1))`) **is** the
Lean `rifflePassTV s r` — verified exactly at `(50, 19)` against the pinned
`localTVNum/localTVDen` literals.  So the Python family bound formula and the
Lean telescope budget are the same scalar object; the family certificates for
the headline rows reduce to (a) this descent, (b) the ideal-leg bridge
(G2.13 + `two_pile_physical_exchange_chain_tv_eq_exchangeChainTV`, landed in
2b-step-1), and (c) `native_decide` pins of `exchangeChainTV` +
`rifflePassTV` (step-1 pins landed).

**Build notes (reusable):**

- `FiniteKernel.apply_comp` is simp-normalized in the *comp* direction
  (`apply (apply mu K) L = apply mu (comp K L)`); to expose nested applies
  from a comp form, rewrite with `← FiniteKernel.apply_comp`.
- In this Mathlib, `add_le_add_left h c` appends `c` on the **right**
  (`a + c ≤ b + c`); for left-addition use `add_le_add (le_refl _) h`.
- `namespace Shufflemath.FiniteDeck` (single form) closes with one
  `end Shufflemath.FiniteDeck` + the section `end` — not the nested
  `end FiniteDeck / end Shufflemath / end` trio used by files that open
  `namespace Shufflemath` + `namespace FiniteDeck` separately.
- Structural-recursive `Nat`-indexed defs generate `rfl` equation lemmas for
  the `0`/`j+1` cases (`twoPileInterleave_zero`/`_succ` as `:= rfl`).

**Next step:** 2b-step-3 — generalize the ideal-leg identity (route the family
ideal side through G2.13 + the exchange-chain bridge instead of the
99-specialized `TerminalReset`), then 2b-step-4 family assembly + cost
accounting (generalize `deterministic99Family148_cost_and_tv`) to machine-check
the N=52/99/100 rows.  In parallel B2's only remaining piece stays blocked
pending rigorous cut/route charging.  [superseded 2026-12-23, addendum 37:
units error — B2 unblocked.]  **NOT COMPLETE.**
## 2026-12-23 (addendum 26) — Increment 2b-step-3a LANDED: the general (n, m, k, X) two-pile family ideal-leg collapse (`TwoPileIdealLeg.lean`) — `apply mu (compList (idealLegList R C (n+1))) = run E (n+1) mu` for abstract kernels, instantiated at the two-pile `R = D;L`, `C = cut`, `E = D;K;L`; module in aggregator + gate list, gate-verified

**What landed (code):** `Shufflemath/FiniteDeck/TwoPileIdealLeg.lean` (new module,
in the aggregator + gate list).  It generalizes the 99-specialized ideal-leg
collapse (`deterministic99IdealList_apply_eq_run`, which leans on the
99-specific `TerminalReset`/`L = PAK` noise-invariance) into a *family* identity
over arbitrary kernels, then instantiates it at the two-pile protocol:

1. **Generic collapse (`section IdealLegCollapse`, hypothesis-free).**  Over
   abstract `R C E : FiniteKernel alpha alpha` with the two algebraic laws
   `hrcr : comp (comp R C) R = E` and `helcr : comp E R = E`, the theorem
   `idealLeg_collapse_gen (n) (mu) : apply mu (compList (idealLegList R C (n+1)))
   = run E (n+1) mu` holds by induction on `n`.  Base: `idealLegList R C 1 =
   [R,C,R]` collapses to `E` via `comp_assoc` + `hrcr`, and `run E 1 mu =
   apply mu E`.  Step: peel the trailing `[C,R]` (`compList_append_gen`), fold
   via `crE_gen` (the `E ; C ; R = E` law derived from `hrcr`/`helcr`), apply the
   IH, and reindex `run E (n+2) = apply (run E (n+1)) E`.
   - `idealLegList R C n` is the recursive list `[R, C, R, C, …, R]` with `n`
     copies of `C` and `n+1` of `R` (`0 => [R]`, `n+1 => idealLegList R C n ++
     [C, R]`).  (The earlier design note's `List.replicate X [R,C] ++ [R]` was
     wrong — `replicate` nests; the recursive def replaces it.)
   - Helper laws: `apply_reset_cut_reset_gen`, `apply_E_reset_gen`,
     `apply_E_cut_reset_gen`, `crE_gen` — all hypothesis-free.

2. **Two-pile instantiation (`section TwoPileIdealLegInstance`).**  Top-level
   kernel defs take the feasibility hypotheses as *explicit binders* (no section
   capture — a section `variable (h : Prop)` would make `h` an explicit parameter
   of any def using it and break higher-order `comp`):
   `twoPileResetKernel = sourceIdealResetKernel (twoPilePartition …)` (= `D;L`
   by `resetP_twoPile_eq_D_L`), `twoPileDetMembership`, `twoPileLocalLift`,
   `twoPileCutKernel`, `twoPileExchangeKernel`, `twoPileChainKernel = D;K;L`.
   Then:
   - `twoPile_rcr : comp (comp R C) R = E` (via `twoPile_square`, which folds
     `D;K = fun d => K (membership d)` and applies `resetP_cut_D_eq_D_K`).
   - `twoPile_elcr : comp E R = E` (via `twoPileLocalLift_comp_D` =
     `localLift_preserves_membership`, regroups with explicit
     `(comp_assoc L D L).symm`, then `comp_id_left`).
   - `twoPileIdealLeg_collapse (hm0 hmn hkpos hk0 hk1) (n) (mu) :
     apply mu (compList (idealLegList R C (n+1))) = run (twoPileChainKernel …)
     (n+1) mu` — the family ideal-leg identity at the two-pile protocol.
   - `subsetExchangeMembershipKernel_congr` (the `exchangeAdm` proof-arg
     congruence) proved by `rfl`-based `Dist` extensionality
     (`StdSimplex.ext` + `Finsupp.ext` + `rfl`), avoiding the
     `subsetExchangeMembershipKernel_mass` rewrite that fails under
     `Membership N m` vs `Membership (exchangeAdm …).N (exchangeAdm …).m`
     implicit-transparency.

**Status of the TV bound (honest, NOT established here).**  This module delivers
the *structural collapse* — the ideal-leg pushforward from an arbitrary start law
`mu` equals `run E (n+1)`.  Turning it into the headline bound
`TV ≤ exchangeChainTV N m k X + (X+1)·telescope` is increment **2b-step-3b/4**:
it must route `run E (n+1) (pointMass d)` through the certified bridge
`two_pile_physical_exchange_chain_tv_eq_exchangeChainTV` (whose start is the
*segregated* deck `segState`, not an arbitrary `d`) and then add the phase
telescope budget.  That start-independence step is **not** established: the
ideal-leg kernel `E = D;K;L` is not a permutation-action kernel, so the 99
noise-invariance argument (`L = PAK`) does not transfer verbatim.  Resolving the
arbitrary-start design decision is the named next increment.

**Build notes (reusable):**

- **Section-variable capture:** a section `variable (h : Prop)` makes `h` an
  *explicit* parameter of every def that mentions it, which breaks higher-order
  `FiniteKernel.comp`.  Pattern that works: prove the collapse *generically*
  over hypothesis-free abstract kernels, define the concrete kernels as top-level
  defs taking the hypotheses as explicit binders, then instantiate via
  `idealLeg_collapse_gen (twoPile_rcr …) (twoPile_elcr …) n mu`.
- **`rw [subsetExchangeMembershipKernel_mass]` fails** when the index has type
  `Membership N m` but the lemma wants `Membership (exchangeAdm …).N
  (exchangeAdm …).m` (not unifiable under implicit transparency).  Use `rfl`-based
  `Dist` extensionality instead.
- **`calc` step RHS must syntactically match the next step's LHS;** `comp_assoc`
  direction is fragile — prefer `← comp_assoc` or an explicit
  `show … from (comp_assoc …).symm` to disambiguate the inner regrouping.
- **Truncate + concat** (`head -n N file > /tmp/head.lean; cat /tmp/head.lean
  /tmp/tail.lean > file`) is the robust way to replace a file tail when the
  replacement is large (Edit/Write cannot truncate to a prefix).

**Next step:** 2b-step-3b — route `run E (n+1) (pointMass d)` through the
exchange-chain bridge + telescope budget (resolve the arbitrary-start design
decision); re-verify the six headline row parameters against the planner first
(the carried six-row table disagrees with the ledger table at
`human-time-planner-ledger.md:1940-1946`; AUTHORITATIVE rows: N=52 ε=1/100
split (8,44) k=7 X=2 r=(11,16) TV 0.00908 269 s; N=52 ε=1/1000 split (7,45)
k=6 X=3 r=(14,19) TV 0.00092 434 s; N=99 ε=1/100 split (50,49) k=25 X=2
r=(15,15) TV 0.00987 296 s; N=100 ε=1/100 split (50,50) k=25 X=2 r=(15,16) TV
0.00819 305 s; N=100 ε=1/1000 split (50,50) k=25 X=3 r=(18,19) TV 0.000977
482 s; N=99 ε=1/1000 = certified family148 482 s).  Then 2b-step-4 family
assembly + cost accounting (generalize `deterministic99Family148_cost_and_tv`).
In parallel B2's only remaining piece stays blocked pending rigorous cut/route
charging.  [superseded 2026-12-23, addendum 37: units error — B2 unblocked.]
**NOT COMPLETE.**## 2026-12-23 (addendum 27) — Increment 2b-step-3b (first piece): the two-pile chain kernel IS the deck-level physical exchange (`twoPileChainKernel_eq_rawExchange`) — the ideal-leg collapse's `run E (n+1)` now has the kernel identity that routes it into the certified exchange-chain bridge

**What landed (code):** `Shufflemath/FiniteDeck/TwoPileIdealLeg.lean` gains
`twoPileChainKernel_eq_rawExchange (N m k) (hm0 hmn hkpos hk0 hk1) (hkmin)`:
`twoPileChainKernel N m k … = rawExchange (exchangeAdm N m k …)`.  The composed
kernel `E = D ; K ; L` (membership read-back, perfect-local `k`-exchange, local
lift) is *definitionally* the generic physical exchange `rawExchange`
(A3KernelLaw.lean:63), whose body is the same three-fold composition; the only
mismatch is the `ExchangeAdmissible` `k ≤ min m (N-m)` proof field, absorbed by
`subsetExchangeMembershipKernel_congr` (proof fields are irrelevant to the
kernel).  Gate-verified.

**Why it matters for 2b-step-3b.**  The bridge `two_pile_physical_exchange_chain_tv_eq_exchangeChainTV`
runs `PhysicalExchangeReduction.exchangeThenLocalReset (membership) (localLift)
(rawExchange p) = rawExchange ; (D ; L)`.  Since `rawExchange = D ; K ; L` and
`L ; D = identity` (`localLift_preserves_membership`), that is
`D ; K ; L ; D ; L = D ; K ; L = rawExchange` — so the bridge's per-step kernel
*is* `E`.  Combined with `twoPileChainKernel_eq_rawExchange`, the ideal-leg
collapse's `run E (n+1)` and the bridge's `run (exchangeThenLocalReset) X` are
the **same kernel run** (at `X = n+1`).  The remaining 2b-step-3b gap is purely
the **start law**: the collapse's `pointMass d` versus the bridge's lifted
segregated start `apply (pointMass (segState n m)) (uniformCountFiberMembership ;
localLift)`.  Because `rawExchange = D ; K ; L` and the `D` read-back depends
only on the input's membership pushforward, `run rawExchange (n+1) μ` is a
function of `μ`'s membership-marginal alone — the planned route is to show the
family's ideal-leg output has the bridge start's membership-marginal (or a
membership-marginal-equivalent one), collapsing the start gap.

**Next step:** 2b-step-3b (cont.) — (i) the corollary
`exchangeThenLocalReset … (rawExchange p) = rawExchange p` (kernel algebra from
`localLift_preserves_membership`); (ii) the membership-marginal start-collapse
lemma routing `run rawExchange (n+1)` to the bridge; (iii) re-verify the six
headline row parameters against the planner first (AUTHORITATIVE rows at
`human-time-planner-ledger.md:1940-1946`).  Then 2b-step-4 family assembly +
cost accounting.  In parallel B2's only remaining piece stays blocked pending
rigorous cut/route charging.  [superseded 2026-12-23, addendum 37: units
error — B2 unblocked.]  **NOT COMPLETE.**
## 2026-12-23 (addendum 28) — Increment 2b-step-3b (second piece): the bridge's per-step map is the identity on the two-pile chain kernel (`exchange_reset_collapse` + two corollaries) — the ideal-leg collapse and the exchange-chain bridge now provably run the SAME kernel

**What landed (code):** `Shufflemath/FiniteDeck/TwoPileIdealLeg.lean` gains three
declarations:

1. `exchange_reset_collapse {X Y} (A : FiniteKernel X Y) (B : FiniteKernel Y Y)
   (C : FiniteKernel Y X) (h : comp C A = identity)`:
   `comp (comp (comp A B) C) (comp A C) = comp (comp A B) C`.  Generic kernel
   algebra: for a lift `C` whose membership read-back `A` satisfies `C ; A = id`,
   the trailing composite `(A ; C)` is absorbed by `(A ; B ; C)`.  Proof is a
   four-step `calc` using `comp_assoc`, the hypothesis `h`, and `comp_id_left`.

2. `twoPile_exchangeThenLocalReset_chainKernel (N m k) (hm0 hmn hkpos hk0 hk1)`:
   `PhysicalExchangeReduction.exchangeThenLocalReset (membership N m _)
   (localLift N m _) (twoPileChainKernel N m k …) = twoPileChainKernel N m k …`.
   Instantiates (1) at `A = twoPileDetMembership`, `B = twoPileExchangeKernel`,
   `C = twoPileLocalLift`, with `h = localLift_preserves_membership` (the
   `L ; D = identity` law, A3KernelLaw.lean:50).  The `show` step re-expresses
   the goal in the unfolded `comp` form so `exact` closes by defeq.

3. `twoPile_exchangeThenLocalReset_rawExchange (N m k) (hm0 hmn hkpos hk0 hk1)
   (hkmin)`: the same statement in terms of `rawExchange (exchangeAdm N m k …)`
   (the kernel the exchange-chain bridge actually runs), obtained by rewriting
   with `twoPileChainKernel_eq_rawExchange` and applying (2).

Gate-verified (`./dev/verify_next_phase.sh`, GATE_EXIT=0).

**Why it matters for 2b-step-3b.**  Addendum 27 established the kernel identity
`twoPileChainKernel = rawExchange`; addendum 28 establishes that the bridge's
per-step map `exchangeThenLocalReset (membership) (localLift) (·)` is the
**identity on that kernel** — appending the trailing `localReset = D ; L` after
`E = D ; K ; L` changes nothing, because `E` already ends in the local lift and
`L ; D = identity`.  Concretely the bridge's run
`run (exchangeThenLocalReset …) X σ` equals `run E X σ` for the same start `σ`.
So the ideal-leg collapse's `run E (n+1)` and the bridge's `run (exchangeThenLocalReset)
X` are not merely "the same kernel" (addendum 27) — they are the *same run map*,
pointwise in the start.  The only remaining 2b-step-3b gap is therefore **purely
the start law**: the collapse's `pointMass d` versus the bridge's lifted
segregated start `apply (pointMass (segState n m)) (uniformCountFiberMembership ;
localLift)`.  Because `E = D ; K ; L` and the `D` read-back depends only on the
input's membership pushforward, `run E (n+1) μ` is a function of `μ`'s
membership-marginal alone — the planned route is to show the family's ideal-leg
output has the bridge start's membership-marginal (or a membership-marginal-
equivalent one), collapsing the start gap.

**The start gap, precisely.**  `membership N m hm d` is the *set* of cards in the
left pile (`TwoPile.lean:134`), and `localLift = FiberDisintegration.fiberLaw`
(`A3KernelLaw.lean:43-45`) — uniform within each membership fiber.  So
`run E (j+1) μ` is order-randomized and its TV to uniform is governed by the
membership-marginal after the exchanges; `run E (j+1) μ` depends on `μ` only
through `μ.map membership`.  The bridge start
`σ = apply (pointMass (segState n m)) (uniformCountFiberMembership ; localLift)`
has membership-marginal **uniform over all size-`m` subsets**, while the family
certificate's start `pointMass d` has membership-marginal a **point mass on one
subset**.  These are *not* equal, so the addendum-27 "match the membership-
marginal" route does **not** close for arbitrary `d`.  The genuine open question
is whether `exchangeChainTV n m k X` (the segregated/uniform-over-memberships
start) is the **worst case over all starts** `d` — i.e. whether
`sup_d TV(run E (j+1) (pointMass d) → uniform) = TV(run E X σ → uniform)`.  The
99 escaped this only because its ideal round is a PAK kernel with
`ideal3_anyDeck_tv_le_q3` (start-independent); the general `E = D ; K ; L` is not
PAK, so that argument does not transfer.  Resolving this decides whether the
headline rows' `exchangeChainTV`-based TV bounds are worst-case-valid or only
segregated-start-valid.

**Next step:** 2b-step-3b (cont.) — (i) settle the worst-case-vs-segregated-start
question above (the last structural gap; if the segregated start is not worst
case, the row bounds need a worst-case correction or a start-restricted
certificate); (ii) re-verify the six headline row parameters against the planner
first (AUTHORITATIVE rows at `human-time-planner-ledger.md:1940-1946`);
(iii) scalar pins / `norm_num` for `exchangeChainTV` + `(X+1)·telescope < ε` per
row.  Then 2b-step-4 family assembly + cost accounting.  In parallel B2's only
remaining piece stays blocked pending rigorous cut/route charging.
[superseded 2026-12-23, addendum 37: units error — B2 unblocked.]
**NOT COMPLETE.**
## Addendum 29 — Lean increment 2b-step-4 groundwork: family-assembly connection lemma (gate-verified)

**Commit:** (this commit) — `Shufflemath/FiniteDeck/TwoPileIdealLeg.lean`.
Gate: `./dev/verify_next_phase.sh` GATE_EXIT=0 (`/tmp/gate_familyconn.log`).
Build: `lake build Shufflemath.FiniteDeck.TwoPileIdealLeg` exit=0.

### What was added

**`twoPileInterleaveIdeal_comp_protocol`** (TwoPileIdealLeg.lean): for the
two-pile ideal family,

```
comp (twoPileInterleaveIdeal N n hsum t cutK j) (pileIdealProtocol N 2 n hsum)
  = compList (idealLegList (pileIdealProtocol N 2 n hsum) cutK j)
```

i.e. the ideal side of `twoPileFamily_phases_tv_le` — the `j` interleaved
`(idealPhase, cut)` pairs followed by the final ideal phase — is exactly the
flat ideal-leg kernel list `idealLegList P C j` = `[P, C, P, …, C, P]` with
`j` cuts and `j + 1` ideal phases. Proof: induction on `j`; the successor case
is a five-step `calc` re-associating `comp` and applying
`compList_append_gen`. Note `compList` is `Shufflemath.compList` (Perturbation.lean),
**not** `FiniteKernel.compList` — an earlier draft failed on that qualification.

### Why this matters (2b-step-4 route)

This is the missing link between the two proved halves:

1. `twoPileFamily_phases_tv_le` bounds the family's physical run by the ideal
   run plus `j * pileTelescopeBoundExact 2 n t` (ideal side =
   `apply μ (comp (twoPileInterleaveIdeal j) P)`).
2. `twoPileInterleaveIdeal_comp_protocol` rewrites that ideal side as
   `apply μ (compList (idealLegList P C j))`.
3. `twoPileIdealLeg_collapse` identifies `compList (idealLegList P C j)` with
   `run E j` (E = twoPileChainKernel = rawExchange, via
   `twoPileChainKernel_eq_rawExchange`).
4. `exchangeChainTV_eq_tv_run` + `twoPile_exchangeThenLocalReset_*` (addendum
   28) connect `run E j` from the segregated start to `exchangeChainTV n m j X`.

So for the family start `pointMass d`, the ideal-side TV is
`TV(run E j (pointMass d) → uniform)`, which is exactly the quantity the
start-law question (addendum 28, "The start gap, precisely") governs:
`exchangeChainTV` is the segregated-start value; the worst case over all
starts `d` is `sup_d TV(run E (j+1) (pointMass d) → uniform)` (convexity puts
the sup at a point mass). Settling whether these coincide is the remaining
structural step before the headline rows can be machine-checked as
worst-case bounds.

### Status

NOT COMPLETE. Intervals unchanged: N=500 [228, 5041] ≈22.1× (ε=1/1000),
[228, 3528] (ε=1/100); N=1000 [513, 24556] ≈47.9×; N=503 cap47 [921/2,
10231.7]; N=200 [78, 1188]; N=99 [33, 482]; N=52 [15, 434]; N=100 [33, 482].
Next step: (a) settle the worst-case-vs-segregated-start question for
`exchangeChainTV` (addendum 28); (b) 2b-step-4 family assembly + cost
accounting generalizing `deterministic99Family148_cost_and_tv` to
N=52/99/100 once (a) is resolved or a start-restricted certificate is chosen.
## Addendum 30 — Lean increment 2b-step-4 (first piece): ideal-leg identity + family assembly + start-independence core, AND the corrected start-gap analysis

**Commit:** (this commit) — `Shufflemath/FiniteDeck/TwoPileIdealLeg.lean`,
section `IdealLegIdentity`.  Gate: `./dev/verify_next_phase.sh` GATE_EXIT=0
(`/tmp/gate_marginal.log`).  Build: `lake build Shufflemath.FiniteDeck.TwoPileIdealLeg`
exit=0; aggregator `lake build Shufflemath` exit=0.

### What was added (four lemmas)

1. **`pileIdealProtocol_congr`** — `pileIdealProtocol` is congruent in the
   capacity function and its sum proof (`subst n'; rfl`, the 99
   `pileIdealProtocol_congr99` template generalized to abstract `p`).

2. **`pileIdealProtocol_twoPile_eq_reset`** — the **ideal-leg identity at the
   two-pile split**: when the family capacity is the canonical two-pile split
   `n = fun i => if i = 0 then m else N - m`, then
   `pileIdealProtocol N 2 n hsum = twoPileResetKernel N m hmn` (i.e. the family
   ideal phase IS the two-pile `D ; L` reset).  Proof: congruence to the
   canonical capacity, then `pileIdealProtocol_eq_reset` + `rfl`.

3. **`twoPileFamily_ideal_side_eq_run`** — **family ideal side = exchange-chain
   run**: the ideal side of `twoPileFamily_phases_tv_le`,
   `apply (apply μ (twoPileInterleaveIdeal j+1)) (pileIdealProtocol N 2 …)`,
   equals `run (twoPileChainKernel …) (j+1) μ`.  This chains addendum 29's
   `twoPileInterleaveIdeal_comp_protocol` + `twoPileIdealLeg_collapse` through
   the new ideal-leg identity, closing the family-assembly route:
   family physical run → ideal run `run E (j+1) μ` → (addendum 27/28) the
   certified exchange-chain bridge.

4. **`twoPileChain_run_marginal`** — **start-independence core (marginal
   form)**: `run E (Y+1) μ1 = run E (Y+1) μ2` whenever
   `apply μ1 (twoPileDetMembership) = apply μ2 (twoPileDetMembership)` (the
   membership pushforward agrees).  Core: one step `run E 1 μ = L_* K_* D_* μ`
   depends only on `D_* μ`; induction pushes the equality through `Y+1` steps
   via `run_succ_add`.  (Build lesson: `rw [run_succ_add]` binds the tail
   argument from the first match only, so the induction's successor case needs
   one explicit `have := run_succ_add (Y+1) E μ₁` / `… μ₂` per side.)

### The start gap, CORRECTED (addendum 28's claim was wrong)

Addendum 28 ("The start gap, precisely") asserted that the bridge start
`σ = apply (pointMass segState) (uniformCountFiberMembership ; localLift)` has
membership-marginal **"uniform over all size-`m` subsets"**.  That is false.

- `uniformCountFiberMembership` (BLRefinement.lean:1501) maps a `BLState`
  count `x` to the uniform distribution on `{S : Membership N m :
  countInPile S = x.val}`.  For the bridge `r = m`, so
  `countInPile S = (S ∩ markedSet N m).card`.  `segState` has `val = m`, and
  `markedSet N m = {0, …, m-1}` has cardinality `m`, so the unique size-`m`
  subset with marked-count `m` is `markedSet` itself:
  `uniformCountFiberMembership (segState) = pointMass markedSet`.
- Hence `σ = localLift_*(pointMass markedSet)` (uniform over decks whose left
  pile is exactly `markedSet`), and since `localLift ; membership-read-back =
  identity` (`twoPileLocalLift_comp_D`), `D_* σ = pointMass markedSet`.

So the bridge start's membership-marginal is a **point mass on `markedSet`**,
not uniform over all size-`m` subsets.  The addendum-28 framing of the gap as
"point mass vs uniform-over-subsets" was a misreading; the real comparison is
between `D_* (pointMass d) = pointMass (leftCards d)` and `pointMass markedSet`.

### The reduced start-gap question (what remains)

Because `E = D ; K ; L` and `D ; L = identity`, unrolling gives
`run E (j+1) (pointMass d) = localLift_* (K^{j+1} (pointMass (leftCards d)))`
— the run depends on the start deck `d` **only through the membership subset**
`S = leftCards d`.  The marginal lemma above is exactly this reduction in
equality form.  So the worst-case-over-all-starts question of addendum 28
collapses to a single symmetric question:

> Is `TV(localLift_* (K^{j+1} (pointMass S)) → uniform)` the **same for every
> size-`m` subset `S`**?

If yes, then `exchangeChainTV` (the `S = markedSet` value, via the bridge) is
the TV for **every** start `d`, so `exchangeChainTV` is trivially the worst
case and the headline rows are worst-case-valid with no start correction.

The building block already exists: `subsetExchangeKernel_equivariant`
(SubsetExchange.lean:233) gives `K(σS, σT) = K(S, T)` for any bijection
`σ : Fin N → Fin N`, i.e. pointwise card-relabeling equivariance of the
exchange kernel.  The remaining pieces are (i) lifting that pointwise kernel
equivariance to distribution equivariance `K_*(σ·ν) = σ·K_*(ν)`; (ii) the
local-lift equivariance `localLift_*(σ·ν) = σ·localLift_*(ν)`; (iii) the deck
card-relabeling action compatibility
`leftCards (d.trans σ) = σ · leftCards d`; (iv) TV invariance under the deck
permutation (`tv_bijective_invariance` + `uniformDeck_relabel_invariant`, both
already used by `action_run_tv_noise` in Gate6K1Bridges.lean).  Note the deck
action needed here is **post-composition** (`d.trans σ`, card relabeling), not
the codebase's `act p d = p.trans d` (pre-composition); the membership
equivariance is under the post-composition action.

### Status

NOT COMPLETE.  Intervals unchanged: N=500 [228, 5041] ≈22.1× (ε=1/1000),
[228, 3528] (ε=1/100); N=1000 [513, 24556] ≈47.9×; N=503 cap47 [921/2,
10231.7]; N=200 [78, 1188]; N=99 [33, 482]; N=52 [15, 434]; N=100 [33, 482].
Next step: (a) prove the four equivariance pieces above to settle the
worst-case-vs-segregated-start question (expected: `exchangeChainTV` is the
worst case, so the rows need no start correction); (b) 2b-step-4 cost
accounting generalizing `deterministic99Family148_cost_and_tv` to N=52/99/100.
## Addendum 31 — Lean increment 2b-step-4: chain unrolling (deck → membership bridge)

**Date:** 2026-12-23.  **Module:** `Shufflemath/FiniteDeck/TwoPileIdealLeg.lean`,
new `section StartIndependence` (inside `TwoPileIdealLegInstance`).

### What landed

Four lemmas that bridge the **deck-level** exchange chain to the
**membership-level** exchange chain, the first structural piece of the
start-independence theorem (review step 5, "general two-pile theorem"):

1. `twoPileDetMembership_pointMass (hmn) (d)` —
   `apply (pointMass d) D = pointMass (membership d)`: the membership
   read-back kernel `D = twoPileDetMembership` sends a point mass to the
   point mass on its membership.  Proof: `apply_pointMass` + `rfl`
   (`twoPileDetMembership N m hmn d = pointMass (membership … d)` is
   definitional).

2. `twoPile_apply_L_then_D (hmn) (μ : Dist (Membership N m))` —
   `apply (apply μ L) D = μ`: applying the local lift `L =
   twoPileLocalLift` and reading the membership back is the identity on
   membership distributions.  Proof: `apply_comp` + `twoPileLocalLift_comp_D`
   (`L ; D = identity`) + `apply_id_left`.  (Note `μ` lives on the
   **membership** type, not the deck type — `L : Membership → Deck`,
   `D : Deck → Membership`.)

3. `twoPile_apply_chainKernel (hm0 hmn hkpos hk0 hk1) (μ : Dist (Deck N))` —
   `apply μ E = apply (apply (apply μ D) K) L`: one step of the chain kernel
   `E = D ; K ; L` from any deck distribution.  Proof: unfold `E` and two
   `← apply_comp`.

4. `twoPileChain_run_unroll (hm0 hmn hkpos hk0 hk1) (j) (d)` — the headline:

   `run E (j+1) (pointMass d) = apply (run K (j+1) (pointMass (membership d))) L`.

   Proof by induction on `j` using 1–3 and `D ; L` collapse
   (`twoPile_apply_L_then_D`): the base case reads the membership off the
   point mass and runs one `K` step; the inductive step peels one `E`
   (`run_succ_add`), applies the IH, expands `E`, collapses the interior
   `L ; D` pair, and re-assembles one more `K` step (`run_succ_add`).

### Why it matters

Combined with `fiberLaw_apply_tv_eq_marginal_tv`
(`Shufflemath/FiberDisintegration.lean:314`, since
`twoPileLocalLift = fiberLaw (membership …) membership_surjective`), the
unrolling reduces the deck-level TV to the membership-level TV:

`TV(run E (j+1) (pointMass d) → uniform) = TV(run K (j+1) (pointMass (membership d)) → marginalLaw)`.

The membership-level quantity is then constant over the size-`m` subset
`membership d` by `K`-equivariance (`subsetExchangeKernel_equivariant`) +
`marginalLaw` invariance + `tv_bijective_invariance`, and equals
`exchangeChainTV` (the certified bridge quantity).  So `exchangeChainTV`
is the TV from **every** deck start — settling the worst-case-vs-segregated
start question affirmatively (the rows need no start correction).  This
corrects addendum 28's open question.

### Proof-development notes

- `congr 1` on `apply X L = apply Y L` produces **one** goal `X = Y`, not
  two; the earlier two-`show`-bullet structure was wrong.  Replaced with a
  direct `rw`-chain over the helper lemmas, which is robust to the actual
  goal shape.
- The `show … from` terms that invoked `deterministic_apply_pointMass`
  directly triggered a 200k-heartbeat `isDefEq` timeout (unfolding
  `membership`/`leftCards`); the helper-lemma route (`apply_pointMass` +
  definitional `rfl`) avoids it.
- `twoPile_apply_L_then_D` must take `μ : Dist (Membership N m)` (not
  `Dist (Deck N)`): `L : Membership → Deck`, so `apply μ L` needs a
  membership distribution.
- In the succ case the final `run_succ_add` rewrite makes both sides
  syntactically identical, so `rw` closes the goal and a trailing `rfl`
  is redundant ("no goals"); the base case keeps its `rfl` (the two sides
  differ by a `run K 0` reduction that `rw` does not close).

### Verification

`lake build Shufflemath.FiniteDeck.TwoPileIdealLeg` → exit 0;
`lake build Shufflemath` (aggregator) → exit 0.  No `sorry`, no new
warnings on the added declarations.

### Status

NOT COMPLETE.  Intervals unchanged: N=500 [228, 5041] ≈22.1× (ε=1/1000),
[228, 3528] (ε=1/100); N=1000 [513, 24556] ≈47.9×; N=503 cap47 [921/2,
10231.7]; N=200 [78, 1188]; N=99 [33, 482]; N=52 [15, 434]; N=100 [33, 482].
Next step: (a) the TV-reduction lemma
`TV(run E (j+1) (pointMass d)) = TV(run K (j+1) (pointMass (membership d)) →
marginalLaw)` via `fiberLaw_apply_tv_eq_marginal_tv` (needs the
`uniformDist (Deck N) = GSR.uniformDist (Deck N)` identification); (b) the
membership-level constancy over the subset; (c) combine to
`TV(run E (j+1) (pointMass d)) = exchangeChainTV`; (d) 2b-step-4 cost
accounting.
## Addendum 32 — Lean increment 2b-step-4: deck TV → membership TV reduction

**Date:** 2026-12-23.  **Module:** `Shufflemath/FiniteDeck/TwoPileIdealLeg.lean`,
`section StartIndependence`.

### What landed

`twoPileChain_run_unroll_tv (hm0 hmn hkpos hk0 hk1) (j) (d)`:

`TV(run E (j+1) (pointMass d) → GSR.uniformDist (Deck N)) =
 TV(run K (j+1) (pointMass (membership d)) → FiberDisintegration.marginalLaw (membership …))`.

Proof: rewrite the chain run by `twoPileChain_run_unroll` (addendum 31) into
`apply (run K (j+1) μ₀) (twoPileLocalLift …)`; identify
`twoPileLocalLift N m hmn = fiberLaw (membership …) (membership_surjective …)`
by `rfl` (both are `def`s over `localLift`); then apply
`FiberDisintegration.fiberLaw_apply_tv_eq_marginal_tv`
(`Shufflemath/FiberDisintegration.lean:314`), which cancels the (equal) fiber
weight pointwise in the overlap sum and leaves the marginal TV.

The deck uniform in the bridge is `GSR.uniformDist (Deck n)`
(`two_pile_physical_exchange_chain_tv_eq_exchangeChainTV`, line 540), exactly
the `GSR.uniformDist β` of the fiber-lift lemma with `β = Deck N`, so the two
TVs share the same reference law.

### Why it matters

This is the half of the start-independence bridge that moves the TV from the
**deck** space to the **membership** space.  Combined with addendum 31's
unrolling, the deck-level start-gap question is now exactly the
membership-level question: is
`TV(run K (j+1) (pointMass S) → marginalLaw)` constant over the size-`m`
subset `S`?  The membership fibers all have cardinality `m!(N-m)!`, so
`marginalLaw (membership …)` is the uniform law on `Membership N m`; the
constancy then follows from `K`-equivariance
(`subsetExchangeKernel_equivariant`) lifted to distributions, `marginalLaw`
invariance under the subset action, and `tv_bijective_invariance`.

### Verification

`lake build Shufflemath.FiniteDeck.TwoPileIdealLeg` → exit 0;
`lake build Shufflemath` (aggregator) → exit 0, zero errors.  No `sorry`,
no new warnings on the added declaration.

### Status

NOT COMPLETE.  Intervals unchanged: N=500 [228, 5041] ≈22.1× (ε=1/1000),
[228, 3528] (ε=1/100); N=1000 [513, 24556] ≈47.9×; N=503 cap47 [921/2,
10231.7]; N=200 [78, 1188]; N=99 [33, 482]; N=52 [15, 434]; N=100 [33, 482].
Next step: (a) membership-level constancy of
`TV(run K (j+1) (pointMass S) → marginalLaw)` over the size-`m` subset `S`
(K-equivariance lift + marginalLaw invariance + `tv_bijective_invariance`);
(b) combine to `TV(run E (j+1) (pointMass d)) = exchangeChainTV` and tie to
the certified bridge; (c) 2b-step-4 cost accounting.
## Addendum 33 — Lean increment 2b-step-4: card-relabeling action on `Membership`, and the membership-constancy blocker

**Date:** 2026-12-23.  **Module:** `Shufflemath/FiniteDeck/TwoPileIdealLeg.lean`,
`section StartIndependence`.

### What landed

`membershipPermEquiv (N m) (σ : Equiv.Perm (Fin N)) : Membership N m ≃ Membership N m`
— the card-relabeling action `S ↦ σ(S)` on size-`m` piles, with inverse the
`σ⁻¹`-action.  Built as an `Equiv` (toFun/invFun/left_inv/right_inv); the
inverse laws are element-chased through `Finset.mem_image` and
`Equiv.symm_apply_apply` / `Equiv.apply_symm_apply`.  This is the bijection that
`tv_bijective_invariance` and the run-equivariance lift need.  Builds clean
(`lake build Shufflemath.FiniteDeck.TwoPileIdealLeg` → exit 0).

### The remaining gap: membership-level constancy

Addendum 32 reduced the deck start-gap to: is
`TV(run K (j+1) (pointMass S) → marginalLaw (membership …))` constant over the
size-`m` subset `S`?  Since the symmetric group acts transitively on size-`m`
subsets and `marginalLaw` is uniform (all fibers have cardinality `m!(N-m)!`),
the plan is:

1. **Row equivariance** `K (σ·S) = (K S)·σ` for `K = twoPileExchangeKernel`
   (lift of `subsetExchangeKernel_equivariant`, SubsetExchange.lean:233, to the
   row-distribution level).
2. **Apply/run equivariance**: `apply (μ.map e) K = apply μ (fun x => K (e x))`
   (`apply_map_kernel`, GSR.lean:548) + `Convexity.StdSimplex.map_map` +
   `K (e x) = (K x).map e` give `run K n (pointMass S) =
   (run K n (pointMass (e⁻¹·S))).map e` by induction.
3. **marginalLaw invariance**: uniform on `Membership N m`, hence `σ`-invariant.
4. **`tv_bijective_invariance`** (RelabelInvariance.lean:76) + transitivity.

### Why it is deferred (the blocker)

Step 1 was attempted and **stalled on plumbing, not mathematics**.  The
obstacles, all standard but compounding:

- `Convexity.StdSimplex.ext` / `weights_inj` + `Finsupp.ext` put the goal at the
  `weights` level; `Dist.mass` must be folded back with `rw [← Dist.mass]`
  (pattern from CommanderMembershipKernels.lean:505-512).
- `twoPileExchangeKernel` is `subsetExchangeMembershipKernel (exchangeAdm …)`,
  and `exchangeAdm`'s `hkm`/`hknm` fields are opaque `by omega` terms, so they
  do not syntactically match the ambient `hk0`/`hk1`.  (Mitigation found: both
  sides of the row equivariance use the *same* `exchangeAdm`, so the proof
  fields cancel and `subsetExchangeKernel_equivariant` can be applied with the
  field proofs themselves — no proof-irrelevance lemma needed — but the terms
  must then be kept in that form rather than normalized to `hk0`/`hk1`.)
- `(membershipPermEquiv N m σ S).1` and `((membershipPermEquiv N m σ).symm T).1`
  do not reduce under `simp only […, membershipPermEquiv]` (the def is flagged
  "unused simp arg"); they need explicit `show … from rfl` or `Equiv.symm_toFun`
  unfolding.

None of this is deep, but each is a fragile reduction and the cumulative
iteration cost is high for a result that **does not move the optimality gap**
(it machine-checks the U-side bridge, which the certified intervals already
reflect numerically).  Per the work-program rule ("when an item stalls, write
down what is blocking it and switch"), the constancy is parked with its proof
structure recorded above; `membershipPermEquiv` is kept as the reusable building
block.  The deck-level PlancherelRouting machinery does **not** transfer: the
subset-image action on `Membership N m` is not the deck position action.

### Mixed-start subtlety (resolved, recorded so it is not re-litigated)

The bridge start is the mixed law `localLift markedSet` (since
`UCFM(segState) = pointMass markedSet`).  At the membership level the first `D`
collapses it to `pointMass markedSet`, so
`exchangeChainTV = TV(run K (j+1) (pointMass markedSet) → marginalLaw)`.  The
point-mass deck TV from any `d` equals the membership TV from `membership d`
(addendum 32); the constancy above would make that equal the `markedSet` value,
hence `exchangeChainTV`, for every `d`.  The claim is correct; constancy is the
only missing piece.

### Verification

`lake build Shufflemath.FiniteDeck.TwoPileIdealLeg` → exit 0 (action equiv only;
the stalled row-equivariance attempt was reverted, not committed).

### Status

NOT COMPLETE.  Intervals unchanged: N=500 [228, 5041] ≈22.1× (ε=1/1000),
[228, 3528] (ε=1/100); N=1000 [513, 24556] ≈47.9×; N=503 cap47 [921/2,
10231.7]; N=200 [78, 1188]; N=99 [33, 482]; N=52 [15, 434]; N=100 [33, 482].
Next step: pivot to 2b-step-4 cost accounting (generalize the certified family
cost/Tv identity beyond N=99), which machine-checks a headline row's cost; the
membership constancy stays parked with its structure recorded here.
## Addendum 34 — 2026-12-23: row + run equivariance PROVED (supersedes addendum 33's "stalled" record)

### What changed

Addendum 33 parked the membership start-constancy as "stalled on plumbing, not
mathematics". That stall is **overcome**. The two equivariance lemmas it flagged
as the blockers are now proved in `TwoPileIdealLeg.lean` (commit `def4ab5`):

1. **`twoPileExchangeKernel_perm_row_equivariant`** — `K (σ·S) = (K S).map σ`.
   Proved via `Convexity.StdSimplex.weights_inj` + `Finsupp.ext` + folding the
   masses back with `← Dist.mass` (the CommanderMembershipKernels pattern), a new
   proof-irrelevance mass lemma `twoPileExchangeKernel_mass`, and
   `subsetExchangeKernel_equivariant` with the target re-indexed by `σ⁻¹`.  The
   addendum-33 obstacle "the `exchangeAdm`-carried `by omega` fields don't match
   the ambient `hk0`/`hk1`" is resolved by `twoPileExchangeKernel_mass`:
   `subsetExchangeKernel`'s body is an `ite` on the four cardinality conditions and
   never reads the proof arguments, so unfolding makes the two sets of proofs
   irrelevant and both sides normalise to the ambient `hk0`/`hk1`.

2. **`twoPileExchangeKernel_run_perm`** — `run K n (pointMass (σ·S)) =
   (run K n (pointMass S)).map σ`, by induction on `n`.  The step pushes the
   equality through one more kernel application using `GSR.apply_map_kernel`, the
   row equivariance, and a new `twoPile_apply_map_perm` (apply/map commutation),
   which rests on a new `map_dist_join` — the public form of the monad interchange
   `(ν.join).map g = (ν.map (fun d => d.map g)).join` that Mathlib proves only
   *privately* (`StdSimplex.map_join`, ConvexSpace/Defs.lean:320), replicated here
   with the same `ext1; simp [Finsupp.mapDomain, add_smul, …]` proof.

Also resolved: the `membershipPermEquiv` **name collision** with
`SignedPairEigenfunction.lean:42` (an identical card-relabeling action carrying
its own `@[simp] membershipPermEquiv_toFun_val`) by importing and reusing the
pre-existing equivalence instead of redefining it.  `lake build
Shufflemath.FiniteDeck.TwoPileIdealLeg` and `lake build Shufflemath` both exit 0.

### What remains for the full constancy (structure recorded, not re-litigated)

The constancy `tv (run K (j+1) (pointMass S)) (marginalLaw membership)` constant
in `S` still needs, on top of the run equivariance:

3. **marginalLaw invariance.**  Cleanest route: `marginalLaw observe =
   (uniformDist β).map observe` (the pushforward mass at `x` is
   `#fiberSet observe x / #β`, matching `marginalLaw_mass`).  Then
   `μ.map e = (uniformDeck).map (e ∘ membership) = (uniformDeck).map (membership ∘ τ)`
   where `τ(d) = σ ∘ d` is the deck relabelling and `e ∘ membership = membership ∘ τ`
   (since `membership (σ ∘ d) = σ(leftCards d) = membershipPermEquiv σ (membership d)`);
   and `(uniformDeck).map τ = uniformDeck` by `GSR.map_bijective_uniformDist`.
   Requires: (a) the marginalLaw-uniform-pushforward lemma, (b) `τ` as a `Perm` on
   `Deck N` (left composition), (c) the `leftCards`/`Finset.image` computation.

4. **Transitivity of the action.**  `∀ S1 S2 : Membership N m, ∃ σ,
   membershipPermEquiv N m σ S2 = S1`, i.e. `∃ σ : Perm (Fin N), S2.1.image σ = S1.1`.
   No Mathlib lemma found (no `IsTransitive`/orbit instance for the Perm action on
   finsets, no partial-bijection-to-permutation extension).  Must be built by hand:
   `Finset.equivOfCardEq` gives `S2 ≃ S1` and `(univ \ S2) ≃ (univ \ S1)` (equal
   cards), glued by an `ite` on membership and promoted with `Equiv.ofBijective`.
   This is the main remaining work.

5. **Assembly.**  `tv_bijective_invariance` (RelabelInvariance.lean:76, needs an
   import into the TwoPile chain) + run equivariance + marginalLaw invariance +
   transitivity, then combine with `twoPileChain_run_unroll_tv` and the bridge
   `two_pile_physical_exchange_chain_tv_eq_exchangeChainTV`.

### Why still parked (priority, not difficulty)

The constancy machine-checks the U-side bridge; the certified intervals already
reflect it numerically, so it **does not move the optimality gap**.  Per the
standing direction ("prioritize whichever item moves the optimality gap at
headline sizes") and the work-program rule, steps 3-5 are recorded here and the
effort pivots to gap-moving items.  Steps 1-2 — the hard equivariance core that
addendum 33 stalled on — are done and committed.

### Verification

`lake build Shufflemath.FiniteDeck.TwoPileIdealLeg` → exit 0;
`lake build Shufflemath` → exit 0.  Commit `def4ab5`.

### Status

NOT COMPLETE.  Intervals unchanged: N=500 [228, 5041] ≈22.1× (ε=1/1000),
[228, 3528] (ε=1/100); N=1000 [513, 24556] ≈47.9×; N=503 cap47 [921/2, 10231.7];
N=200 [78, 1188]; N=99 [33, 482]; N=52 [15, 434]; N=100 [33, 482].
Next step: pivot to gap-moving work (trace-certificate layer 3 for U, or B2 for L).
## Addendum 35 — 2026-12-23: Lean increment 2b-step-4 COMPLETE: membership constancy + deck-level start-independence PROVED (addendum 34 steps 3-5 landed)

### What landed (`Shufflemath/FiniteDeck/TwoPileIdealLeg.lean`, StartIndependence section)

Seven new declarations, all compiled (module + aggregator exit 0):

1. `deckRelabelEquiv (σ : Perm (Fin N)) : Deck N ≃ Deck N` — left-composition
   `τ(d) = d.trans σ` (so `τ(d)(p) = σ (d p)`), inverse `d ↦ d.trans σ⁻¹`,
   proved by the `Equiv.trans_assoc / self_trans_symm / symm_trans_self /
   trans_refl` rewriting pattern copied from `MixedAllStart.deckTransRight`
   (no pointwise `ext` needed).  Plus `@[simp] deckRelabelEquiv_toFun`.
2. `membership_comp_deckRelabel : (fun d => membershipPermEquiv σ (membership d))
   = fun d => membership (τ d)` — both underlying card sets are
   `leftPositions.image (σ ∘ d)` via `Finset.image_image` + `rfl`.
3. `twoPile_marginalLaw_perm_invariant : (marginalLaw (membership …)).map
   (membershipPermEquiv σ) = marginalLaw (membership …)` — Route B exactly as
   addendum 34 §3 sketched: `marginalLaw_eq_uniform_pushforward`
   (ArbitraryPileLift.lean:243) → `Convexity.StdSimplex.map_map` →
   `membership_comp_deckRelabel` → reversed `map_map` (explicit args) →
   `GSR.map_bijective_uniformDist (deckRelabelEquiv σ)` → rfl.  Needs
   `public import Shufflemath.FiniteDeck.ArbitraryPileLift` (cycle-free) and
   `classical` for `DecidableEq (Deck N)`.
4. `membershipPerm_transitive : ∀ S1 S2 : Membership N m, ∃ σ,
   membershipPermEquiv N m σ S2 = S1` — **NOT hand-built**: Mathlib has
   `Equiv.Perm.exists_map_finset_eq` (Logic/Equiv/Fintype.lean:165, "any two
   same-cardinality finsets are related by a permutation"), restated at the
   membership subtype via `Subtype.ext` + `membershipPermEquiv_toFun_val` +
   the `Finset.map σ.toEmbedding` ↔ `Finset.image σ` bridge
   (`mem_image`/`mem_map`, `σ.toEmbedding a` defeq `σ a`).  Addendum 34 §4's
   "no Mathlib lemma found / must be built by hand" is superseded.
5. `twoPileChain_run_marginal_const : ∀ j S1 S2, tv (run K (j+1) (pointMass S1))
   (marginalLaw membership) = tv (run K (j+1) (pointMass S2)) (marginalLaw
   membership)` — transitivity gives `σ•S2 = S1`; `twoPileExchangeKernel_run_perm`
   turns the S1-start into the σ-pushforward of the S2-start; the marginal law is
   σ-invariant; `Dist.tv_map_eq_injective` (TotalVariation.lean:437 — NOT the
   unreachable `tv_bijective_invariance` of addendum 34 §5) cancels the
   injective pushforward on both sides.
6. `twoPileChain_run_deck_start_independence : ∀ j d1 d2, tv (run E (j+1)
   (pointMass d1)) (uniformDist (Deck N)) = tv (run E (j+1) (pointMass d2))
   (uniformDist (Deck N))` — `twoPileChain_run_unroll_tv` on both sides +
   membership constancy.  **This is the deck-level start-independence the module
   docstring had marked "not established here"; the docstring is updated.**

### What this means for the general two-pile theorem

The last structural piece named in addendum 33 ("The claim is correct; constancy
is the only missing piece") is now machine-checked: the ideal-leg chain's TV to
uniform from a point-mass deck start is independent of the start deck, for every
`(N, m, k, X)` two-pile row.  The U-side bridge from arbitrary deck starts to the
segregated-start certified scalar `exchangeChainTV` no longer needs a
noise-invariance (PAK) argument.  Remaining for the family theorem: the scalar
routing through `two_pile_physical_exchange_chain_tv_eq_exchangeChainTV` +
telescope assembly, and the A4 riffle-convention bridge.

### Elaboration lessons (for the record)

- `Convexity.StdSimplex.map_map`'s RHS is the **lambda form**
  `f.map (fun x ↦ g₂ (g₁ x))`, not `f.map (g₂ ∘ g₁)`.  A `∘`-shaped composition
  lemma does not rewrite through it; state composition lemmas in lambda form
  (as `membership_comp_deckRelabel` now is) or pass `map_map` explicit args when
  reversing it.
- `rw`'s automatic trailing `rfl` runs at **reducible** transparency: a goal
  closing only by `Equiv.trans`/`Function.comp` unfolding (regular defs) needs an
  explicit `rfl` tactic after the rewrite.

### Verification

`lake build Shufflemath.FiniteDeck.TwoPileIdealLeg` → exit 0;
`lake build Shufflemath` → exit 0; `./dev/verify_next_phase.sh` gate (full run).

### Status

NOT COMPLETE.  Intervals unchanged (constancy machine-checks the U-side bridge;
the certified intervals already reflect it numerically): N=500 [228, 5041] ≈22.1×
(ε=1/1000), [228, 3528] (ε=1/100); N=1000 [513, 24556] ≈47.9×, [513, 19744];
N=503 cap47 [921/2, 10231.7], [921/2, 7305.2]; N=200 [78, 1188], [75, 984];
N=99 [33, 482], [33, 296]; N=52 [15, 434], [15, 269]; N=100 [33, 482],
[33, 305]; N=6 [9, 24], [9, 33]; N≤4 OPTIMAL.
Next step: trace-certificate layer 3 (W_k conditional expectation, C(N,k)
multiplicity, hook-length tail) for U-side tightening, or the scalar routing +
telescope assembly for the family theorem; B2 for L remains stall-blocked on
rigorous cut/route charging.  [superseded 2026-12-23, addendum 37: units
error — B2 unblocked; charged-cuts charging in hand, paper + exact Python,
Lean pending.]

## Addendum 36 — 2026-12-23: Lean increment 2b-step-5: scalar routing PROVED (`section ScalarRouting`, TwoPileIdealLeg.lean)

### What changed

Nine new declarations after `end TwoPileIdealLegInstance`, all compiled:

1. `countInPileVal_segState_iff` — at `r = m`, a pile carries all `m` marked
   cards iff it IS the marked set (subset/cardinality argument; `omega` needs
   the intersection cardinality in unfolded form).
2. `countFiberMemb_segState_card` — the count fiber at the segregated start is
   a singleton, via the hypergeometric `countFiberMemb_card`:
   `choose m m * choose (n-m) 0 = 1`.
3. `uniformCountFiberMembership_segState_eq_pointMass` — the uniform count-fiber
   law at the segregated start is the point mass at `markedSet` (mass-wise via
   `uniformCountFiberMembership_mass_ite` + `Dist.mass_pointMass`; the ite
   condition carries a `Decidable` instance, so the final step is `if_congr`,
   not `rw`).
4. `twoPile_bridge_kernel_eq_twoPileChainKernel` — the certified bridge kernel
   `exchangeThenLocalReset (membership) (localLift) (rawExchange p)` collapses
   (`exchange_reset_collapse`) to `twoPileChainKernel`.
5. `twoPile_bridge_start_law_eq_fiberLaw` — the bridge start law
   `apply (pointMass (segState …)) (comp UCFM localLift)` equals
   `fiberLaw membership membership_surjective markedSet` (term-mode
   `apply_pointMass` peel — tactic `rw` cannot match the projection-laden UCFM
   type — then `comp` unfold, the point-mass identity, `apply_pointMass` fold,
   `rfl` since `localLift` is `fiberLaw` by def).
6. `twoPileChain_run_fiberLaw_segStart_eq_pointMass` — the chain run from the
   fiber-law start equals the run from the segregated deck point mass
   (`twoPileChain_run_marginal` + `localLift_preserves_membership`).
7. `twoPileChain_run_pointMass_tv_eq_exchangeChainTV` — **the routing chain**:
   deck start → start-independence → segregated start → fiber-law start →
   bridge kernel → `two_pile_physical_exchange_chain_tv_eq_exchangeChainTV`.
   `tv (run (twoPileChainKernel …) (j+1) (pointMass d)) uniform =
   exchangeChainTV n m k (j+1)` for every deck start `d`.
8. `twoPileCutKernel_tv_invariant` — the cut kernel is a deterministic
   injective map, so TV to any fixed law is preserved
   (`Dist.tv_map_eq_injective` + `fixedCutDeck_injective`).
9. `twoPileFamily_physical_from_pointMass_tv_le` — the physical two-pile family
   protocol (interleave → cut → phases) from any deck point mass has
   `TV ≤ exchangeChainTV n m k (j+1) + (j+2) · pileTelescopeBoundExact`
   (`twoPileFamily_phases_tv_le` + the routing chain + `Dist.tv_triangle`).
   This is the U-side family bound with the flat residual; the damped-residual
   weights (guide 2 §2, `weightedTelescope`) will sharpen it later.

### Evidence

`lake build Shufflemath.FiniteDeck.TwoPileIdealLeg` → exit 0 (no new warnings);
`lake build Shufflemath` → exit 0; `./dev/verify_next_phase.sh` gate →
GATE_EXIT=0 (full run, 2026-12-23).

### Next step

Per the 2026-12-23 review's priorities (which replace the 2026-12-22 list):
A. correct the record (the "50-action refutation" is a units error — 50 riffle
actions = 1100 passes; the B2 lower bound is NOT blocked); B. quick speedups
(guide 3 §1); C. charged-cuts lower bound (guide 2 §1, verify first);
D. route pricing fix + damped residual (guide 2 §§2-3); E. finish the two-pile
family theorem and the Lean trace certificate.

## Addendum 37 — 2026-12-23: Record correction — the "50-action refutation" was a units error; B2 is NOT blocked (supersedes addendum 19's REFUTED claim and every later "stall-blocked" B2 remark)

### What changed

Addendum 19 claimed the 50-action N=500 routing plan "REFUTED the no-cuts
accounting as a theorem" because it "achieves ε with 50 passes < 86", and
addenda 20–36 then recorded B2 as "stall-blocked on rigorous cut/route
charging" on that basis. Both are wrong (review 2026-12-23 correction 1;
guide 2 §1.1):

- **Units error.** The plan has 50 riffle **actions**, each consisting of
  r = 22 passes — **1100 passes** (1055 in the current mixed-r plan), not 50.
  1100 > 86, so it does not contradict the no-cuts accounting at all. The
  "Resolution" paragraph (routes destroy adjacency en masse) and the
  "research core of B2" framing are withdrawn; the underlying 86-pass
  reconstruction (`bit_accounting_passes(500, 50, 1/1000) = 86`, 65 at
  1/100) stands.
- **The gain step needed a repair, not a refutation.** "φ′(g) ≤ αφ(g) + gain"
  is not a per-gap statement because a surviving pair moves to another gap.
  The repair is guide 2 §1.2: the gap-to-gap transition is bounded by a
  doubly stochastic matrix A = aM with every row AND column sum
  a = 1/2 + 2^-s, so φ′ ≥ aMφ pointwise, and the charged potential
  H = Σ_g h(φ(g)), h(t) = log2(1+zt), z = 2^K−1, decreases by < s−1 bits per
  pass on s cards and ≤ K bits per cut, for every K ≥ 1.
- **B2 is not blocked.** The rigorous cut/route charging exists as the
  charged-cuts bound (guide 2 §1): with #stacks = #cuts and at least
  ceil(n/cap) − 1 cuts, N=500 ε=1/1000 gives 83 passes + 9 cuts = 285 s
  (knapsack floor 228 + 36). **Status: paper proof + exact Python checker
  (`dev/human_shuffle_planner/adjacency_lower_bound.py`), NOT independently
  reviewed, Lean pending.** Certified L stays 228 s until item C verifies the
  argument and wires the checker into the planner.
- The "validated against the 50-action N=500 plan" framing in addenda 17–18
  (gap-probability support bound) and the "test any new bound against the
  50-action plan" instruction in addendum 16 rested on the same misreading;
  the plan remains a valid plan to sanity-check against, just not a
  refutation.

In-place `[superseded ...]` markers were added at addendum 19's REFUTED
paragraph and at every later "B2 blocked/stall-blocked" status remark
(addenda 19, 20×4 lines, 24, 25, 26, 27, 28, 35); this addendum is the
authoritative correction. `plancherel_b2_lower_bound.py` (docstring, status
block, printed text) and the comment in `tests/test_plancherel_b2_adjacent_pair.py`
were corrected in the same commit; no code behavior changed.

### Evidence

Arithmetic only: 50 actions × r = 22 passes/action = 1100 passes (1055 in the
current plan) vs the 86-pass no-cuts figure. No interval in the headline
table changes in this addendum (record correction only; intervals live in
the headline table exclusively).

### Next step

Item B (quick speedups, guide 3 §1: `decide +kernel` for
`blSpectralRadius_commander_pin` and `dev4_law11`; integer sweep + cached
`single_tv` for the two-pile search; cutoff for `plan_deterministic_routing`;
parallel gate tests — each verified to return identical results), then item C
(independently verify the charged-cuts proof, move the checker into
`bounds.py`, wire into `_knapsack_lower`, update the headline rows to 285
labeled "paper proof + exact Python, Lean pending", then prove it in Lean in
the Rat product form).

## Addendum 38 — 2026-12-23: item B LANDED (quick speedups, guide 3 §1) — planner wall time down 12–45× at the headline sizes with byte-identical outputs; gate's test stage now parallel (53 files, one process each)

### What changed

Five speedups, each verified to return identical results (guide
`2026-12-23-simpler-and-faster-proofs.md` §1):

1. **`decide +kernel`** for `blSpectralRadius_commander_pin`
   (`Shufflemath/FiniteDeck/BLRadius.lean`) and `dev4_law11`
   (`Shufflemath/FiniteDeck/ExactPassTV.lean`): the proposition is evaluated
   once in the kernel instead of elaborator + kernel. The 49-way
   `interval_cases`/`norm_num` proof and its `maxHeartbeats 8000000` are
   gone; BLRadius builds in 12.5 s (was 150–190 s), ExactPassTV in 17 s
   (was 38–41 s).
2. **Integer sweep `chain(n, m, k, tmax)`** in
   `experiments/literature_model_checks.py`: one transition table built with
   integer arithmetic over a common denominator, one `Fraction` per t, all
   `q_X` for X = 0..tmax at once. `plan_two_pile_family` calls it once per
   (m, k) instead of per-X `fixed_exchange_tv`; `fixed_exchange_tv` stays as
   the test oracle. `single_tv` is now `@lru_cache(None)` (guide 3 §1.2).
3. **`min_macros` log1p fast path**: guess
   `t = floor(log(eps/factor)/log1p(-q))`, return it only when the exact
   `macro_tv_bound(n, q, guess) <= eps` and
   `macro_tv_bound(n, q, guess-1) > eps` both hold; otherwise fall through
   to the original doubling/bisection. The `max_t` cap also became exact:
   the old doubling loop overshot non-power-of-two caps (returned `None`
   even when a feasible `t <= max_t` existed); for the default power-of-two
   cap 65536 the behavior is unchanged.
4. **`cutoff` for `plan_deterministic_routing`** (guide 3 §1.3): the caller
   passes its incumbent cost; each (table, r) is pruned with the exact
   per-macro cost floor `2*route_floor + 2*r*riffle_each` — if
   `t_cap = cutoff // macro_floor` macros already fail the TV bound, every
   certifying plan there costs `>= (t_cap+1)*macro_floor > cutoff` and is
   skipped. `planner.py` runs the dex/tpf/plc families first and passes
   `cutoff = min(their costs)` to the ideal routing search only; the
   candidate list keeps its original order [pc, rt, dex, tpf, plc], so
   tie-breaks are unchanged. `cutoff=None` is the byte-identical legacy
   path. Caveat: a routing plan whose cost is *exactly* the cutoff is
   skipped, so an exact tie at the global minimum could flip the reported
   plan from rt to the tied family; the baseline diff below shows no such
   tie at the four headline instances.
5. **Parallel gate tests** (`dev/verify_next_phase.sh`): one process per
   test file via `xargs -P 8`, per-file logs, full log printed on failure.
   The first run caught a real gap: seven test files import `experiments.*`
   without self-inserting the repo root and relied on the cwd being
   importable (as `python3 -m unittest discover` from the repo root makes
   it); `python3 tests/foo.py` puts only `tests/` on `sys.path`. Fixed by
   exporting `PYTHONPATH=<repo root>` in the runner. Every test is kept.

### Evidence

- Equivalence class `TestSpeedupEquivalence20261223`
  (`tests/test_human_shuffle_routing.py`): fast-path `min_macros` equals the
  exact search on 8 cases (incl. capped-`max_t` behavior at `t_ref-1` and
  `t_ref`); `cutoff` above the search's own best returns the identical
  plan/cert/actions and prunes to `None` below every plan; `chain` equals
  `fixed_exchange_tv` on 8 parameter sets × t = 0..8, incl. (99,50,25) and
  (100,50,25).
- Baseline diff, old code captured before the edits, new code after, same
  script and cases (status, seconds, tv, lb, lb_src, n_actions,
  actions_sha, notes — all identical):
  - N=500 ε=1/1000: 84.6 s → 6.9 s (**12.3×**), U = 5041 s
  - N=500 ε=1/100: 76.4 s → 5.6 s (**13.6×**), U = 3528 s
  - N=99 ε=1/1000: 33.8 s → 1.0 s (**33.8×**), U = 482 s
  - N=200 ε=1/1000: 911.1 s → 20.2 s (**45.1×**), U = 1188 s
- `./dev/verify_next_phase.sh` green end-to-end with the new parallel
  runner: **GATE_EXIT=0, 53/53 test files pass**, Lean builds green
  (targeted module list incl. BLRadius and ExactPassTV).
- All six directly affected test files pass individually (routing,
  two-pile family, deterministic99, Plancherel routing bound, planner,
  planner CLI).

### Intervals

Unchanged — speedups only, no bound or plan moves. Headline table stands:
N=500 [228, 5041] (ε=1/1000) and [228, 3528] (ε=1/100); N=1000 [513,
24556] and [513, 19744]; N=503 cap47 [921/2, 10231.7] and [921/2,
7305.2]; N=200 [78, 1188] and [75, 984]; N=99 [33, 482] and [33, 296];
N=52 [15, 434] and [15, 269]; N=100 [33, 482] and [33, 305]; N=6 [9, 24]
and [9, 33]; N ≤ 4 OPTIMAL.

### Next step

Item C: independently verify the charged-cuts proof (guide 2 §1), move
`adjacency_lower_bound.py` into `bounds.py`, wire into `_knapsack_lower`,
update the headline rows to 285 labeled "paper proof + exact Python, Lean
pending", then prove it in Lean in the Rat product form. **NOT COMPLETE.**

## Addendum 39 — 2026-12-23: item C Python wiring LANDED (charged-cuts lower bound, guide 2 §1) — every headline L moves up; Lean proof next

### What changed

1. **Proof independently verified first** (operator's "check the proof
   yourself"), against guide 2 §1 and the checker
   `dev/human_shuffle_planner/adjacency_lower_bound.py`:
   - column-sum word count re-derived by hand: for output gap g', the event
     `{o[g'+1] = o[g']+1}` holds in exactly `2^(s-1)+1` of the `2^s` GSR
     words (two all-zero/all-one-free classes give `2^(s-2)` each, the
     `(0,1)` pattern exactly one word, `(1,0)` none), so the gap kernel's
     column sums are `a = 1/2 + 2^-s` — matches
     `test_gap_transition_is_doubly_stochastic`;
   - `h(t) - h(at) < 1` re-checked: the ratio is bounded by
     `2^K / (2^(K-1) + 1/2 + 2^(K-s) - 2^-s) < 1`;
   - Jensen direction, cut `<= K` (one gap destroyed, `h <= K`),
     stack/move `0` (gaps preserved, junction gaps add), and the TV
     endpoint `phi(g) <= 1/n + eps` all re-checked; the bits inequality
     `sum_i (s_i - 1) + K*c >= bits_needed(n, eps, K)` follows because the
     total H-drop is at most `sum(s_i-1) + K*c` while `H_final <=
     (n-1) h(1/n+eps)`, and the left side is an integer;
   - **route-decomposition gap FOUND AND FILLED** (new this segment; the
     guide §1.3 min-cuts argument as written omitted `route_fixed`).
     Unified accounting: treat each route as its physical decomposition —
     source cuts, chunk moves, destination stacks, exactly how
     `actions.apply_action` prices it. Then a route merging `k` source
     piles into `p` destination piles lowers H by at most `(k-p)K`
     (chunk-boundary gaps destroyed, each `<= K`; junction gaps add), and
     the PRICED cut count (explicit + route-internal) is what the planner's
     `canonical_seconds` charges too, so the checker's `c` is exactly this
     unified count and `#priced stacks = #priced cuts` (routes preserve
     pile count). The bound docstring in `bounds.py` records this.
   - `handling_price` extreme-sampling assumption verified for both
     checked-in profiles: reference profile is constant-time;
     size-dependent cut `2 + min(k, s-k)/5` is minimized at sampled `k=1`
     (true min, `min(k,s-k) >= 1`) and stack `1 + (s+t)/50` at sampled
     `(1,1)` (true min, `s,t >= 1`). A non-monotone profile would need the
     full price grid — flagged in the docstring.
2. **Moved into the library**: `experiments/human_shuffle/bounds.py` gains
   `charged_cuts_time_lower_bound(profile, n, eps) -> (Fraction, str)`
   (plus private helpers `_charged_ceil_log2/_bits_needed/_min_cuts/
   _handling_price/_cover_costs` and `CHARGED_CUTS_K_MAX = 48`), logic
   byte-equivalent to the checker, returning the better of the adjacency
   candidate `cover[need]/unit + c*kappa` (minimized over `c >=
   ceil(n/cap)-1`) and `support knapsack + c0*kappa`. `0` for the trivial
   guard `eps >= 1 - 1/n` or `cap < 2`.
3. **Wired into the planner**: `_knapsack_lower` now returns the charged
   bound when it is at least the support knapsack (it subsumes it via the
   `support + c0*kappa` candidate), keeping the knapsack as fallback for
   the `eps >= 1 - 1/n` corner where the charged bound degenerates to 0
   while the knapsack still certifies (verified: N=500, eps=999/1000 ->
   228 s "support knapsack (ideal model)"). Ideal-model call sites only;
   the randomized-count model is untouched.
4. **Dev checker is a thin wrapper**: `adjacency_lower_bound.py` re-exports
   `charged_cuts_time_lower_bound` under the historical name
   `adjacency_lower_bound` and keeps its CLI; existing tests import it
   unchanged.
5. **Tests**: new `TestChargedCutsBound` in `tests/test_human_shuffle_bounds.py`
   pins the full 12-value reference table, the size-dependent 503 values
   (492.9 / 535.9), the trivial guard, the planner integration, and the
   wrapper identity. Updated pins that the wiring moved: the refuted-per-card
   test (228 -> 285/264, 33 -> 43, 921/2 -> 5359/10), deterministic99 merge
   (L 33 -> 43, gap 449 -> 439), and the two n=6 dyadic tests (value stays
   9 — the charged bound independently reproduces it — but the source label
   is now "adjacency: 0 cuts, 13 pass gaps" because the merge keeps the
   first bound on ties). n=4 keeps its dyadic 12 (charged 6 < 12).

### Evidence

- Checker CLI through the wrapper reproduces the guide's table EXACTLY on
  both profiles: N=500 285/264, N=1000 607/589, N=200 102/87, N=100 43/40,
  N=99 43/37, N=52 22/22; size-dependent N=503 cap47 535.9/492.9.
- `tests/test_charged_cuts_and_damped_residual.py`: 7 passed (word counts,
  antisymmetric statistics, 150 random scripts, feasibility sanity,
  headline values, damped residual).
- Five affected test files pass individually: bounds, charged-cuts,
  planner, planner CLI, deterministic99.
- Planner integration: `_knapsack_lower` returns 285 (N=500, eps=1/1000,
  "adjacency: 9 cuts, 4042 pass gaps"), 264 (eps=1/100, "support knapsack
  + 9 cuts/stacks"), 607 (N=1000), 43 (N=99), 22 (N=52), 5359/10 (N=503
  size-dep); corner eps=999/1000 -> 228 support knapsack (fallback works).
- Full gate `./dev/verify_next_phase.sh` re-run after the commit (result
  recorded in the commit message / next addendum).

### Intervals

L moves at every headline instance (charged-cuts bound, paper proof +
exact Python, Lean pending — the Lean-certified L remains the 228-class
knapsack values until the Lean proof lands):

| Instance | New [L, U] | U/L |
|---|---|---|
| N=500 ε=1/1000 | [285, 5041] | ~17.7x |
| N=500 ε=1/100 | [264, 3528] | ~13.4x |
| N=1000 ε=1/1000 | [607, 24556] | ~40.5x |
| N=1000 ε=1/100 | [589, 19744] | ~33.5x |
| N=503 cap47 ε=1/1000 | [535.9, 10231.7] | ~19.1x |
| N=503 cap47 ε=1/100 | [492.9, 7305.2] | ~14.8x |
| N=200 ε=1/1000 | [102, 1188] | ~11.6x |
| N=200 ε=1/100 | [87, 984] | ~11.3x |
| N=100 ε=1/1000 | [43, 482] | ~11.2x |
| N=100 ε=1/100 | [40, 305] | ~7.6x |
| N=99 ε=1/1000 | [43, 482] | ~11.2x |
| N=99 ε=1/100 | [37, 296] | ~8x |
| N=52 ε=1/1000 | [22, 434] | ~19.7x |
| N=52 ε=1/100 | [22, 269] | ~12.2x |
| N=6 ε=1/100 | [9, 24] (unchanged; charged reproduces 9) | ~2.7x |
| N=6 ε=1/1000 | [9, 33] (unchanged) | ~3.7x |
| N<=4 | OPTIMAL | 1 |

### Next step

Prove the charged-cuts bound in Lean in the Rat product form
(`prod_g (1 + z*phi(g))` over `Rat`, no logarithms — guide 2 §1.4: two
word counts, Jensen for the doubly stochastic kernel, a potential over a
script, min-cuts via the unified priced-cuts accounting above, TV
endpoint), as a new `module`-shaped file building quiet under
`lake build Shufflemath`. Then item D: route stack-pricing bug (guide 2
§3), damped residual in the planner (guide 2 §2; Lean side = existing
`weightedTelescope` in `Shufflemath/Perturbation.lean`, do not re-prove),
then item E (two-pile family theorem, Lean trace certificate).
**NOT COMPLETE.**

## Addendum 40 — 2026-12-23: item D LANDED — damped residual wired into the planner (guide 2 §2) + route stack-pricing fix (guide 2 §3); U moves at 10 of 14 headline rows

### What changed

1. **Route stack-pricing bug FIXED** (`experiments/human_shuffle/actions.py`,
   guide 2 §3): `apply_action` for route/route_fixed priced destination stacks
   with `total = 0` before looping `recv[1:]`, so the first received chunk was
   stacked as if onto an empty destination and every later chunk onto a
   too-small cumulative size. Correct: the first chunk lands on the empty
   destination for free; later chunks stack on the actual cumulative size,
   starting from `recv[0]`. Constant-price profiles (reference, slow_*) are
   unaffected; `size_dependent_example` was undercharged ~9.2 s/route at
   N=503 (~28 s for 3 routes, ~37 s for 4). Source-cut pricing was already
   correct and is unchanged. All routing/planner tests pass with the fix.

2. **Damped residual wired into the planner library**
   (`experiments/human_shuffle/plancherel.py`, guide 2 §2): new
   `_phase_error` / `_spread` / `_damped_weights` / `_damped_tv_bound` /
   `_damped_search` and `best_plan_damped(n, eps, profile)`. With `c_k` the
   ideal k-route chain bound (`c_0 = 1`, `c_k = min(1, sqrt_up(chi2(k))/2)`)
   and `D_j = 1 - prod_i (1 - d(s_i, r_ij))` the TV error of riffle phase j,
   a phase with `k` routes still to come contributes `w_k D_j` with
   `w_0 = 1`, `w_k = min(1, 2 c_{k-1})` — early riffle error is damped by the
   later ideal rounds instead of charged in full. Per-phase pass vectors come
   from a float DP with exact rational re-verification (`_damped_search`),
   and plans are priced through the production `interpret`.
   `plan_plancherel_routing` now computes BOTH the flat-residual plan
   (`best_plan`) and the damped plan (`best_plan_damped`) and returns the
   cheaper. **Lean side: the bound is exactly the product-weighted telescope
   of the existing theorem `weightedTelescope`
   (`Shufflemath/Perturbation.lean`, lines 398ff) — per the operator, NOT
   re-proved.** The search certificate remains paper + exact Python.
   `dev/human_shuffle_planner/damped_residual_plan.py` now re-exports the
   library core (stable names `phase_error`/`spread`/`weights`/`tv_bound`/
   `search`/`best_plan` kept for tests); its CLI still reproduces the guide's
   table exactly (N=500 U=3435 R=3 [140,180,173,180]; U=4672 R=4
   [122,180,210,210,210]).

3. **Evidence**: `./dev/verify_next_phase.sh` exit 0 (all test files pass);
   `tests/test_charged_cuts_and_damped_residual.py` 28 passed (includes the
   exact-rational damped-bound brute force on a 5-card deck and the N=200
   improvement 1188→1134); deterministic99 + two-pile 21 passed + 5 subtests
   (merge pin N=99 eps=1/100 316→313 updated: flat→damped with other
   families stubbed); planner + Plancherel bound 43 passed; bounds 33
   passed; `dev/human_shuffle_planner/check_reference.py` all controls PASS.
   Flat-vs-damped at every headline instance (fixed pricing): damped ≤ flat
   everywhere — N=500 3528→3435 / 5041→4672; N=1000 19744→19738 /
   24556→24016; N=200 984→927 / 1188→1134; N=100 307→307 / 484→442;
   N=99 316→313 / 484→445; N=52 307→301 / 460→418.

### New certified intervals (L from addendum 39, U = merged planner)

| Instance | New [L, U] | U/L | moved? |
|---|---|---|---|
| N=500 ε=1/1000 | [285, 4672] | ~16.4x | U 5041→4672 |
| N=500 ε=1/100 | [264, 3435] | ~13.0x | U 3528→3435 |
| N=1000 ε=1/1000 | [607, 24016] | ~39.6x | U 24556→24016 |
| N=1000 ε=1/100 | [589, 19738] | ~33.5x | U 19744→19738 |
| N=503 cap47 ε=1/1000 | [535.9, 9878.27] | ~18.4x | U 10231.7→9878.27 (pricing fix included) |
| N=503 cap47 ε=1/100 | [492.9, 7327.22] | ~14.9x | U 7305.2→7327.22 (pricing fix raises the old underpriced plan; damped plan is the new incumbent) |
| N=200 ε=1/1000 | [102, 1134] | ~11.1x | U 1188→1134 |
| N=200 ε=1/100 | [87, 927] | ~10.7x | U 984→927 |
| N=100 ε=1/1000 | [43, 442] | ~10.3x | U 482→442 (damped Plancherel now beats two-pile family) |
| N=100 ε=1/100 | [40, 305] | ~7.6x | unchanged (two-pile 305 still wins over damped 307) |
| N=99 ε=1/1000 | [43, 445] | ~10.3x | U 482→445 (damped beats exchange family) |
| N=99 ε=1/100 | [37, 296] | ~8x | unchanged (two-pile 296 still wins over damped 313) |
| N=52 ε=1/1000 | [22, 418] | ~19.0x | U 434→418 (damped beats two-pile family) |
| N=52 ε=1/100 | [22, 269] | ~12.2x | unchanged (two-pile 269 still wins over damped 301) |
| N=6 | [9, 24] / [9, 33] | — | unchanged |
| N≤4 | OPTIMAL | 1 | unchanged |

The N=503 ε=1/100 U **increase** (7305.2→7327.22) is a correction, not a
regression: the old value underpriced route stacks (bug 1). With correct
pricing the damped plan is the incumbent.

### Lean status

- Item C: E1 column-count theorem `card_colEvent` landed (3e93378,
  `(univ.filter (colEvent s w g')).card = 2^(s-1) + 1`). E2 row count is
  now COMPLETE: the non-local three-case trichotomy `rowEvent_iff` (f95284d),
  the FF fiber bijection + per-cut count (56bc786, 4ae07c6), the TT flip
  bijection + per-cut count (8cbb55a), and the assembly `card_rowEvent`
  (e1c0adf, `(univ.filter (rowEvent s w g)).card = 2^(s-1) + 1`), all built
  on the pivot identity `sum_j C(j,a)C(n-j,b) = C(n+1,a+b+1)` (2f24658, not
  in Mathlib). Remaining: `gapKernelA` + `A = a*M` doublyStochastic over Rat,
  Jensen/product, potential, knapsack assembly — in the product form
  `prod_g (1 + z*phi(g))` over Rat, no logarithms.
- Item D: no new Lean theorem required — the damped bound is
  `weightedTelescope` (existing, Perturbation.lean). The Lean trace
  certificate for the planner family remains part of item E.

### Next step

Resume item C's Lean proof at the kernel/potential/knapsack modules: the
doubly stochastic gap kernel `A = a*M` (a = 1/2 + 2^-s, row sums from
`card_rowEvent`, column sums from `card_colEvent`) over Rat; the product-form
potential `P = prod_g (1 + z*phi(g))`, z = 2^K - 1; the per-pass drop
`P_new >= a^(s-1) * P_old` via `(1 + z*a*t) >= a*(1 + z*t)` plus multiplicative
Jensen (M doubly stochastic, h concave); the cut (drops H by <= K) and
stack/move (never lower H) effects; the endpoint `phi(g) <= 1/n + eps` under
TV <= eps; and the knapsack assembly `sum_i (s_i - 1) + K*c >= bits_needed`
to the headline lower bounds. Paper proof + exact Python:
`docs/planning/proof-strategies/2026-12-23-charged-cuts-and-damped-residual.md`
§1 and `experiments/human_shuffle/bounds.py::charged_cuts_time_lower_bound`.
Then item E: two-pile family theorem + Lean trace certificate.
**NOT COMPLETE.**
