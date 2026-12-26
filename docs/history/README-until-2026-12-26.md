> The README as it was until 2026-12-26: the state of the earlier campaigns. Paths are those of that time; most of the Lean files it
> names are now in `Earlier/`.

# shufflemath

> **Goal ([`docs/GOAL.md`](docs/GOAL.md)):** given any deck size N, a
> shuffler's cost profile (how long they take to split, riffle, stack and
> move cards, and the largest pile they can riffle) and a randomness
> threshold epsilon, give a practical shuffle that is **proven** to get the
> deck within total variation epsilon of uniform, and **prove that no legal
> shuffle is more than X times faster**, with X as small as we can make it.
> **Status: NOT COMPLETE.** For the current X at each deck size see the
> [ledger](docs/planning/human-time-planner-ledger.md)).

`shufflemath` studies how to randomize cards when the available physical
shuffle operations are constrained. The motivating case is a 99-card Magic:
The Gathering Commander deck: two piles of 50 and 49 cards are practical to
riffle individually, but recombining and repartitioning them has a cost.
Human cuts and riffles may also be biased or clumpy.

The research objective is to minimize actual elapsed human time for a
specified deck size, physical capability/cost profile, and full-deck
TV threshold. A feasible certified TV upper bound is necessary but is not
by itself a proof of minimum time. We combine exact rational computation
and Lean 4 formalization, first for ideal finite GSR and deterministic
handling, then with per-operation human defects.

## Where work stands (December 2026)

The December 3 mathematical-foundation campaign was accepted at `55face78f7e7`.
Its [acceptance ledger](docs/planning/final-repository-acceptance.md) and
[verification contract](docs/planning/goals/2026-12-03-repository-final-completion.md)
remain the record of that milestone, not a claim that the large-deck time
optimizer is complete. **New work starts with the
[human-time-optimal shuffling goal](docs/planning/goals/2026-12-15-human-time-optimal-shuffling.md)**
and its [mathematical scaffold](docs/planning/proof-strategies/2026-12-15-human-time-planner.md).
The application must deliver executable legal timed plans and actual-TV
optimality certificates (or explicitly unresolved cost gaps), not simply
optimize a sufficient TV budget. See `dev/human_shuffle_planner/` for
independent reference calculations.

The literature-informed L0–L6 campaign has landed, in canonical source:

- **Exact TV and bridges (L3):** Bayer–Diaconis label-fiber count via the
  shifted-subset bijection (`histogramFiber` / `labelFiberCount`), the
  executable Worpitzky descent recurrence agreeing with semantic counts,
  the exact single-pile and product TV identities connected to the actual
  shuffle kernels, and the inverse orientation laws.
- **Operational certificates (L1/L3c):** the 22+21 (43-riffle) and the
  improved 16+16 (32-riffle) three-exchange schedules with exact cost
  exports and strict TV < 1/1000 for every deterministic 99-card start,
  plus the direct full-deck 17-riffle baseline (t=16 fails, t=17 certified).
- **Optimizer (L4):** exact/collision/min/clipped budget export, fold
  selection over the bounded family, Pareto filter + report.
- **Projection and structural theory (L5):** projected pre-cut bound,
  boundary-block characterization, conditional disagreement-TV bound,
  biased rank-law infrastructure, and the §4.4 projected-bound machinery.
- **Physical protocol (G6):** per-pile local embeddings (`LocalEmbed`),
  the per-pile telescope (ideal + finite twins, uniform-start and
  deterministic-start terminal comparisons, physical binary-riffle
  execution `physicalRiffleList_execution`), the unconditional 66-riffle
  random-size-cut certificate (`randomCutSchedule_cost_and_tv`), and the
  allocation-swap commuting square (`PositionSwapCommute`).
- **Toy schedule (G7):** a N=12 (6,2,2,2) heterogeneous schedule compiled
  through the actual generic interpreter, with per-step identities and
  the uniform-reference/projected-TV facts.

Exactly what is still open is recorded honestly, not papered over:
the §4.4 deck-level two-pile bound is documented as NOT TRUE in general
(degenerate point-mass case at n=3, a≥7 violates it); §4.4's guide-specified
metric-coupling map does not factor through the selected pair (finite
enumeration); the final L6 clean-HEAD re-run of the headline-certificate
axiom audit has been executed at the closure HEAD (fba2a79, zero `sorryAx`,
byte-identical to the recorded table — see the audit doc), and the
docs/exports/tests refresh is recorded in the closure matrix.

**Where work stands (December 2026, updated after tasks 5/6/7/8/9 landed):**
the repository-final-completion contract is substantially complete. Landed and
compiled/exact-rational-verified since the last README update:

- **Task 5 (R2/R3 — finite imperfect/robust models):** exact tables at
  N=52/49/50/99 (`experiments/exact_tables.py`); biased IID categorical-label
  model — zero-probability labels, p=0/1 edges, varying passes, interval
  bounds (`experiments/biased_labels.py` + `tests/test_biased_labels.py`);
  general cut-size law — normalized finite word law (Vandermonde), exact
  Fubini/TV identity, pushforward comparison (`experiments/cut_size_law.py` +
  `tests/test_cut_size_law.py`); clumpy/dealer/correlated source-word model —
  history-conditional generator, order-preserving interleaving, finite
  discrepancy bound, conservative perturbation guarantee
  (`experiments/clumped_sources.py` + `tests/test_clumped_sources.py`); robust
  finite protocol bounds — parameter sets/mixtures, intervals, failure/unknown
  status, sensitivity grid (`experiments/robust_bounds.py` +
  `tests/test_robust_bounds.py`). All exact-rational; not Lean theorems.
- **Task 6 (G9 — spectral / first-mode / lower-bound diagnostics):**
  first-mode lower bounds for arbitrary pile configs
  (`experiments/spectral_first_mode.py` + `tests/test_spectral_first_mode.py`);
  exact first-mode identity verified at every admissible state + finite spectral
  comparison + synchronous-coupling comparison
  (`experiments/spectral_higher_mode.py` + `tests/test_spectral_higher_mode.py`);
  full attribution of established vs genuinely open items
  (`docs/planning/research-questions-g9.md`). Higher-mode identification is
  resolved (compiled: `applyFn_signedMode_eq_blEigenvalue_mul`,
  `FiniteDeck/SignedPairEigenfunction.lean`), the finite exact spectral radius
  is pinned with the eight-card and Commander pins, first-mode dominance is
  REFUTED by the compiled 8-card counterexample (rho = 1/6 at j = 4 while
  lambda_1 = 0), and the worst-case mixing time is bounded from both sides in
  compiled Lean (`blProjectedMode_worst_tv_ge`, `bl_tv_mixing`). What remains
  genuinely open: symbolic identification of the maximizing mode, the
  coupling-tight constant, and the per-start tight mixing-time profile — stated
  as research questions, not placeholders.
- **Task 7 (measurement/timing):** `experiments/timing_schema.py` +
  `experiments/timing_analysis.py` + `docs/timing_study.md` — strict validator,
  schema v1, synthetic fixtures, per-action cost, session roll-up, protocol
  predictions, Markdown/JSON report. Tests: `tests/test_timing_schema.py` (20),
  `tests/test_timing_analysis.py` (7). **Cost-table wiring (new):** the CLI
  accepts a declared JSON cost table (`--cost-table`, validated by
  `experiments/cost_table.py`) and/or a timing-schema TSV/CSV (`--timing-tsv` /
  `--timing-csv`), propagates declared uncertainty through the reported cost
  interval, and picks the minimum-cost feasible candidate over the table /
  timing-derived costs.
- **Task 8 (recommendation CLI):** `experiments/recommend_cli.py` — presets for
  40/52/60/99 + arbitrary configs, Pareto frontier, ordered physical steps,
  machine-readable JSON export, synthetic-cost labeling (no fabricated real
  measurements). Tests: `tests/test_recommend_cli.py` (9),
  `tests/test_recommend_cli_costs.py` (6 — cost-table and timing-derived-cost
  wiring).
- **Task 9 (visualizations rendered + verified):** full 155-scene study course
  rendered (`make study`), glossary deck rendered in dark + light with handout
  export (`renders/shufflemath-glossary{,-light}.{html,pdf,handout.pdf}`), all
  lint/test/preflight green (31 tests). Render artifacts are gitignored by design.
- **Repository-final-completion campaign (goal `20261205193012-08s885`,
  tasks 1–9 landed):** pinned Tau Ceti dependency (`6a08df5`, official repo
  only, no local checkouts) with the production interoperability bridge
  (`Shufflemath/TauCetiBridge.lean`: 16 preservation theorems + 3 measurable
  instances over exact `Dist`/`FiniteKernel` ↔ Tau Ceti kernels, including
  the TV-convention bridge `dist_tv_eq_tvDist_div_two`); the G9 finite
  spectral Lean development (`Shufflemath/BernoulliLaplaceSpectrum.lean`,
  `FiniteDeck/SignedPairEigenfunction.lean`, `SignedPairSpectrum.lean`,
  `ImperfectMixture.lean`, `IdealListIdentity.lean`) with exact-rational
  oracles and the independent spectral checker
  (`dev/tauceti-integration/check_spectrum.py`: 566 configurations PASS);
  operator perturbation applicability analysis
  (`docs/planning/proof-strategies/2026-12-06-perturbation-applicability.md`);
  the §9 obligation sweep (quality-data interface, histogram/optimizer/
  certificate surfaces); the PR-ready upstream contribution draft
  (`dev/upstream-contrib/lazy-kernel-mix.lean` — general η-lazy mixture,
  fully proved locally, NOT submitted without operator authorization); and
  the dependency-sustainability process
  (`docs/planning/upstream-contributions.md`). Task 10 (final repository
  acceptance: fresh assessment, verification manifest, adversarial
  falsification) is the remaining campaign step.

**Still open / not claimed:** a universal actual-TV optimum (out of scope);
the deeper deck-level `U D_i H = Q_i U` identity — ideal reset vs deterministic
cut (R1, task 3.2 residue, deck-level C2-orbit/HandSecrecy transport — see the
ledger and `docs/planning/proof-strategies/2026-12-04-ideal-residual-after-bd5a29e.md`);
symbolic identification of the spectral maximizing mode, the coupling-tight
convergence constant, and the per-start tight mixing-time profile (G9 — the
compiled results are: higher-mode identification, the finite exact spectral
radius with the eight-card/Commander pins, worst-case/point-start TV envelopes
and the mixing-time upper bound; first-mode dominance is refuted by the
compiled 8-card counterexample — see `docs/planning/research-questions-g9.md`).
The kernel-level
deterministic-cut certificate is DONE: `deterministic99MinimalList_cost_and_tv`
proves cost AND TV < 1/1000 from every deterministic start deck, and the
immutable operator consumer is green.
The compiled certificates are about the stated model and finite-deck
semantics — not about human shuffle behaviour (empirical fitting is out
of scope).

### Mathematical models (keep separate)

| Model | What one step preserves | Status |
|---|---|---|
| 50-state Bernoulli--Laplace chain | Only the original-left count | Exact macrostate results |
| Canonical full-deck oracle | Count transition; globally resamples its permutation fiber | Generic transfer theorems; uniform-target identification awaits fiber counts |
| Physical perfect-local shuffle | Named-card membership after selecting exchange positions, then perfect order randomization *within* each pile | Conditional membership-level theorem; concrete exchange proof open |
| Physical finite-GSR shuffle | Membership after raw exchange; imperfect pile order randomization | Exact small-deck Python model; general Lean discrepancy bound open |

## Build and verification

This repository pins Lean 4.34.0 and mathlib in `lean-toolchain` and
`lake-manifest.json`. For the current development, use the cache before
building the explicit optional/full-deck targets:

```bash
cd ~/code/shufflemath
lake exe cache get
lake build \
  Shufflemath.CommanderFiberWitness \
  Shufflemath.FiberDisintegration \
  Shufflemath.PhysicalExchangeReduction \
  Shufflemath.CommanderFullDeckDisintegration
./dev/verify_next_phase.sh
```

`./dev/verify_next_phase.sh` builds the complete targeted next-phase list
and runs the Python regression suite. For the expensive, separately
scoped 2,401-candidate pair certificate, use:

```bash
./dev/verify_next_phase.sh --pair
```

(`dev/verify.sh` remains as the plain `lake build` + pytest path and no longer
invokes `lake update`.) A plain `lake build` uses `Shufflemath.lean` and does
not compile all optional modules. Do not habitually run `lake update` in a
pinned checkout. Independent exact references and tests:

```bash
python3 -m unittest discover -s tests -v
python3 experiments/commander_pair_search.py
python3 experiments/gsr_inverse.py
python3 experiments/oracle_gsr_budget.py --target 1/100
```

Python experiments support theorem development; they are not substitutes
for Lean proofs.

## Reusable numerical benchmark

The 50-state chain records `X`, the number of originally-left cards
currently in the 50-card left pile. `CommanderState = Fin 50` encodes
`X=1,...,50` as `x.val+1`. From complete segregation, two ideal
25-position exchanges have macrostate TV approximately `0.00248417758708`;
three have approximately `0.0000257596683780`. The exact rational values
are in [docs/findings.md](docs/findings.md). These numbers are not
unconditional full-deck or human-shuffle guarantees.

## Documentation map

- **[docs/agent_handoff.md](docs/agent_handoff.md):** exact restart task,
  current proof queue and acceptance rules for a new/less experienced
  agent.
- **[docs/planning/final-repository-acceptance.md](docs/planning/final-repository-acceptance.md):** the single canonical living ledger — every obligation, its acceptance criterion, dependencies, status, and evidence.
- **[Human-time-optimal shuffling](docs/planning/goals/2026-12-15-human-time-optimal-shuffling.md):** the active application goal.
- [December 3 foundation contract](docs/planning/goals/2026-12-03-repository-final-completion.md): the accepted mathematical-foundation campaign.
- [docs/planning/2026-11-29-closure-acceptance-matrix.md](docs/planning/2026-11-29-closure-acceptance-matrix.md): the historical L0–L6 closure matrix (not the current queue).
- **[docs/planning/proof-strategies/2026-11-29-current-closure-after-ba7ae4a.md](docs/planning/proof-strategies/2026-11-29-current-closure-after-ba7ae4a.md):** the current closure-order guide.
- [docs/lean_plan.md](docs/lean_plan.md): historical theorem roadmap (F1-F5, older gate order); not the current queue.
- [docs/commander_fiber_disintegration.md](docs/commander_fiber_disintegration.md):
  technical reference for the fiber/disintegration/membership layer.
- [docs/full_deck_oracle_bridge.md](docs/full_deck_oracle_bridge.md):
  definitions and differences among canonical and physical kernels.
- [docs/formalization_next_phase.md](docs/formalization_next_phase.md):
  historical October 20 GSR/semantic-bridge design record.
- [docs/formalization_dependency_audit.md](docs/formalization_dependency_audit.md),
  [docs/autonomous_lean_build.md](docs/autonomous_lean_build.md), and
  [docs/lean_build_history.md](docs/lean_build_history.md): historical
  research and build-session context, **not active plans**.
- [docs/problem.md](docs/problem.md), [docs/literature.md](docs/literature.md),
  [docs/measurement.md](docs/measurement.md): problem statement, external
  literature, and empirical model-fitting policy.
- `Shufflemath/`: Lean library; `dev/`: verification scripts and optional
  expensive pair theorem; `experiments/` and `tests/`: independent exact
  rational reference implementations and regression tests.
- `visualizations/`: separately built Manim mathematics course, not a
  prerequisite for formalization. See its own README and Makefile.

## Research principles

- Keep a single authority for each mathematical object: `StdSimplex` is
  the semantic distribution; matrices are a proved computational view.
- Separate **Lean theorems**, **conditional Lean theorems**, **exact Python
  checks**, and **hypotheses**. Never silently collapse those categories.
- Preserve named-card membership when modeling a local pile shuffle; never
  substitute a count-fiber reset for a physical operation.
- Model cut bias, clumping, untouched tails, working-set sizes and operation
  costs as distinct parameters. Do not summarize them with a single vague
  "shuffle efficiency" parameter.
- Optimize **cost subject to a randomness criterion**, not raw shuffle
  count. Keep any player-facing recommendation conditional on its model.
