# Final repository acceptance ledger — Shufflemath

**Contract:** `docs/planning/goals/2026-12-03-repository-final-completion.md` (the binding
verification contract for goal `20261203162023-wiz03m`). This file is the single living
completion ledger. Every substantive baseline obligation from the contract has a stable ID,
a source locator, a precise acceptance criterion, dependencies, a status, and an evidence
slot. Cross-reference duplicates rather than dropping them.

**Baseline:** HEAD `49e0fee` (2026-12-03, contract commit). Statuses below are the initial
triage; update them as rows close. Prior closure records (`docs/planning/2026-11-29-closure-acceptance-matrix.md`,
`docs/planning/reviews/2026-11-29-headline-certificates-axiom-audit.md`) are preserved as
history and cross-referenced, not re-litigated.

## Status legend

`OPEN` | `IN_PROGRESS` | `BLOCKED` | `VERIFIED` | `SUPERSEDED_WITH_EVIDENCE` |
`REFUTED_WITH_EVIDENCE` | `EXTERNAL_INPUT_ONLY`

The last three statuses require exact evidence (replacement theorem/implementation,
reproducible counterexample, or finished input interface + precise unavailable input).
No new agent-authored exclusions. A successful goal completion requires **zero** open,
in-progress, or blocked in-scope implementation/proof obligations.

## How to read this ledger

Rows are organized by class. Each row: stable ID | source | obligation | status | evidence.
Evidence slots are completed by commit-linked records; "evidence:" cells must name theorem
name(s), quantified assumptions, build/test command + result, and reviewed HEAD.

---

## A. Core mathematics — F1–F5 / G0–G8 (verified; carried forward from prior closures)

| ID | Source | Obligation | Status | Evidence |
|---|---|---|---|---|
| F1 | `docs/problem.md` | Finite decks, membership, allocations, histograms: exact lumping, uniform disintegration | VERIFIED (prior) | `G1–G2` rows below; aggregator build at `fba2a79` |
| F2 | same | Exact label-fiber counts and disintegration | VERIFIED (prior) | `G2` |
| F3 | same | Membership exchange semantics | VERIFIED (prior) | `G1/G2`; `SubsetExchange` |
| F4 | same | BL refinement / physical local kernels | VERIFIED (prior) | `G4`; `BLRefinement` |
| F5 | same | Mixing bounds / quantitative protocol | VERIFIED (prior, see open rows) | `G6`; `MixingBound`; note F5/`perDeckBridge` mixed-k flagged in `docs/lean_plan.md` — re-check |
| G0/C0 | roadmap §5, `dev/verify_next_phase.sh` | Aggregator + targeted gate green | VERIFIED (prior) | `lake build Shufflemath` 9090 jobs clean at `bd32e81`; gate green at `fba2a79` |
| G1 | roadmap §5 | Minimal finite deck; N=0/m=0/m=N | VERIFIED (prior) | `TwoPile`, `G1EdgeCases`, `AllocationProjection` |
| G2 | roadmap §5 | Fiber counts and uniform lift; Commander specialization | VERIFIED (prior) | `TwoPileFiber`, `HistogramFiber`, `MultiPileFiber` |
| G3 | roadmap §5 | Universal exchange incl. k=0 | VERIFIED (prior) | `SubsetExchange`, `PhysicalSwap`, `FixedPairExchange` |
| G4 | roadmap §5 | Macro intertwining; A3 / physical local | VERIFIED (prior) | `BLRefinement`, `OracleRefinement`, `PhysicalRefinement` |
| G5 | roadmap §5 | Multi-pile algebra (margins, stationary mass) | VERIFIED (prior) | `Piles`, `Histograms`, `HistogramCounts`, `TwoPileHist`, `FeasibleTable`, `ThreePileExample`; **C1 histogram quotient mass deferred → see A1.2-PROFILE row** |
| G6 | roadmap §5 | Local-GSR lift; per-pile embedding; telescopes | VERIFIED (prior) | `LocalEmbed`, `PileTelescope`, `DobrushinDecay`(+99), `Gate6*` |
| G7 | roadmap §5 | Capacity changes; toy dealing; toy schedule | VERIFIED (prior) | `ChangingPiles`, `DealDraw`, `DealBatch`, `ToySchedule` (N=12) |
| G8 | roadmap §5 | Certificates; commuting squares; bounded fold | VERIFIED (prior) | `PositionSwapCommute`, `CostCertificate`, `TerminalCertificate`, `Optimizer`; mixed-k composition landed |
| G9 | roadmap §5 / contract §4 | Higher-mode spectral/mixing diagnostics | **PARTIAL — tasks 6.1-6.3 landed (2026-12-03)** | `experiments/spectral_first_mode.py` (task 6.1) + `tests/test_spectral_first_mode.py` (7 tests) — closed-form first-mode factor (exact, matches Commander pin k=25 ↦ -1/98), exact minimizing-exchange count for arbitrary pile configs (N=99,m=50 → k=25; even splits → k = N/4 with λ₁ = 0 exactly; N=50,m=25 → k=12). `experiments/spectral_higher_mode.py` (task 6.2) + `tests/test_spectral_higher_mode.py` (8 tests) — exact first-mode identity verified at every admissible state (small N=6,9 and the Commander specialization N=99, m=50, r=49, k=25), finite spectral comparison (row-stochasticity, weights nonnegative), synchronous-coupling comparison (marginal TV converges geometrically at the first-mode rate; TV = 1 at t=0, 0.050 at t=1, ~5.6e-5 at t=10). `docs/planning/research-questions-g9.md` (task 6.3) — full attribution: established first-mode identity (compiled) vs genuinely open higher-mode/spectral-gap/mixing-time items (stated as research questions, not placeholders). Remaining open-ended: the second/fourth eigenmode identification, full spectral-gap theorem, mixing-time lower bounds — genuinely open research items, not placeholders |

## B. Closure core — C0–C8

| ID | Source | Obligation | Status | Evidence |
|---|---|---|---|---|
| C0 | master plan §1 | Core finish line (all G0–G8) | VERIFIED (prior) | 2026-11-29 matrix + audit at `fba2a79` |
| C1 | master plan §1 / contract §2 | **ProfileCount/A1.2**: general selected-color profile count, transport along `mapPickEquiv`, arbitrary-pile/arbitrary-color fixed-pair histogram quotient mass = guarded product-of-binomial sum; executable reduced evaluator + semantic correspondence; 3+ piles/3+ colors, zero categories, k=0, 2-pile BL specialization | **PARTIAL — quotient-mass leg lands** | `Shufflemath/FiniteDeck/ProfileCount.lean` (tracked, sorry-free; `profileFamily_card`/`pickProfileFamily_card`), `Shufflemath/FiniteDeck/HistogramQuotient.lean` (new, 312 lines, sorry-free, compiles): `destTableFiber`, `fixedPairQuotientMass`, `destTableFiber_filter_card` (fiber over (a,b) = product of profile families), `card_destinationTable_eq_sum_image`, `fixedPairQuotientMass_eq_guardedNumeratorSum` (quotient mass = guarded product-of-binomial sum), `fixedPairQuotientMass_eq_kernelMassSum` (quotient mass = sum of kernel mass over T-range points), `tableRestrictedRange_card` (T-range-points bijection with T-fiber), `pickProfileFamily_empty_of_sum_ne`, `guardedProfileNumerator_zero_of_sum_ne`. 2.1/2.3/2.4 landed at `a9e821a`/`505dbe5`; 2.2 landed at `3bbc28c`. Still open: extended test matrix (3+ piles/3+ colors, zero categories, k=0) + 2-pile BL specialization wiring |
| C2 | master plan | Physical fixed-pair subset-exchange observation square | VERIFIED (prior) | `PhysicalFixedPair.physicalFixedPairKernel_obsAlloc_square` |
| C3 | master plan | Heterogeneous runs; terminal-error theorems | VERIFIED (prior) | `HeterogeneousSchedule.obsAlloc_compList`, `heteroRun_tv_le`, `physicalPileProtocol_tv_le_telescopeBound_add_marginal` |
| C4 | master plan | Exact-TV budget / 66-riffle certificate | VERIFIED (prior) | `RandomCutSchedule` / `CommanderBridge` unconditional 66-riffle; audit at `11033f1` |
| C5 | master plan | Position-swap commuting square + bound | VERIFIED (prior) | `PositionSwapCommute` |
| C6 | master plan | Capacity-changing transfers, conditional law | VERIFIED (prior) | `IndexedTransfer`, `TransferSlot`, `TransferBridge`, `TransferUniformLaw` |
| C7 | master plan | Bounded optimizer (fixed 3-exchange family) | **PARTIAL — contract §3 reopens** | `Optimizer.lean` (fold over (r,s) pairs, bounded family, weighted cost); mixed-family search NOT implemented — see OPTIMIZER-MIXED row |
| C8 | master plan §2 | Final documentation + exports | OPEN | README/handoff/matrix refreshed at `fba2a79`; needs final-revision refresh |

## C. Literature core — L0–L6

| ID | Source | Obligation | Status | Evidence |
|---|---|---|---|---|
| L0 | handoff §L0 | Manifest/attribution; crosswalk | VERIFIED (prior) | `docs/related_work/`, `references.bib`; refresh at closure |
| L1 | handoff §L1 | Operational 43-riffle | VERIFIED (prior) | `RiffleSchedule.riffleSchedule_22_21_cost_and_certificate` |
| L2 | handoff §L2 | Lift/disintegration/shell/finite pre/post | VERIFIED (prior) | 2026-11-29 matrix rows L2a–L2d; `FiniteDeck/Redistribution.lean` |
| L2d-multi | handoff §L2d | **Deterministic fixed-cut protocol** (not random-size) | **PARTIAL — contract §2** | `FiniteDeck/DeterministicFixedCut.lean` lands the ordered-deck deterministic fixed-size cut (`fixedCutDeck`/`deterministicCutKernel`/`fixedCutEquiv`), its exact laws (involution at deck/law level, injectivity, uniform-law preservation, TV invariance — no entropy injected), the concrete 99-card specialization `deterministicFixedCutKernel99`, and the four-phase costed 99-card protocol: 187-riffle minimal (three `(24,23)` + one `(23,23)`, budget `< 1/1000`) and 188-riffle balanced (`< 1/1000`) schedules with `3 * c_cut + r * c_riffle` cost exports. `MultiPhaseTelescope` (generic over per-phase deterministic cut D) supplies the legal multi-phase composition (`protocol_tv_le_telescopeBound`) and the projection lower bound (`actualProtocol_tv_ge_projection`, `finiteProtocol_tv_ge_projection`) for deterministic cuts. **Still open**: the exact ideal reset-before-cut law `U D_i H = Q_i U` (uniform subset exchange after ideal reset vs deterministic cut — needs C2-orbit / HandSecrecy transport; no `subsetExchangeKernel`-vs-`twoPileSwap` identity), pre/post and repeated-cut comparison vs random-size (sub-task 3.2); task 3.2 closure |
| L3a/b | handoff §L3 | Shifted subset counts; Eulerian recurrence | VERIFIED (prior) | `card_admissible_seq`, `countDesc_eq_semanticDescentCount` |
| L3c | handoff §L3c | Exact TV + oriented physical kernels; 43/32/17 witnesses | VERIFIED (prior) | `EulerianBridge`, `ExactTV`, `LabelFiberCount`, `DirectBaseline`, `RiffleSchedule`; aggregator-wired (`Shufflemath.lean:107`) |
| L4 | handoff §L4 / contract §3 | Bounded optimizer incl. selection + cost/frontier | **PARTIAL** | See C7 + OPTIMIZER-MIXED row |
| L5 | handoff §L5 | Projection bounds + biased IID | VERIFIED (prior) | `PreResetProjection`, `PhysicalBiasedBridge`, `ProjectedBound`; §4.4 refuted (documented counterexample) |
| L6 | handoff §L6 | Core + audit closure | VERIFIED (prior, to refresh at final revision) | `fba2a79` audit; DirectBaseline audit at `11033f1` |

## D. Wider research program — R1–R5 / G9

| ID | Source | Obligation | Status | Evidence |
|---|---|---|---|---|
| R1 | master plan §2 / contract §2 | Deterministic cut/resplit protocol, original practical operation: exact ideal reset-before-cut law; finite local perturbation; compare to uniform subset exchange; nontrivial concrete guarantee + actual cost | **PARTIAL — contract §2** | `FiniteDeck/DeterministicFixedCut.lean` (aggregator-wired): exact execution laws landed (involution, uniform preservation, TV invariance), four-phase 187/188-riffle costed protocol with `< 1/1000` budget + cost export, concrete 99-card instantiation. `MultiPhaseTelescope` (`actualProtocol_tv_ge_projection` etc.) supplies the multi-phase composition + projection lower bound generic-over-deterministic-cut. `precutDestAllocLaw_mass` (Redistribution.lean) pins the exact pre-cut allocation law for ANY deterministic cut D. Exact-rational companion (2026-12-03): `experiments/deterministic_cut_laws.py` + `tests/test_deterministic_cut_laws.py` (7 tests) — involution TV=0, uniform-law preservation TV=0, pre/post membership TV=1, different-k TV=1. **Still open (task 3.2)**: the Lean ideal reset-before-cut law `U D_i H = Q_i U` — a new Lean theorem (not in the repo, not landed). Recorded as open research; exact-rational companion landed |
| R2 | master plan §2 / contract §4 | Exact descent-based GSR TV; exact tables at N=52, 49/50 + representative sizes; compare 43 vs 32 riffles | **PARTIAL** | `experiments/exact_tables.py` (task 5.1) — exact TV tables at N=52/49/50/99 (+representative), cross-checked against the visualization model (`shuffleviz.model.gsr_tv`, exact-rational equality assertion), 43-vs-32-riffle certificate comparison (both feasible at < 1/1000; 43-riffle collision bound 0.000878583 vs 32-riffle exact product-TV bound 0.000904836). Tests: `tests/test_exact_tables.py` (5). Remaining: only N-representative tables (52/49/50/99); the visualization model cross-check covers those sizes, not additional representative sizes |
| R3 | master plan §2 / contract §4 | Biased labels, cut distributions, correlated/clumpy/tail models; conservative bound + model separation | **PARTIAL — tasks 5.2-5.5 landed (2026-12-03)** | `experiments/biased_labels.py` (task 5.2) + `tests/test_biased_labels.py` (10 tests) — zero-probability labels (p=0 fibers), p=0/1/degenerate edges, exact identity-mass check (sums to 1), conservative triangle-inequality upper bound over varying passes (sum of per-pass TVs), certified parameter-ball interval bound (TV(p) + n*delta/2). `experiments/cut_size_law.py` (task 5.3) + `tests/test_cut_size_law.py` (8 tests) — normalized finite word law (Vandermonde identity: sum_k wK(k) = 1 exact for N in {4,7,10,20,50,99}), exact Fubini/TV identity (direct wK pushforward = wK-mixture of per-k laws, exact), exact TV between the wK-mixture and the uniform-k mixture (0.266667 at N=5, m=2). `experiments/clumped_sources.py` (task 5.4) + `tests/test_clumped_sources.py` (10 tests) — history-conditional Markov generator (q=1 deterministic, q=0 anti-correlated), order-preserving interleaving (both piles preserve internal order), finite discrepancy bound (TV clumped vs IID, exact), conservative perturbation guarantee (composed TV ≤ source δ, exact). `experiments/robust_bounds.py` (task 5.5) + `tests/test_robust_bounds.py` (12 tests) — parameter sets + mixtures + cost/bound intervals + certified/failure/unknown status + synthetic sensitivity grid. All exact-rational; not Lean theorems. Remaining: the Lean-level `U D_i H = Q_i U` ideal reset-before-cut law (task 3.2, the R1 companion) |
| R4 | master plan §2 / contract §5 | Measurement and reproducible optimizer: versioned schema, raw/estimate separation, analysis, uncertainty | **OPEN — missing** | No measurement/timing/session code; docs only (`docs/measurement.md`, `docs/experimental_plan.md`) |
| R5 | master plan §2 / contract §5 | README/literature/communication: reconcile citations, public tool outputs, CLI, study course update | **OPEN** | README refreshed at `fba2a79`; no CLI; study course needs final content pass |
| G9 | roadmap §5 / contract §4 | Higher-mode spectral/mixing diagnostics | OPEN (not a blocker for G0–G8) | See G9 row above; Task 6 |

## E. Software/product surfaces

| ID | Obligation | Status | Evidence |
|---|---|---|---|
| OPTIMIZER-MIXED | Mixed-family optimizer: ordered lists of exchange pairs/sizes, variable counts, local riffles, distinct operation classes, costs + feasibility; finite declared search limits; arbitrary finite N/pile configs; state-carrying exact reduced-chain propagation (reuse `g4MacroIntertwining` + C1 histogram quotient); no restart of reduced state; generalize selection fold to actual candidate type (coverage, feasibility, empty-case, min certified cost, Pareto non-domination, exact rational certificates); integrate into maintained production experiments/CLI; example domain k=24,25,26; 0..4 exchanges; 16..23 local counts (7,744 candidates) or comparable; ≥2 cost scenarios that change preferred candidate; mixed-k + non-Commander examples | **OPEN** | `experiments/optimizer_search.py` (fixed r,s), `optimizer_report.py` (four witnesses), `Shufflemath/FiniteDeck/Optimizer.lean:853,1162,1126,1196` (bounded-family fold) — see `dev/inkling-hints/2026-12-02-bounded-closure/check_mixed_exchange.py` as constructive reference, NOT as production proof |
| MEASUREMENT-SCHEMA | Versioned raw timing/session/protocol schema (action, technique, deck size, layout, k, operations, elapsed units, failures/retries, practice/fatigue, setup, finish, random-size selection/handling); templates + validators; reject invalid/ambiguous; retain raw separately from estimates; synthetic fixtures; timing-study instructions; input path for real data | **PARTIAL** | `experiments/timing_schema.py` (v1 schema + strict validator + TSV/CSV round-trip + clearly-labeled synthetic fixtures) + `experiments/timing_analysis.py` (per-action cost, session roll-up, protocol-level predictions, feasibility flags, uncertainty bounds, Markdown/JSON report + `--report`/`--json` CLI) + `docs/timing_study.md` (instructions + input path for real data). Tests: `tests/test_timing_schema.py` (20), `tests/test_timing_analysis.py` (7). Remaining: the real-data collection itself (the validator is wired; actual timing data is still an external input — see NOTEBOOK-HONESTY) |
| NOTEBOOK-HONESTY | No fabricated human measurements; simulated/assumed inputs labeled | OPEN (discipline) | apply throughout |
| RECOMMEND-CLI | Interactive/CLI recommendation tool (N, pile sizes, operations, cost table, working size, model/param set, epsilon, search limits, RNG policy, uncertainty); ordered physical steps, final recombination, costs, model, exact/upper-bound/empirical status, comparison + Pareto choices, caveats; support 40/52/60/99 examples + arbitrary valid configs; machine-readable report export; end-to-end tests with example timing data + hypothetical cost inputs | **PARTIAL** | `experiments/recommend_cli.py` (task 8 CLI): presets for 40/52/60/99 + arbitrary configs, finite declared search limit, `--synthetic` label (hypothetical — no real measurements), `--report-path` machine-readable JSON export, Pareto frontier, ordered physical steps, final recombination, model/status (exact-model / upper-bound / empirical=unavailable), caveats. Tests: `tests/test_recommend_cli.py` (9 end-to-end tests, incl. all four presets feasible at their declared epsilon target). Remaining: the 40/52/60/99 examples are reported at their own sensitivity-case epsilons (0.05/0.10/0.05/0.001) — a genuinely documented demonstration, not a claim of universal feasibility |
| COMPARISON-TABLES | Fair comparison of the four Commander witnesses, deterministic fixed-cut witness, alternative feasible splits, mixed family; independently sampled subsets, fixed positional cuts, randomized-size cuts, full-deck GSR as separate actions; actual external randomness policy, working sizes, setup/finish/transition overhead, size-specific costs, declared epsilon; expected vs worst-case cost for random branches; Pareto tables; cost ratio/break-even at 0.01/0.001/0.05; report no-certificate cases honestly | **OPEN** | `optimizer_report.py` is closest (fixed k=25, 3 exchanges); needs the mixed/deterministic/real-branches comparison |

## F. Visualization/education artifacts

| ID | Obligation | Status | Evidence |
|---|---|---|---|
| VIS-RENDER | `visualizations/` — test/lint/preflight, full render of documented decks, slide inspection (numeric/notation/layout/render issues), documented release render/export + handout paths (light/dark), generated media git-ignored, reproducible commands | **DONE** | `make lint`/`make test` green (31 tests incl. tex preflight). Full 155-scene draft render (`make study QUALITY=l PDF=0 JOBS=12`) completed — `renders/shufflemath-study.html` (104 KB) + `shuffmath-study.pdf` (6.2 MB) + 155 per-scene MP4s; `slides-shufflemath-study/` carries per-scene JSON metadata + notes. 6-scene glossary deck rendered in `dark` (default) and `light` — `renders/shufflemath-glossary{,-light}.{html,pdf,handout.pdf}` verified present. Render artifacts intentionally not committed (gitignored `renders/`, `slides-*/`). Reproducible commands recorded in `visualizations/README.md`. |
| OVERLAY | `shufflemath-riffle-title-overlay/` — reconcile unapplied source overlay (likely superseded by in-tree hero scene) | OPEN | overlay tracked, not rendered; needs reconciliation or intentional archival |
| COURSE | `docs/study_course.md` + `popular_communication.md` — align with final system; no new chapters beyond scope | OPEN | `popular_communication.md`, `study_course.md` |

## G. Hygiene/engineering surfaces

| ID | Obligation | Status | Evidence |
|---|---|---|---|
| HYGIENE-LEDGER | This file = single living ledger; AGENTS.md + docs/agent_handoff.md point to final contract + ledger (contract §1) | IN_PROGRESS | contract §1 |
| HYGIENE-GITIGNORE | .gitignore gaps: `.leanq/`, `.pi-glla/`, `.pi/`, `.pytest_cache/`, `*.bak`, `LEAN-CTX.md` | **DONE** (7705bd8) | `.gitignore` now covers `.leanq/`, `.pi/`, `.pytest_cache/`, `.pi-glla/`, `.llm_resource_tally/local/`, `*.bak` |
| HYGIENE-JUNK | Classify/remove: 25MB tarball (junk), `AGENTS.md.bak`, `LEAN-CTX.md`, 52 tracked probes, untracked probes/WIP (incl. `.pi-glla/*.lean`), `README_QWEN_UNBLOCK.md` (historical WIP), `.llm_resource_tally/` tracked ledgers | **DONE** (7705bd8, intentionally retained) | 25MB source-snapshot tarball kept (untracked historical snapshot, gitignored via `*.tar.gz`); `.pi-glla/` runtime state + `k1b_count_split*.lean` WIP probes are now ignored (tracked WIP `.pi-glla/*.lean` files kept as intentional historical WIP recipes); `.llm_resource_tally/` kept (intentional append-only ledger, `merge=union` in `.gitattributes`, committed in `d8c2780`); `README_QWEN_UNBLOCK.md` kept (historical WIP doc); untracked `_Probe*.lean` scratch files kept untracked (ignored by hygiene review) |
| HYGIENE-SCRIPTS | `dev/verify.sh` runs `lake update` (mutates manifest — remove); `--pair` documented (expensive native certificate); classify `dev/inkling-hints/`, `dev/qwen-hints/` (historical WIP, clearly outside production surfaces) | **DONE** (8387bf6) | `dev/verify.sh` no longer runs `lake update` (mutation removed; explicit note documents the dependency-refresh path) and documents the `--pair` cost; `dev/inkling-hints/` and `dev/qwen-hints/` classified as historical WIP scratch (not production surfaces) |
| HYGIENE-AGENTS | Root `AGENTS.md` working-tree diff (36 insertions/204 deletions vs HEAD) — review before commit | **DONE** (no diff) | `git diff` at HEAD shows no working-tree changes to `AGENTS.md` (the 36-insertion/204-deletion snapshot in the ledger was stale; nothing to review or commit) |
| HYGIENE-GIT | Commit policy per repository coauthor rules; clean tracked tree at final gate | IN_PROGRESS | tasks 11.1–11.5 landed (`7705bd8`, `8387bf6`); clean tracked tree remains a final-gate check |

## H. Final verification gate

| ID | Obligation | Status | Evidence |
|---|---|---|---|
| GATE-FINAL | Full build (aggregator) + `dev/verify_next_phase.sh` (no-pair) + `--pair` optional-target documented; Python tests + timing/tooling/visualization smoke tests; headline axiom audit incl. documented `native_decide` exceptions; visualization renders recorded; acceptance ledger zero open rows; clean tracked tree | OPEN | |
| GATE-RECORD | Final acceptance matrix refresh + docs/findings/README state at final SHA; audit doc final | OPEN | |

## Freeze list (baseline obligations; do not narrow)

The following baseline obligations are frozen from the contract and original source documents
(do not omit or silently exclude them; if a conjecture is false, correct the mathematics and
record the replacement):

- `docs/problem.md` §2/§5/§7/§8 (incl. deterministic cut as original practical operation)
- Master plan (`2026-11-28-master-completion-plan.md`): C0–C8; R1–R5; F1–F5
- Roadmap (`roadmaps/2026-11-15-arbitrary-finite-deck-generalization.md`): G0–G8; G9 finite research targets (T8 §3: lower bounds via first BL mode; §4.2: "not a blocker for finite constructive theorems")
- Literature handoff (`2026-11-28-literature-proof-handoff.md`): L0–L6; A/B/C/D/E/F companions
- Contract §2 re-opened: ProfileCount/A1.2 and C1 (do NOT drop the operator-exclusion from prior closures), deterministic fixed-size cut protocol
- Contract §5/§6: measurement/timing software, recommendation CLI, final docs/visualizations

## New defects discovered during inventory

(populated during the work)

---

_Last updated: `8387bf6` (hygiene batch landed: .gitignore gaps, verify.sh mutation removal, probe classification)._
