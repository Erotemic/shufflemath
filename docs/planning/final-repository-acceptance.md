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
| F5 | same | Mixing bounds / quantitative protocol | VERIFIED | `G6`; `MixingBound`; `perDeckBridge` mixed-k flagged in `docs/lean_plan.md` (task 4 verified the mixed-k generalization: `MixedChain` + `MixedOptimizer` + production enumeration) |
| G0/C0 | roadmap §5, `dev/verify_next_phase.sh` | Aggregator + targeted gate green | VERIFIED (prior) | `lake build Shufflemath` 9090 jobs clean at `bd32e81`; gate green at `fba2a79` |
| G1 | roadmap §5 | Minimal finite deck; N=0/m=0/m=N | VERIFIED (prior) | `TwoPile`, `G1EdgeCases`, `AllocationProjection` |
| G2 | roadmap §5 | Fiber counts and uniform lift; Commander specialization | VERIFIED (prior) | `TwoPileFiber`, `HistogramFiber`, `MultiPileFiber` |
| G3 | roadmap §5 | Universal exchange incl. k=0 | VERIFIED (prior) | `SubsetExchange`, `PhysicalSwap`, `FixedPairExchange` |
| G4 | roadmap §5 | Macro intertwining; A3 / physical local | VERIFIED (prior) | `BLRefinement`, `OracleRefinement`, `PhysicalRefinement` |
| G5 | roadmap §5 | Multi-pile algebra (margins, stationary mass) | VERIFIED (prior) | `Piles`, `Histograms`, `HistogramCounts`, `TwoPileHist`, `FeasibleTable`, `ThreePileExample`; **C1 histogram quotient mass deferred → see A1.2-PROFILE row** |
| G6 | roadmap §5 | Local-GSR lift; per-pile embedding; telescopes | VERIFIED (prior) | `LocalEmbed`, `PileTelescope`, `DobrushinDecay`(+99), `Gate6*` |
| G7 | roadmap §5 | Capacity changes; toy dealing; toy schedule | VERIFIED (prior) | `ChangingPiles`, `DealDraw`, `DealBatch`, `ToySchedule` (N=12) |
| G8 | roadmap §5 | Certificates; commuting squares; bounded fold | VERIFIED (prior) | `PositionSwapCommute`, `CostCertificate`, `TerminalCertificate`, `Optimizer`; mixed-k composition landed |
| G9 | roadmap §5 / contract §4 | Higher-mode spectral/mixing diagnostics | **VERIFIED — tasks 6.1-6.3 landed; higher-mode identification completed 2026-12-06; gap/mixing-time residue attributed** | `experiments/spectral_first_mode.py` (task 6.1) + `tests/test_spectral_first_mode.py` (7 tests) — closed-form first-mode factor (exact, matches Commander pin k=25 ↦ -1/98), exact minimizing-exchange count for arbitrary pile configs (N=99,m=50 → k=25; even splits → k = N/4 with λ₁ = 0 exactly; N=50,m=25 → k=12). `experiments/spectral_higher_mode.py` (task 6.2) + `tests/test_spectral_higher_mode.py` (8 tests) — exact first-mode identity verified at every admissible state (small N=6,9 and the Commander specialization N=99, m=50, r=49, k=25), finite spectral comparison (row-stochasticity, weights nonnegative), synchronous-coupling comparison (marginal TV decays geometrically in the displayed configuration — TV = 1 at t=0, 0.050 at t=1, ~5.6e-5 at t=10; the decay is NOT claimed to be controlled by the first eigenmode, and λ₁ = 0 does not imply one-step mixing). `docs/planning/research-questions-g9.md` (task 6.3) — full attribution: established first-mode identity (compiled) + higher-mode identification (completed 2026-12-06) vs spectral-gap/mixing-time research items (stated as research questions, not placeholders). **2026-12-06 — higher-mode identification RESOLVED:** `FiniteDeck/SignedPairEigenfunction.lean` proves the microscopic eigenfunction identity `applyFn (subsetExchangeMembershipKernel p) F_j S = blEigenvalue N m k j * F_j S` for every mode (`applyFn_signedMode_eq_blEigenvalue_mul`, `4f80ffe`) and the iterated eigenvalue-power form `applyFn_iter_signedMode` (`ddab649`); the Commander ladder `blEigenvalue 99 50 25 1..4 = -1/98, -1/98, 36/112847, 36/112847` is pinned in `BernoulliLaplaceSpectrum.lean` (`03d78f4`; via `Nat.choose_eq_factorial_div_factorial` + the norm_num factorial plugin, standard axioms only), matching the independent oracle `dev/tauceti-integration/check_spectrum.py` (PASS, 566 configurations; nonconstant rho = 1/98, absolute gap = 97/98). Remaining open-ended (2026-12-10 refresh): symbolic identification of the maximizing mode, the coupling-tight convergence constant, and the per-start tight mixing-time profile — the worst-case mixing time is now bounded from both sides in compiled Lean (`blProjectedMode_worst_tv_ge`, `bl_tv_mixing`), the finite exact spectral radius is pinned (`blSpectralRadius`, eight-card + Commander), and ladder dominance is REFUTED by the compiled 8-card counterexample — attributed in `docs/planning/research-questions-g9.md`; in-scope items (first-mode lower bounds, eigenfunction identities, eigenvalue powers, pinned Commander ladder, oracle checks) are landed and tested. |

## B. Closure core — C0–C8

| ID | Source | Obligation | Status | Evidence |
|---|---|---|---|---|
| C0 | master plan §1 | Core finish line (all G0–G8) | VERIFIED (prior) | 2026-11-29 matrix + audit at `fba2a79` |
| C1 | master plan §1 / contract §2 | **ProfileCount/A1.2**: general selected-color profile count, transport along `mapPickEquiv`, arbitrary-pile/arbitrary-color fixed-pair histogram quotient mass = guarded product-of-binomial sum; executable reduced evaluator + semantic correspondence; 3+ piles/3+ colors, zero categories, k=0, 2-pile BL specialization | **DONE** | `Shufflemath/FiniteDeck/ProfileCount.lean` (tracked, sorry-free; `profileFamily_card`/`pickProfileFamily_card`), `Shufflemath/FiniteDeck/HistogramQuotient.lean` (new, aggregator-wired in `Shufflemath.lean`, 312 lines, sorry-free, compiles and gate-verified): `destTableFiber`, `fixedPairQuotientMass`, `destTableFiber_filter_card` (fiber over (a,b) = product of profile families), `card_destinationTable_eq_sum_image`, `fixedPairQuotientMass_eq_guardedNumeratorSum` (quotient mass = guarded product-of-binomial sum), `fixedPairQuotientMass_eq_kernelMassSum` (quotient mass = sum of kernel mass over T-range points), `tableRestrictedRange_card`, `pickProfileFamily_empty_of_sum_ne`, `guardedProfileNumerator_zero_of_sum_ne`. Tests: `tests/test_profile_count.py` (11) — 3+ piles/3+ colors, zero categories, k=0, 2-pile BL specialization, zero-pile/zero-category degenerate cases. 2.1/2.3/2.4 landed at `a9e821a`/`505dbe5`/`9adbb98`; 2.2 landed at `3bbc28c` |
| C2 | master plan | Physical fixed-pair subset-exchange observation square | VERIFIED (prior) | `PhysicalFixedPair.physicalFixedPairKernel_obsAlloc_square` |
| C3 | master plan | Heterogeneous runs; terminal-error theorems | VERIFIED (prior) | `HeterogeneousSchedule.obsAlloc_compList`, `heteroRun_tv_le`, `physicalPileProtocol_tv_le_telescopeBound_add_marginal` |
| C4 | master plan | Exact-TV budget / 66-riffle certificate | VERIFIED (prior) | `RandomCutSchedule` / `CommanderBridge` unconditional 66-riffle; audit at `11033f1` |
| C5 | master plan | Position-swap commuting square + bound | VERIFIED (prior) | `PositionSwapCommute` |
| C6 | master plan | Capacity-changing transfers, conditional law | VERIFIED (prior) | `IndexedTransfer`, `TransferSlot`, `TransferBridge`, `TransferUniformLaw` |
| C7 | master plan | Bounded optimizer (fixed 3-exchange family) | **DONE** | `Optimizer.lean` bounded 3-exchange family (fixed k=25) + mixed-family search (task 4, OPTIMIZER-MIXED row) |
| C8 | master plan §2 | Final documentation + exports | **DONE** | README/findings/problem/literature/study_course/popular_communication/measurement/agent_handoff refreshed at final SHA (tasks 10.1-10.4) |

## C. Literature core — L0–L6

| ID | Source | Obligation | Status | Evidence |
|---|---|---|---|---|
| L0 | handoff §L0 | Manifest/attribution; crosswalk | VERIFIED (prior) | `docs/related_work/`, `references.bib`; refresh at closure |
| L1 | handoff §L1 | Operational 43-riffle | VERIFIED (prior) | `RiffleSchedule.riffleSchedule_22_21_cost_and_certificate` |
| L2 | handoff §L2 | Lift/disintegration/shell/finite pre/post | VERIFIED (prior) | 2026-11-29 matrix rows L2a–L2d; `FiniteDeck/Redistribution.lean` |
| L2d-multi | handoff §L2d | **Deterministic fixed-cut protocol** (not random-size) | **VERIFIED — in-scope deliverables landed; generic list identity landed (residue attribution corrected 2026-12-06)** | `FiniteDeck/DeterministicFixedCut.lean` lands the ordered-deck deterministic fixed-size cut (`fixedCutDeck`/`deterministicCutKernel`/`fixedCutEquiv`), its exact laws (involution at deck/law level, injectivity, uniform-law preservation, TV invariance — no entropy injected), the concrete 99-card specialization `deterministicFixedCutKernel99`, and the four-phase costed 99-card protocol: 187-riffle minimal (three `(24,23)` + one `(23,23)`, budget `< 1/1000`) and 188-riffle balanced (`< 1/1000`) schedules with `3 * c_cut + r * c_riffle` cost exports. `MultiPhaseTelescope` (generic over per-phase deterministic cut D) supplies the legal multi-phase composition (`protocol_tv_le_telescopeBound`) and the projection lower bound (`actualProtocol_tv_ge_projection`, `finiteProtocol_tv_ge_projection`) for deterministic cuts. **Landed (task 3.2)**: `FiniteDeck/IdealResetCut.lean` (aggregator-wired, sorry-free, standard axioms) — allocation-preservation of the ideal reset (`apply_sourceIdealResetKernel_map_obsAlloc`), the exact mass identity (`apply_sourceIdealResetKernel_mass_eq_fiberCard_inv_mul_marginal`), idempotency (`sourceIdealResetKernel_idempotent`), uniform-stationarity (`uniformDist_apply_sourceIdealResetKernel`), the exact reset-before-cut law `U D_i H = U` (`uniformDist_deterministicCut_then_idealReset`) with its repeated form (`uniformDist_deterministicCut_then_idealReset_repeated`). Pre/post and repeated-cut comparison: the law before the cut and after the reset are both uniform, so the protocol is idempotent at the law level. **Residue corrected (2026-12-06)**: the deeper deck-level identity `U D_i H = Q_i U` was proved in `FiniteDeck/IdealListIdentity.lean` (arbitrary-list form `H;D1;H;...;Dq;H = O;Q1;...;Qq;U`); the earlier research-residue attribution was incorrect (see the R1 row). The in-scope deliverables (execution laws, exact reset-before-cut law + its pre/post/repeated forms, projection lower bound, multi-phase composition, 187/188 costed protocol) are landed. |
| L3a/b | handoff §L3 | Shifted subset counts; Eulerian recurrence | VERIFIED (prior) | `card_admissible_seq`, `countDesc_eq_semanticDescentCount` |
| L3c | handoff §L3c | Exact TV + oriented physical kernels; 43/32/17 witnesses | VERIFIED (prior) | `EulerianBridge`, `ExactTV`, `LabelFiberCount`, `DirectBaseline`, `RiffleSchedule`; aggregator-wired (`Shufflemath.lean:107`) |
| L4 | handoff §L4 / contract §3 | Bounded optimizer incl. selection + cost/frontier | **VERIFIED** | C7 (bounded family) + OPTIMIZER-MIXED row (mixed-family search) |
| L5 | handoff §L5 | Projection bounds + biased IID | VERIFIED (prior) | `PreResetProjection`, `PhysicalBiasedBridge`, `ProjectedBound`; §4.4 refuted (documented counterexample) |
| L6 | handoff §L6 | Core + audit closure | VERIFIED (prior, to refresh at final revision) | `fba2a79` audit; DirectBaseline audit at `11033f1` |

## D. Wider research program — R1–R5 / G9

| ID | Source | Obligation | Status | Evidence |
|---|---|---|---|---|
| R1 | master plan §2 / contract §2 | Deterministic cut/resplit protocol, original practical operation: exact ideal reset-before-cut law; finite local perturbation; compare to uniform subset exchange; nontrivial concrete guarantee + actual cost | **VERIFIED — in-scope deliverables landed; generic list identity landed (residue attribution corrected 2026-12-06)** | `FiniteDeck/DeterministicFixedCut.lean` (aggregator-wired): exact execution laws landed (involution, uniform preservation, TV invariance), four-phase 187/188-riffle costed protocol with `< 1/1000` collision-sum budget + cost export (`3 * c_cut + 187/188 * c_riffle`), concrete 99-card instantiation (`deterministic99_minimal_protocol_cost` / `_balanced_protocol_cost`). `MultiPhaseTelescope` supplies the multi-phase composition + projection lower bound generic-over-deterministic-cut. `precutDestAllocLaw_mass` (Redistribution.lean) pins the exact pre-cut allocation law for ANY deterministic cut D. Exact-rational companion: `experiments/deterministic_cut_laws.py` + `tests/test_deterministic_cut_laws.py` (7 tests) — involution TV=0, uniform-law preservation TV=0, pre/post membership TV=1, different-k TV=1. Comparison surface: `experiments/comparison_table.py` — the 187/188 deterministic fixed-cut witness alongside the four Commander witnesses + the mixed family, with break-even per epsilon. **Landed (task 3.2)**: `FiniteDeck/IdealResetCut.lean` (sorry-free, standard axioms) — allocation-preservation of the ideal reset (`apply_sourceIdealResetKernel_map_obsAlloc`), the exact mass identity (`apply_sourceIdealResetKernel_mass_eq_fiberCard_inv_mul_marginal`), idempotency (`sourceIdealResetKernel_idempotent`), uniform-stationarity (`uniformDist_apply_sourceIdealResetKernel`), the exact reset-before-cut law `U D_i H = U` (`uniformDist_deterministicCut_then_idealReset`) with its repeated form (`uniformDist_deterministicCut_then_idealReset_repeated`). The deterministic-cut pre/post and repeated-cut comparison: the law before the cut and after the reset is uniform, and the protocol is idempotent at the law level. **Residue corrected (2026-12-06, task 7 of goal `20261205193012-08s885`)**: the earlier attribution of the deeper deck-level identity `U D_i H = Q_i U` as open research residue was INCORRECT — the independent review (`2026-12-05-independent-completion-review-345139a.md`) shows it follows algebraically from the existing observation square + fiber-law recovery, and semantic-acceptance §2 requires it as a fixed obligation ("prove them, don't assume them"). Landed: `Shufflemath/FiniteDeck/IdealListIdentity.lean` (aggregator-wired, standard axioms): `CutPick` (legal heterogeneous fixed-position picks), `sourceIdealResetKernel_eq_obs_fiberLaw` (`H = O;U`), `cutPick_obs_square` (`H;D;O = O;Q` at the pick interface), `idealCutListKernel_eq_obs_exchangeMid_fiberLaw` — the arbitrary-list identity `H;D1;H;...;Dq;H = O;Q1;...;Qq;U` with the empty list equal to `H`, and `cutListSwapKernel_tv_eq` (zero TV error from the D steps: each swap kernel is a deck bijection). The module docstring records why intermediate resets cannot be deleted; the concrete 99-card certificate `deterministic99MinimalList_cost_and_tv` remains the instantiated physical-vs-ideal comparison with the row telescope. The in-scope deliverables (execution laws, exact reset-before-cut law, pre/post + repeated-cut comparison, projection lower bound, multi-phase composition, 187/188-riffle costed protocol + fair comparison vs the random-exchange/Commander witnesses) are landed and tested. |
| R1-STD2026-12-04 | `docs/standards/semantic-acceptance-bar.md` (task-1.3 standard bar) | Executable canonical deterministic-cut protocol: `deterministic99MinimalList` + `deterministic99MinimalList_spec` + `deterministic99MinimalList_cost_and_tv` + `fixedPositionSwap_afterReset_obs_square`; concrete contiguous-cut refinement; two-phase bound; q3/repeated-list ideal proof for arbitrary start law | **VERIFIED — consumer green 2026-12-05** | 2026-12-04 session. Landed (sorry-free, standard axioms, aggregator-wired): `Shufflemath/FiniteDeck/FiberTransposition.lean` — `fixedPositionSwap_afterReset_obs_square` (obs-square commuting square, allocation-level, matching-independent: physical swap of a fixed position pair commutes through the ideal reset to the fixed-pair kernel at the allocation level). `Shufflemath/FiniteDeck/DeterministicFixedCut.lean` — canonical list `deterministic99MinimalList` + spec (`deterministic99MinimalList_spec`) + cost (`deterministic99MinimalList_cost`) — TV-bound half deferred *in that session* (superseded 2026-12-05). Root `Shufflemath.Deck` shim fix (`[main] 52ac813`) — root `Deck` API now matches the FiniteDeck canonical form; consumer `dev/operator_acceptance/DeterministicContract.lean` now shows only the missing `deterministic99MinimalList_cost_and_tv` export (spec + square compile sorry-free). **Contiguous-cut refinement landed 2026-12-04** (`Shufflemath/FiniteDeck/DeterministicCutCertificate.lean`, standard axioms, trio-only, aggregator-wired): `contiguousPicks` (the lower/upper block position sets as two-pile `physicalPick` values), `contiguous_obsOwner_eq` (owner classification: arbitrary-matching `physicalSwapEquiv` and the contiguous `twoPileSwap` send a position to the same pile), `fixedCut_obsAlloc_eq_physicalSwap` (deck-level `obsAlloc` equality), `fixedCut_obsAlloc_fn`, `fixedCut_afterReset_obs_square` (the obs-square at the contiguous cut), and `deterministicFixedCutKernel99_25_afterReset_obs_square` (the same identity at the production kernel `deterministicFixedCutKernel99 25` — the concrete contiguous position swap used by the canonical list). **Missing in that session** (superseded 2026-12-05): TV bound `TV < 1/1000` for the canonical list for all nonnegative costs, i.e. `deterministic99MinimalList_cost_and_tv` (standard: finite perturbation = sum of four local collision budgets; ideal residual = q3 for three size-25 exchanges — needs the repeated-list ideal proof (H;D1;H;...;Dq;H = O;Q1;...;Qq;U) + arbitrary-start-law transport; standard explicitly defers both as requiring evidence even after the consumer compiles; `fourPhaseCutBudget_minimal_lt_thousandth` supplies only the scalar sufficient bound, not the kernel-level TV). Landed 2026-12-05 (session 2026-12-04 finish candidate): physical-vs-ideal telescope (`deterministic99MinimalList_physical_vs_ideal_tv_le`, f247aea) — for every start law μ, the physical kernel composition is within `3 * pileTelescopeBound … (24,23) + pileTelescopeBound … (23,23)` TV of the ideal-composition kernel — via per-phase physical-vs-ideal bound + ideal Dobrushin contraction + per-cut TV invariance (cuts are bijective permutations). Ideal side landed via H;D;H = L, L;H = L (obs-square + membership forget injectivity + `physicalCut_forget_pushforward`), giving `deterministic99IdealList_apply_eq_run` (the four-phase ideal list equals three iterations of TerminalReset.L for any input law) and `deterministic99IdealList_tv_le_q3` (ideal side ≤ q3 via `TerminalReset.ideal3_anyDeck_tv_le_q3` — same q3 constant as Gate 6, no new mixing theorem). `deterministic99MinimalList_cost_and_tv` assembles cost (95*c0+92*c1+3*cCut) AND TV < 1/1000 for every deterministic start d (telescope + q3 + exact `norm_num` scalar budget: 3*pileTelescopeBound(24,23) + pileTelescopeBound(23,23) + q3 < 1/1000). Consumer `dev/operator_acceptance/DeterministicContract.lean` compiles all three theorems (`deterministic_list_spec` trio-only; `deterministic_cost_tv` standard axioms + native_decide ax_1_1 from the q3 proof — the documented convention; `fixed_position_cut_square` trio-only); `bash dev/operator_acceptance/run.sh` passes; canonical build green (9106 jobs); 258 Python tests pass; no sorry. |
| R2 | master plan §2 / contract §4 | Exact descent-based GSR TV; exact tables at N=52, 49/50 + representative sizes; compare 43 vs 32 riffles | **DONE** | `experiments/exact_tables.py` (task 5.1) — exact TV tables at N=52/49/50/99 with exact-rational cross-check against the visualization model (`shuffleviz.model.gsr_tv`), 43-vs-32-riffle certificate comparison (both feasible at < 1/1000; 43-riffle collision bound 0.000878583 vs 32-riffle exact product-TV bound 0.000904836). Tests: `tests/test_exact_tables.py` (5). The comparison is also surfaced in `experiments/comparison_table.py` |
| R3 | master plan §2 / contract §4 | Biased labels, cut distributions, correlated/clumpy/tail models; conservative bound + model separation | **DONE** | `experiments/biased_labels.py` (task 5.2) + `tests/test_biased_labels.py` (10 tests) — zero-probability labels (p=0 fibers), p=0/1/degenerate edges, exact identity-mass check (sums to 1), conservative triangle-inequality upper bound over varying passes (sum of per-pass TVs), certified parameter-ball interval bound (TV(p) + n*delta/2). `experiments/cut_size_law.py` (task 5.3) + `tests/test_cut_size_law.py` (8 tests) — normalized finite word law (Vandermonde identity: sum_k wK(k) = 1 exact for N in {4,7,10,20,50,99}), exact Fubini/TV identity (direct wK pushforward = wK-mixture of per-k laws, exact), exact TV between the wK-mixture and the uniform-k mixture (0.266667 at N=5, m=2). `experiments/clumped_sources.py` (task 5.4) + `tests/test_clumped_sources.py` (10 tests) — history-conditional Markov generator (q=1 deterministic, q=0 anti-correlated), order-preserving interleaving (both piles preserve internal order), finite discrepancy bound (TV clumped vs IID, exact), conservative perturbation guarantee (composed TV ≤ source δ, exact). `experiments/robust_bounds.py` (task 5.5) + `tests/test_robust_bounds.py` (12 tests) — parameter sets + mixtures + cost/bound intervals + certified/failure/unknown status + synthetic sensitivity grid. All exact-rational; not Lean theorems. (The Lean ideal reset-before-cut law remains the R1 companion, task 3.2.) |
| R4 | master plan §2 / contract §5 | Measurement and reproducible optimizer: versioned schema, raw/estimate separation, analysis, uncertainty | **DONE** | `experiments/timing_schema.py` (v1 schema + strict validator + synthetic labeled fixtures) + `experiments/timing_analysis.py` (per-action cost, session roll-up, protocol-level predictions, feasibility flags, uncertainty bounds, Markdown/JSON report + CLI) + `docs/timing_study.md` (instructions + input path for real data). **CLI integration (2026-12-04)**: the recommendation CLI consumes the schema-validated rows (`--timing-tsv`/`--timing-csv`) and derives per-step estimates with per-action observed intervals and units; declared cost tables (`--cost-table`) are a separate, mutually exclusive entry point. Tests: `tests/test_timing_schema.py` (20) + `tests/test_timing_analysis.py` (7) + `tests/test_recommend_cli_costs.py` (6). Remaining: the actual human-timing data collection (external input — the validator is wired; no fabricated measurements) |
| R5 | master plan §2 / contract §5 | README/literature/communication: reconcile citations, public tool outputs, CLI, study course update | **DONE** | README (final-system status + contract/ledger pointers), findings.md, lean_plan.md, problem.md, literature.md (clumped-model companion), popular_communication.md (task 8 CLI status), study_course.md (task 9 render status), crosswalk (December 2026 attribution note), agent_handoff.md — docs refreshed at final SHA (tasks 10.1-10.4). CLI: `experiments/recommend_cli.py` (task 8 — cost-table + timing-derived entry points wired, recorded in the CLI section + the RECOMMEND-CLI/OPTIMIZER-MIXED rows) + `experiments/comparison_table.py` (task 12.5) |
| R6 | goal §6 / integration guide §6 | Operator perturbation analysis for imperfect-shuffle models: Tau Ceti Davis–Kahan / Yu–Wang–Samworth applicability; lazy-mixture concrete consumer | **DONE — investigation landed; concrete consumer implemented with an exact bound; deeper ℝ-symmetrization program attributed** | `docs/planning/proof-strategies/2026-12-06-perturbation-applicability.md` — exact TauCeti statements inspected (`Analysis/InnerProductSpace/DavisEigenvalueChange.lean` `le_sum_sq_eigenvalues_sub`; `YuWangSamworth/SinTheta.lean` `sinThetaFrobenius_orderedEigenframe_le`; `SingularVectors.lean` non-symmetric branch), hypotheses recorded (self-adjointness, common inner-product space, spectral separation) and caveats (stationarity ≠ reversibility; nonreversible chains need singular-value/contraction bounds; π-change requires symmetrized-operator comparison). `Shufflemath/FiniteDeck/ImperfectMixture.lean` (aggregator-wired, `f83b4d9`, standard axioms): lazy mixture `Q = (1-η)P + ηI` via `Convexity.convexCombPair` (rows valid by construction); `applyFn_lazyMixtureKernel` (row-expectation convexity); `applyFn_signedMode_lazyMixtureKernel` — the EXACT eigenvalue relation `applyFn Q F_j S = ((1-η)·blEigenvalue N m k j + η)·F_j S` on the signed-pair modes (sharper than the guide's conservative Weyl `2η` route; the guide prefers direct bounds when they suffice); `abs_lazyMixture_factor_le` (`|(1-η)λ+η| ≤ η+(1-η)|λ|`) and the concrete corollary `|applyFn Q F_j S| ≤ (η+(1-η)|λ_j|)·|F_j S|`. Attributed follow-ups (not in-scope obligations): Commander two-equal-negative-mode Davis–Kahan cluster and general Weyl/gap comparison, pending the ℝ-symmetrization infrastructure `Markov.lean` explicitly places out of scope. Does not replace the R3 correlated-source / physical-protocol certificates. |
| G9 | roadmap §5 / contract §4 | Higher-mode spectral/mixing diagnostics | **VERIFIED — tasks 6.1-6.3 landed; higher-mode identification completed 2026-12-06; gap/mixing-time residue attributed** | `experiments/spectral_first_mode.py` (task 6.1) + `tests/test_spectral_first_mode.py` (7 tests) — exact closed-form first-mode factor (matches the Commander pin k=25 ↦ -1/98), exact minimizing-exchange count for arbitrary pile configs, exact per-exchange sensitivity table. `experiments/spectral_higher_mode.py` (task 6.2) + `tests/test_spectral_higher_mode.py` (8 tests) — first-mode eigenfunction identity verified at every admissible state (small N=6,9 + the Commander specialization), finite spectral comparison (row-stochasticity, weights nonnegative), synchronous-coupling convergence (marginal TV decays geometrically in the displayed configuration; not claimed to be controlled by the first eigenmode — λ₁ = 0 does not imply one-step mixing). `docs/planning/research-questions-g9.md` (task 6.3) — full attribution: established first-mode identity + higher-mode identification (completed 2026-12-06) vs spectral-gap/mixing-time research items (stated as research questions, not placeholders). **2026-12-06 — higher-mode identification RESOLVED:** `FiniteDeck/SignedPairEigenfunction.lean` proves the microscopic eigenfunction identity `applyFn (subsetExchangeMembershipKernel p) F_j S = blEigenvalue N m k j * F_j S` for every mode (`applyFn_signedMode_eq_blEigenvalue_mul`, `4f80ffe`) and the iterated eigenvalue-power form `applyFn_iter_signedMode` (`ddab649`); the Commander ladder `blEigenvalue 99 50 25 1..4 = -1/98, -1/98, 36/112847, 36/112847` is pinned in `BernoulliLaplaceSpectrum.lean` (`03d78f4`; via `Nat.choose_eq_factorial_div_factorial` + the norm_num factorial plugin, standard axioms only), matching the independent oracle `dev/tauceti-integration/check_spectrum.py` (PASS, 566 configurations; nonconstant rho = 1/98, absolute gap = 97/98). Remaining open-ended (2026-12-10 refresh): symbolic identification of the maximizing mode, the coupling-tight convergence constant, and the per-start tight mixing-time profile — the worst-case mixing time is now bounded from both sides in compiled Lean (`blProjectedMode_worst_tv_ge`, `bl_tv_mixing`), the finite exact spectral radius is pinned (`blSpectralRadius`, eight-card + Commander), and ladder dominance is REFUTED by the compiled 8-card counterexample — attributed in `docs/planning/research-questions-g9.md`; in-scope items (first-mode lower bounds, eigenfunction identities, eigenvalue powers, pinned Commander ladder, oracle checks) are landed and tested. |
| MIXED-SOUND | guide 2026-12-07 §4 / WO4 (certified mixed optimization) | Exact executable-to-semantic equality for `chainLaw`/`reducedChainTV`; literal physical list of sampled exchanges + local riffles with certified budget sound; arbitrary-pile / original-owner histogram generalization | **VERIFIED — Commander 99-card domain VERIFIED; arbitrary-pile representation landed (`a02661c`); executable profile bridge to guarded quotient mass landed (`0298bca`); destination row mass landed (`5cf288f`); list-based schedule evaluator + one-step semantic bridge landed (`32ccf57`); executable export driver + Python cross-check landed (`15ddb82`); §3b witness landed (`fab3dec`, docstring `5143cb6`); candidate selection landed (`4b98c47`) — all row obligations landed; the `WitnessSelection.lean` selection API was subsequently REJECTED by the operator 2026-12-10 (shared external budget) and is quarantined as historical conditional arithmetic — see the OPTIMIZER-REPAIR row; this row's own WO4 obligations remain landed** | WO4a (`Shufflemath/FiniteDeck/MixedChainBridge.lean`, aggregator- and gate-wired): `Represents` invariant; `chainStep_preserves_Represents`; `chainLaw_represents` (executable `chainLaw` = typed `ChainSpec.law` by typed-list induction); `sum_rows_eq_sum_chainProb` + `chainLaw_mass_eq` (exact mass correspondence over `chainStates`); `reducedChainTV_eq_half_abs_sum` (exact TV semantics with the start-legality guard `start_mem_chainStates_iff` + `represents_pointMass_single` for the original-owner r=m start). WO4b (`Shufflemath/FiniteDeck/MixedPhysical.lean` + `Shufflemath/FiniteDeck/MixedPrefixBridge.lean`, aggregator- and gate-wired): literal protocol `mixedPhysicalList c hk` = one cost-1 sampled exchange per `seq` element + `c.r` left / `c.s` right binary riffles (`mixedPhysicalList_eq_exchange_append_riffle`, kernel split `mixedPhysicalList_kernel_split`); unit-cost export `mixedPhysicalList_cost` (`protocolCost = mixedCostProd c`); physical exchange steps identified with fixed-pair membership kernels (`physical_step_membership_square`, `prefix_map_membership`); terminal riffles identified with the schedule composite with TV bounded by the exact reduced chain (`hbridge`, `riffleTV_le_reducedChainTV`, via `FiberDisintegration.tv_lift_isometry`); headline `mixedPhysicalList_sound` (hypotheses `hk : ∀ k ∈ c.seq, k ≤ 49`, `hlegal : ∀ k ∈ c.seq, 0 < k ∧ k ≤ 50 ∧ k ≤ 99 - 50`): TV of the identity-deck law under `kernelOfCosted (mixedPhysicalList c hk)` to `GSR.uniformDist` ≤ `mixedCertifiedBudget c` — the exact product term is preserved (no collision-sum substitution), no fake ideal operations, `rawExchange` not used as a physical step; `mixedPhysicalList_tv_lt_of_feasible` (`mixedFeasibleProd c` ⇒ actual TV < 1/1000 on THAT list). Gates at `9a2ebed`: `lake build Shufflemath` green; `./dev/verify_next_phase.sh` exit 0 (305 Python tests OK; targeted list extended with the three mixed modules at `96103f8`). **Guide §2 (2026-12-09)**: all-start soundness (`MixedAllStart.lean`, `231fc93` - `mixedPhysicalList_sound_allStarts`, `mixedPhysicalList_tv_lt_of_feasible_allStarts`, `mixedPhysicalList_allStart_certificate`: every literal step an action kernel, the start deck transported by the relabeling bijection `deckTransRight`, TV exactly preserved; no reproof, no weakening) and production selection + weighted-cost variant (`MixedSelection.lean`, `91e2d36` - `gBest_production_spec`/`gBest_production_selected` from `gFolds_spec` on the 7,744-candidate domain with `acc = none`, `mixedProdBetter`, `mixedCostProd`, `mixedFeasibleProd`; `gParetoFrontier_production_iff`/`_feasible`/`_certificate`; `WeightedCost` declared nonnegative rational weights, `mixedWeightedCost`, linear-order fold generalization `gFolds_spec_ordered` - same engine, no new optimizer; `mixedPhysicalListW` same literal execution with `kernelOfCosted_mixedPhysicalListW` + `protocolCost_mixedPhysicalListW` + `gBest_weighted_selected`; `mixedWeightedCost_unit` recovers the production cost at unit weights; optimality claimed over certified feasible candidates only). **Arbitrary-pile representation LANDED** (`a02661c`, `Shufflemath/FiniteDeck/ArbitraryPileLift.lean`: typed `PairExchange` steps, `observedRun_block` observation square, `allocTV_eq_histTV`, `arbitraryPile_deck_certificate` with conservative pile telescope, `arbitraryPile_protocol_cost`; gate green). **Executable profile bridge LANDED** (`0298bca`, `Shufflemath/FiniteDeck/ExecutableProfile.lean`, aggregator- and gate-wired): bounded profile domain `Fin c → Fin (k+1)` filtered by sum `k` and componentwise table bounds (mirrors `experiments/histogram_protocol.py` `transition_row`, no permutation enumeration); `execLandingSet_sum_eq_guardedNumeratorSum` replaces the image-sum of `fixedPairQuotientMass_eq_guardedNumeratorSum` with the executable landing set via dependent `Finset.sum_bij` (pick representatives proof-only through `pickProfileFamily_card_eq_guarded`; missing image terms would carry numerator zero); `execQuotientMass_eq_fixedPairQuotientMass` closes the identity; `tableFeasible` ↔ `ReachObs` both directions via `feasibleTable_reachableHist`; `#eval`-verified computable Rat arithmetic, no kernel axioms. **Destination row mass LANDED** (`5cf288f`, `ExecutableProfile.lean`: `fixedPairQuotient_at` + `fixedPairKernel_mass_choose` identify each destination row mass with the fixed-pair quotient kernel row mass). **List-based schedule evaluator + one-step semantic bridge LANDED** (`32ccf57`, `Shufflemath/FiniteDeck/HistogramProtocol.lean`, aggregator- and gate-wired: `tableObs`/`tableOf` bijection, `execDestinations`/`execStepRowOf`/`execMergeRow`/`execMergeAll` + `tableProb`/`psMassSum` sparse readers, `execQuotientMass_eq_mass_tableObs`, `map_sum_eq_univ_sum`, and the one-step correspondence `execStepRows_represents_step`); **executable export driver + Python cross-check LANDED** (`15ddb82`, `dev/export_histogram_protocol.lean` + `tests/test_histogram_protocol_lean.py`: a fully computable Lean mirror of `experiments/histogram_protocol.py` — recursive profile enumeration, state-by-state propagation, factorial stationary mass — run via `lake env lean --run` and cross-checked value-for-value against the production API on 3+ piles/3+ colors, `k = 0`, zero categories, a zero-count column, repeated destinations, propagation, and stationary mass; 10 new tests, suite 315 OK). **Landed (2026-12-10)**: candidate selection over a declared finite domain of ordered legal pair exchanges + per-pile riffle counts (working-size/RNG/cost policies; search cutoffs = incomplete search, not global infeasibility) — `WitnessSelection.lean` (`4b98c47`): `witnessDomain`, `wFeasible`, `witnessSelection_spec`/`witnessSelection_selected`, `witnessSelection_none_incomplete` + `witness_not_in_small_domain`, `witnessCandidate_cost_eq_protocolCost`; and the §3b witness instantiation (N=6, caps (2,2,2), original-owner colors; `[(0,1,1),(0,2,1),(1,2,1)]`×4 = 12 sampled size-one exchanges + 14 binary riffles in each of the three piles = 42; unit cost 54; exact allocation TV `8191/11796480`, conservative budget `8191/11796480 + 3/16384 = 10351/11796480 < 1/1000` — oracle-confirmed in `dev/qwen-hints/2026-12-09/check_remaining_identities.py`, first passing prefix 12) — `WitnessSixCard.lean` (`fab3dec`, docstring `5143cb6`): `witness3b_deck_certificate` (TV ≤ 3/16384 + histTV), `witness3b_cost` (54), `witness3b_telescope` (3/16384), `witness3b_hist_tv` (half-sum form, oracle evaluates to `8191/11796480`). The schedule-level executable bridge to the §3b `histTV` (`32ccf57` residue) is closed by the executable-step nodup/feasible destination-key preservation (`b15b720`, `7601801`), the schedule-level `RepresentsTables` correspondence (`f792287`) and its point-mass base case (`43313eb`), instantiated at the witness by `w_compList_tableLaw` + `w_readout_mass` + `witness3b_stationary_mass`. |

## E. Software/product surfaces

| ID | Obligation | Status | Evidence |
|---|---|---|---|
| OPTIMIZER-MIXED | Mixed-family optimizer: ordered lists of exchange pairs/sizes, variable counts, local riffles, distinct operation classes, costs + feasibility; finite declared search limits; arbitrary finite N/pile configs; state-carrying exact reduced-chain propagation (reuse `g4MacroIntertwining` + C1 histogram quotient); no restart of reduced state; generalize selection fold to actual candidate type (coverage, feasibility, empty-case, min certified cost, Pareto non-domination, exact rational certificates); integrate into maintained production experiments/CLI; example domain k=24,25,26; 0..4 exchanges; 16..23 local counts (7,744 candidates) or comparable; ≥2 cost scenarios that change preferred candidate; mixed-k + non-Commander examples | **DONE** | `Shufflemath/FiniteDeck/MixedChain.lean` (state-carrying exact reduced-chain propagation, no restart) + `Shufflemath/FiniteDeck/MixedOptimizer.lean` (selection fold generalized to actual candidate type: enumeration coverage, feasibility, empty-selection, min certified cost, Pareto non-domination, exact rational certificates) + `experiments/optimizer_mixed_search.py` (production enumeration: k=24,25,26, 0..4 exchanges, 16..23 local counts → 7,744 candidates; ≥2 cost scenarios — unit and weighted — that change the preferred candidate: unit picks (25,25,25)@16/16 vs weighted picks (24,24,24)@16/16; non-Commander smoke example N=12,m=6, k=2,3, 0..4 exchanges, rectangle 12..17) + `tests/test_optimizer_mixed_search.py`. Integrated into the CLI: `experiments/recommend_cli.py` (task 8 — now with validated declared cost tables and timing-derived cost entry points, `--cost-table`/`--timing-tsv`/`--timing-csv`) + `experiments/comparison_table.py` (task 12.5). Note: the ≥2-cost-scenarios-that-change-preferred-candidate obligation is witnessed by unit vs weighted scenarios (unit picks (25,25,25)@16/16, weighted picks (24,24,24)@16/16); the same obligation does NOT generalize to cost tables over the full frontier — see the RECOMMEND-CLI row finding |
| OPTIMIZER-REPAIR | Operator rejection 2026-12-10 (HIGH, `docs/planning/reviews/2026-12-10-operator-rejection-acceptance-checks.md`): legacy `WitnessSelection.lean` `wFeasible` supplied one externally supplied histogram budget for every schedule, so the zero-exchange counterexample `{seq := [], r := (13,13,14)}` was accepted at cost 40 with actual histTV 89/90. Binding contract: fail-first acceptance checks BEFORE repairs; per-candidate certified budgets (no externally supplied budget); operational soundness for EVERY accepted candidate; generalized candidate interface; zero-exchange regression; operator frame review 2026-12-11 (`docs/planning/reviews/2026-12-11-operator-frame-review-b0f1807.md`): genFeasible enforces GenFrame + per-step legality + maxK locally; same-candidate/same-semantics identity across production predicate ↔ selection theorem ↔ physical soundness theorem; cost correspondence incl. weighted costs and Pareto; executable selected result on a manageable non-Commander domain; then close the reopened finite-model obligations O1–O5 | **IN_PROGRESS** | **Quarantine (2026-12-12)**: `Shufflemath/FiniteDeck/WitnessSelection.lean` is RETIRED as an operational optimizer and quarantined as historical conditional arithmetic — it uses a shared external budget per schedule, must not be exposed for recommendations, and is preserved unchanged solely as fail-first defect evidence (`dev/acceptance_20261210/check_witness_optimizer.py` `driver_current` branch, non-gating, historical; `fail_first_evidence.txt`). The repaired operational optimizer is `Shufflemath/FiniteDeck/GeneralOptimizer.lean` (Piece A `68297a2` original-owner frame + legality checks; Piece B `efdba45` genFeasible = GenFrame ∧ length bound ∧ per-step legality ∧ maxK ∧ r-bound ∧ per-candidate `genCertifiedBudget < eps`, decidable and evaluable without domain scans, `genFrameBool` consumer passes `dev/operator_acceptance_20261211/check_frames.py --lean`; Piece C `6db952d` structural domain-coverage iff (`genDomain_mem_iff`, induction over enumerators — the (12,1,14) domain is ~3.3e16 candidates, no enumeration) + selection (`genBest_spec`, `gen_best_selected_sound`); Piece E `6bede2f` repaired-contract consumer `dev/acceptance_20261210/consumers/optimizer_repair.lean` compiles and `check_witness_optimizer.py` exits 0 — all P1–P5 repaired-contract checks PASS, witness pinned `10351/11796480 < 1/1000`, zero-exchange rejected, budgets differ for equal riffles/different sequences). **Piece D landed (2026-12-12/13)**: D1+D2 (`cc1b4be`, `GeneralOptimizer.lean`) — for every step-legal candidate the declared cost and the weighted cost at arbitrary nonnegative rational weights are exactly the `CostedKernel.protocolCost` of the candidate's literal physical protocol (`gen_physical_cost`, `gen_physical_cost_weighted`, via `arbitraryPile_protocol_cost` and `genPairExchanges_length`); the weighted selection fold inherits the MixedSelection rational-cost framework (`genBest_weighted_spec`, `genBest_weighted_nonempty`, unit-weight recovery `genWeightedCost_unit`, Pareto corollaries `genPareto_feasible`/`genPareto_nondominated`). D3 (`Shufflemath/FiniteDeck/GeneralSearch.lean`, aggregator- and gate-wired) — proven zero-exchange removal (`gen_zeroRemove` and its ten-lemma chain: every exchange schedule has a zero-free subsequence with the same table law and no greater length; no pruning is ever justified by a prefix's TV size) and the executable two-pile six-card instance at cutoffs (maxLen, maxK, maxR, eps) = (8, 1, 14, 1/1000): `twoPileGenConfig` (N=6, piles (3,3), color-pinned, frame checked), the proven-filtered reduced domain `twoPileReduced` (511 zero-free sequences × 6 telescoped riffle vectors = 3,066 candidates, `twoPile_reduced_length` pinned), `twoPile_reduce` (every feasible full-domain candidate of the 19,660,725-candidate domain has a reduced counterpart of no greater cost — proven reduction, no unverified pruning), and `twoPile_selected` (the `gBest` selection over `twoPileReduced` is feasible, has cost ≤ every feasible full-domain candidate, and its physical kernel drives TV < 1/1000 from every start deck). Executable demonstration `dev/two_pile_search_driver.lean` (`lake env lean dev/two_pile_search_driver.lean`, ~70s): selects `(8 exchanges, r = (14,12), cost 34)` — the oracle optimum for the cutoff — with the selected candidate's own certified budget `388586611/391820820480 ≈ 9.917e-4 < 1/1000`; `check_frames.py --lean` passes at this revision; `lake build Shufflemath` green with the module wired at `Shufflemath.lean` and both repair modules in the `verify_next_phase.sh` targeted list. **O5 landed (2026-12-13)**: `Shufflemath/FiniteDeck/BalancedPeriodic.lean` (aggregator- and gate-wired; `Dist.run` dot-notation alias added in `Shufflemath/Finite.lean` for the consumer API) — the `k=2` full exchange on `Membership 4 2` is the deterministic membership complement (`periodic_deterministic`, `periodic_two_step` two-step identity: disconnected two-cycles); the uniform law is stationary (`periodic_uniform_stationary`); from a point mass the TV to uniform is `5/6` at EVERY time (`run_periodic_pointMass`, `periodic_tv_point_mass`) — stationarity does not imply convergence; the `k=1` one-card cross-pile swap contrast `swapKernel421` has exactly four outcomes each of mass `1/4` (`swap_total`, `swap_three_cycle` exhibits the odd cycle `{0,1} → {0,2} → {0,3} → {0,1}`, aperiodic) and a positive minorization at power `m = 2` with `alpha = 3/4` (`swap_minorization_some_power`: every two-step mass ≥ `1/8 = alpha · (1/6)`), proved BEFORE any spectral constants are sought; the typed consumer `dev/acceptance_20261210/consumers/periodic_control.lean` compiles at this revision and all O5 arithmetic pins in `check_obligations.py` pass. **O3 landed (2026-12-13)**: `Shufflemath/FiniteDeck/PositiveMinorization.lean` (aggregator- and gate-wired; `Dist.apply` abbrev added in `Shufflemath/Finite.lean`, plus a documented application-form `Dist` name-disambiguation shim there — a `macro_rules` rewriting bare `Dist (...)` to the fully qualified `Shufflemath.Dist (...)`, because Mathlib's topology `_root_.Dist` distance class coexists in the environment of every file importing Mathlib tactic/convexity files and made bare `Dist` ambiguous in the frozen consumers; meaning-preserving: field notations `Dist.tv`/`Dist.mass`/`Dist.run` are untouched and Mathlib distance appears nowhere in this repository) — positive minorization for the binary stable-sort kernel `aShuffleKernel N a` (action of the inverse-GSR pull law): the `eta`-mixture `minorizationMixture` of the sort kernel with the residual uniform-action kernel has the uniform law stationary (`mixture_stationary`) and every row pointwise ≥ `alpha·U` (`minorization_kernel_ge`, via `pullLaw_atom_bound` from `Nat.choose_le_choose`/`Nat.choose_self`), with `alpha = eta·N!/a^N ≤ 1` automatic from `N! ≤ N^N ≤ a^N` (`minorizationAlpha_le_one`); one-step and t-step contraction `tv (run K t mu) U ≤ (1-alpha)^t · tv mu U` (`one_step_contraction`, `tv_run_le_of_row_minorization`, `minorization_contraction`); instance N=a=3, eta=1/2: `alpha = 1/9` (`minorization_instance_alpha`) and one-step TV from a point mass ≤ `20/27` (`minorization_instance_one_step`); the typed frozen consumer `dev/acceptance_20261210/consumers/positive_minorization.lean` compiles UNMODIFIED at this revision and all O3 arithmetic pins in `check_obligations.py` pass. **O1 landed (2026-12-14)**: `Shufflemath/FiniteDeck/BiasedHistories.lean` (core `b153ffb`; Consumers section completed this revision; aggregator- and gate-wired) — newest-first lexicographic history product over `T` passes of ACTUAL stable sorts with per-pass label laws `pList`; per-card histories are iid with single-card law `∏_t p_t(h_t)` (reindexing via `biasedLabels_mass`: the fresh iid label vector pulled back through the current permutation is again product law conditional on that permutation); composition identity `biasedHistories_comp_pullLaw` equates the multi-pass rank law `biasedMultiRankLaw` obtained by iterating the actual stable sorts with the iid-history-product rank law `biasedHistoryRankLaw` (totalized for the degenerate case); the fixed-pair collision probability is exactly the collision product `∏_t Σ_a p_t(a)²` including zero-probability labels (`biasedPairCollisionProb = biasedCollisionProd`, `biasedCollision_prob` via `sum_pi_factor`); TV bound `biasedRankLaw_tv_le_collision : tv ≤ min (1) (choose(N,2) · ∏_t Σ_a p_t(a)²)` through the bad-mass union bound (`histRankLaw_tv_le_badMass`, `histBadMass_le_pair_collision`); the refuted projected bound is not reused and the fair-GSR target is not confused with the uniform full-permutation target. The typed consumer `dev/acceptance_20261210/consumers/biased_histories.lean` compiles at this revision and the full `check_obligations.py` gate passes (all five consumers, exit 0). **Recorded fixture correction (annotation-only)**: the consumer's value-position example for `biasedMultiRankLaw` carries a `noncomputable` annotation; this is a codegen-only correction with the type, value, and contract unchanged — exhaustive probes on the pinned toolchain (`leanprover/lean4:v4.37.0-rc1`) show every construction of a `Dist` (= `Convexity.StdSimplex Rat`) value routes through noncomputable `Finsupp` machinery (`Finsupp.single`, `mapDomain`, `equivFunOnFinite`, `instAddCommMonoid`, `StdSimplex.map`, `Dist.ofFun`, `Dist.pointMass` all noncomputable; Mathlib's `Data/Finsupp/*.lean` are `noncomputable theory`), so no term of type `Dist _` is compilable and the example's codegen requirement cannot be met by any mathematically correct definition; Lean's own `dependsOnNoncomputable` diagnostic prescribes this annotation. Same class of recorded, semantics-preserving consumer correction as the namespace-only `Dist` qualifications. **O4 defect repair landed (2026-12-14)**: `Shufflemath/FiniteDeck/RobustControl.lean` — the operator-flagged perfect uniform reset is removed together with its zero-TV theorems (`fairFullDeckGSR4_apply_eq_uniform`, `mass_fairFullDeckGSR4`, `mass_apply_fairFullDeckGSR4`); the repaired `fairFullDeckGSR4` is the permutation-action kernel of the fair binary stable-sort pull law (`fairFullDeckGSR4Labels 2 = permutationActionKernel (BinaryStableSort.pullLaw 4 2)`), an actual finite GSR acting on the current deck arrangement, with the `a`-label family `fairFullDeckGSR4Labels` for the other pins. Row-TV chain: `fair_gsr_row_tv_eq_pullLaw_tv` (right multiplication by a fixed deck is a bijection — `Dist.tv_map_eq_injective` + `GSR.map_bijective_uniformDist`) → `fair_gsr_row_tv_scalars` via `EulerianBridge.localTV_eq_tv_pullLaw` (the E.4 bridge) → `decide`-verified scalar pins (`localTVNum`/`localTVDen 4` at `a = 2, 4, 8, 16`: `384/768`, `3456/12288`, `28416/196608`, `228864/3145728`) → the four independently verified exact row-TV pins `fair_gsr_row_tv_a2 = 1/2`, `fair_gsr_row_tv_a4 = 9/32`, `fair_gsr_row_tv_a8 = 37/256`, `fair_gsr_row_tv_a16 = 149/2048`. `robust_recovery` is rebuilt at `δ = 1/2` (not the reset's `0`): `FiniteKernel.apply_comp`/`apply_pointMass` reduce the composed start to `apply (robustFourCardKernel x) fairFullDeckGSR4`, `KernelReset.apply_tv_of_row_bound` lifts the exact row bound, and the constant-uniform application is uniform by mass-wise extensionality (`Convexity.StdSimplex.ext` + `apply_mass` + `Dist.sum_mass`). Typed regression controls: `fairFullDeckGSR4_ne_uniform_reset : fairFullDeckGSR4 ≠ fun _ => GSR.uniformDist (Deck 4)` and `fair_gsr_no_zero_row_bound : ¬ (∀ y, Dist.tv (fairFullDeckGSR4 y) (GSR.uniformDist (Deck 4)) ≤ 0)` — each provable only because the kernel is a real finite GSR with exact row TV `1/2`, so re-substituting a perfect uniform reset would make the `1/2` pin false and fail the build. The frozen consumer `dev/acceptance_20261210/consumers/robust_certificates.lean` compiles UNMODIFIED at this revision (the single-argument signature `fairFullDeckGSR4 y` is preserved); `lake build Shufflemath` green; the full `check_obligations.py` gate passes (all five consumers, exit 0). The module's other O4 obligations (actual-TV pin `1/3`, product pins `33/1024`/`1123/3072 < 2/5`) are untouched. **O2 connection landed (2026-12-14)**: `Shufflemath/FiniteDeck/CorrelatedCutFirst.lean` — the sequential remaining-count reference process is now a first-class object and is proven equal to the uniform fixed-cut reference. `refWordMass n l` is the forced-tail reference word mass recursion with remaining-count LEFT probability `refPl l' r' = l'/(l'+r')` (never a constant `p`; well-founded recursion mirroring `cfWordMass`, current-step factor). Closed form `refWordMass_eq` (strong induction on word length; head-bit split via `onesCount_split_head` + `dropHead_eq_succ`; tail-count bookkeeping): every word whose LEFT count is `lcount` gets mass `lcount!·(n-lcount)!/n!`, every count-mismatched word gets `0`; the boundary cases are the indicator laws `allZero`/`allOne` (card↔allZero/allOne helper equivalences). `ref_factorial_eq_invChoose : l!·r!/(l+r)! = 1/C(l+r,l)` (from `Nat.choose_mul_factorial_mul_factorial`) converts the closed form to the reference path probability. Consequence chain: `refWordMass_nonneg`/`refWordMass_sum`/`sum_legalWord_refWordMass` (distributional sanity), the computable word law `refWordLaw` with `refWordLaw_mass` (legal words `1/C(l+r,l)`, illegal `0`), and **the connection itself**: `refWordLaw_eq_uniformInterleaving : refWordLaw l r hl hr = uniformInterleavingWordLaw l r hl hr` (mass-wise extensionality) and, at the ordered-deck level, `referenceProcessKernel` (the remaining-count process interleaving `x ∘ posMap w`) with `referenceProcessKernel_eq_referenceKernel : referenceProcessKernel l r hl hr = referenceKernel l r hl hr` — the sequential remaining-count reference process and the uniform fixed-cut reference kernel are the same kernel. Computable sanity pin `ref_word_pin22` (`native_decide`): at 2+2 each of the six legal words carries `1/6 = 1/C(4,2)` and count-mismatched words carry `0`. The distinction between the sequential process and constant-`p` sources is preserved: `refWordMass` is the remaining-count law, not `cfWordMass` at any fixed `p,q`. The frozen consumer `dev/acceptance_20261210/consumers/correlated_cut_first.lean` compiles UNMODIFIED at this revision; `lake build Shufflemath` green; the full `check_obligations.py` gate passes (all five consumers, exit 0). **Open**: none of O1–O5 remain on this row. The operator's `Dist` macro-removal directive has landed: the global `Dist` application macro is removed from `Shufflemath/Finite.lean` (production modules unaffected — bare `Dist` resolves namespace-locally inside `namespace Shufflemath`), and exactly three ambiguous bare-`Dist` type positions in the frozen consumers are explicitly qualified, recorded as namespace-only corrections: `consumers/biased_histories.lean` (`Shufflemath.Dist (Equiv.Perm (Fin N))` in the multi-pass rank-law example), `consumers/correlated_cut_first.lean` (`Shufflemath.Dist (Fin 4 → Fin 2)` in `cf22Law`), `consumers/positive_minorization.lean` (`Shufflemath.Dist (Deck N)` in `c_contraction`) — each resolves to the same `Shufflemath.Dist` abbrev, no meaning/value/contract change; `robust_certificates.lean` and `periodic_control.lean` untouched; all five consumers compile clean (the `correlated_cut_first` `declaration uses sorry` cascade warnings were downstream of the ambiguity error and are gone); `lake build Shufflemath` green; `check_obligations.py` exit 0, all checks PASS. The only remaining item on this row is final evidence regeneration at the repaired candidate revision. The earlier premise that the remaining consumer failures were "solely the not-yet-created modules" is superseded: module existence was necessary but not sufficient (the O1 example annotation and the O4 semantic defect were additional blockers). |
| MEASUREMENT-SCHEMA | Versioned raw timing/session/protocol schema (action, technique, deck size, layout, k, operations, elapsed units, failures/retries, practice/fatigue, setup, finish, random-size selection/handling); templates + validators; reject invalid/ambiguous; retain raw separately from estimates; synthetic fixtures; timing-study instructions; input path for real data | **DONE** | `experiments/timing_schema.py` (v1 schema + strict validator + TSV/CSV round-trip + clearly-labeled synthetic fixtures) + `experiments/timing_analysis.py` (per-action cost, session roll-up, protocol-level predictions, feasibility flags, uncertainty bounds, Markdown/JSON report + `--report`/`--json` CLI) + `docs/timing_study.md` (instructions + input path for real data). Tests: `tests/test_timing_schema.py` (20), `tests/test_timing_analysis.py` (7). The actual human-timing data collection is an external input (see NOTEBOOK-HONESTY); the validator/input path is wired and ready |
| QUALITY-DATA | Optional quality-data interface (contract §5 bullet 3, semantic-acceptance §6, independent review): validated cut/source words or runs/tails, validity and missingness, normalized fitted/source model or supplied parameter intervals, uncertainty and diagnostics, robust analysis with no actual observations | **DONE** | `experiments/quality_data.py` + `tests/test_quality_data.py` (41 tests): validated TSV schema (word/runs/tails kinds, strict validators rejecting invalid/ambiguous records); exact moment/MLE clumpiness fit `q_hat = 1 - k/sum(L)` for the history-conditional Markov source (`clumped_sources.markov_word_law`), with the geometric run-length relation `E[L] = 1/(1-q)` and censored-tail flags for word observations; DECLARED (never fabricated) uncertainty bands, default full `[0,1]`; supplied-interval validation (`0 <= lo <= hi <= 1`); missingness diagnostics + honest readiness; `robust_q_interval` (supplied > fitted > declared-default priority) and `worst_case_discrepancy` (exact rational worst-case TV over a declared grid); CLI with machine-readable JSON report. No fake human data: synthetic fixtures labeled; the no-data path uses declared defaults, so useful robust analysis exists without photographs or personal measurements. |
| NOTEBOOK-HONESTY | No fabricated human measurements; simulated/assumed inputs labeled | OPEN (discipline) | apply throughout |
| RECOMMEND-CLI | Interactive/CLI recommendation tool (N, pile sizes, operations, cost table, working size, model/param set, epsilon, search limits, RNG policy, uncertainty); ordered physical steps, final recombination, costs, model, exact/upper-bound/empirical status, comparison + Pareto choices, caveats; support 40/52/60/99 examples + arbitrary valid configs; machine-readable report export; end-to-end tests with example timing data + hypothetical cost inputs | **DONE** | `experiments/recommend_cli.py` (task 8 CLI): presets for 40/52/60/99 + arbitrary configs, finite declared search limit, `--synthetic` label (hypothetical — no real measurements), `--report-path` machine-readable JSON export, Pareto frontier, ordered physical steps, final recombination, model/status (exact-model / upper-bound / empirical=unavailable), caveats, working-size constraint, RNG policy. **Cost-table + timing wiring (2026-12-04)**: `--cost-table` (validated JSON cost table via `experiments/cost_table.py`) and `--timing-tsv`/`--timing-csv` (v1-validated raw timing rows via `experiments/timing_schema.py`) are mutually exclusive entry points; the CLI selects the minimum-cost feasible candidate over table/timing-derived costs, propagates declared uncertainty through the reported cost interval, reports timing-derived per-step estimates (median per-completed seconds, never re-emitted raw rows), labels the empirical status honestly (declared table = model parameters, `unavailable`; timing-derived = `estimated`), and records the cost source + digest in the JSON export. Tests: `tests/test_recommend_cli.py` (9) + `tests/test_recommend_cli_costs.py` (6 — two cost tables produce different reported costs/intervals for the same selected candidate; costs match the independent per-step sum; interval propagation; invalid-table and missing-timing loud failures; byte-identical report export). The 40/52/60/99 examples are reported at their own sensitivity-case epsilons (0.05/0.10/0.05/0.001) — a genuinely documented demonstration, not a claim of universal feasibility. **Recorded finding**: in the current framework the feasible frontier is r/s-monotone, so any positive monotone cost table selects the same minimum-step candidate — the two-table optimum flip cannot be witnessed; reported cost/interval differences are the honest witness. |
| COMPARISON-TABLES | Fair comparison of the four Commander witnesses, deterministic fixed-cut witness, alternative feasible splits, mixed family; independently sampled subsets, fixed positional cuts, randomized-size cuts, full-deck GSR as separate actions; actual external randomness policy, working sizes, setup/finish/transition overhead, size-specific costs, declared epsilon; expected vs worst-case cost for random branches; Pareto tables; cost ratio/break-even at 0.01/0.001/0.05; report no-certificate cases honestly | **DONE** | `experiments/comparison_table.py` (task 12.5) — the four Commander witnesses (43/32/66/17, the sampled random-size cut vs the fixed positional cut as separate actions) alongside the deterministic fixed-cut witness (187/188) and the mixed family (unit + weighted scenario, 99-card preset), cost under three declared regimes (equal / exchange-weighted / cut-weighted), break-even per epsilon in {0.01, 0.001, 0.05}, Pareto-frontier evidence (via the CLI), machine-readable JSON export, no-certificate honesty (the CLI reports NOT FEASIBLE with zero feasible candidates). Tests: `tests/test_comparison_table.py` (12). `optimizer_report.py` retains the witnesses-only view; `recommend_cli.py` retains the mixed-family comparison. Setup/finish/transition overhead is intentionally not modeled (no physical time data; the synthetic cost regimes are declared model parameters, not measurements) |

## F. Visualization/education artifacts

| ID | Obligation | Status | Evidence |
|---|---|---|---|
| VIS-RENDER | `visualizations/` — test/lint/preflight, full render of documented decks, slide inspection (numeric/notation/layout/render issues), documented release render/export + handout paths (light/dark), generated media git-ignored, reproducible commands | **DONE** | `make lint`/`make test` green (31 tests incl. tex preflight). Full 155-scene draft render (`make study QUALITY=l PDF=0 JOBS=12`) completed — `renders/shufflemath-study.html` (104 KB) + `shuffmath-study.pdf` (6.2 MB) + 155 per-scene MP4s; `slides-shufflemath-study/` carries per-scene JSON metadata + notes. 6-scene glossary deck rendered in `dark` (default) and `light` — `renders/shufflemath-glossary{,-light}.{html,pdf,handout.pdf}` verified present. Render artifacts intentionally not committed (gitignored `renders/`, `slides-*/`). Reproducible commands recorded in `visualizations/README.md`. |
| OVERLAY | `shufflemath-riffle-title-overlay/` — reconcile unapplied source overlay (likely superseded by in-tree hero scene) | **SUPERSEDED_WITH_EVIDENCE** | Overlay removed as tracked WIP; all its changes (C00TitleRiffleHero hero scene, slanted-packet mechanics, hero deck target) are already in-tree in `visualizations/shuffleviz/slides_classical.py` (hero scene at line 220) and the Makefile (`make hero`); the 155-scene study course renders it. Removed at final gate |
| COURSE | `docs/study_course.md` + `popular_communication.md` — align with final system; no new chapters beyond scope | **DONE** | `docs/study_course.md` (task 9 render status, draft-quality record) + `popular_communication.md` (task 8 CLI status, no fabricated measurements) refreshed at final SHA |

## G. Hygiene/engineering surfaces

| ID | Obligation | Status | Evidence |
|---|---|---|---|
| HYGIENE-LEDGER | This file = single living ledger; AGENTS.md + docs/agent_handoff.md point to final contract + ledger (contract §1) | **DONE** | AGENTS.md + docs/agent_handoff.md point to the contract + this ledger (task 1.4); this ledger remains the single living completion record |
| HYGIENE-GITIGNORE | .gitignore gaps: `.leanq/`, `.pi-glla/`, `.pi/`, `.pytest_cache/`, `*.bak`, `LEAN-CTX.md` | **DONE** (7705bd8) | `.gitignore` now covers `.leanq/`, `.pi/`, `.pytest_cache/`, `.pi-glla/`, `.llm_resource_tally/local/`, `*.bak` |
| HYGIENE-JUNK | Classify/remove: 25MB tarball (junk), `AGENTS.md.bak`, `LEAN-CTX.md`, tracked probes, untracked probes/WIP (incl. `.pi-glla/*.lean`), `README_QWEN_UNBLOCK.md` (historical WIP), `.llm_resource_tally/` tracked ledgers | **DONE** (7705bd8 + 2026-12-03 tracked-probe disposition) | 25MB source-snapshot tarball kept (untracked historical snapshot, gitignored via `*.tar.gz`); `.pi-glla/` runtime state + `k1b_count_split*.lean` WIP probes are ignored (tracked WIP `.pi-glla/*.lean` files kept as intentional historical WIP recipes); `.llm_resource_tally/` kept (intentional append-only ledger, `merge=union` in `.gitattributes`, committed in `d8c2780`); `README_QWEN_UNBLOCK.md` kept (historical WIP doc); **tracked probes: 47 scratch `Shufflemath/_Probe*.lean` files `git rm`'d (never imported by production code); 5 retained with documented per-file rationale** — `_ProbeBridgeStruct.lean` (production dependency of `GSRSegConfinement.lean` → aggregator `Shufflemath.lean:39`), `_ProbeA3Capstone.lean` + `_ProbeA3Cap4.lean` + `_ProbeA3Cap4b.lean` (production dependency chain of `CommanderA3KernelLaw.lean` → `CommanderFullDeckDisintegration.lean`, verify-gate-wired), `_ProbeK1b.lean` (production dependency of `Gate6K1Swap.lean` → `Gate6K1Capstone.lean`/`Gate6ThreeRound.lean`/`GeneralSchedule.lean`, aggregator-wired) — intended to be renamed to non-probe names in a dedicated hygiene pass; **untracked probes** (`_Probe*.lean`, `BinaryBridgeProbe.lean`) kept untracked and gitignored via `.gitignore` |
| HYGIENE-SCRIPTS | `dev/verify.sh` runs `lake update` (mutates manifest — remove); `--pair` documented (expensive native certificate); classify `dev/inkling-hints/`, `dev/qwen-hints/` (historical WIP, clearly outside production surfaces) | **DONE** (8387bf6) | `dev/verify.sh` no longer runs `lake update` (mutation removed; explicit note documents the dependency-refresh path) and documents the `--pair` cost; `dev/inkling-hints/` and `dev/qwen-hints/` classified as historical WIP scratch (not production surfaces) |
| HYGIENE-AGENTS | Root `AGENTS.md` working-tree diff (36 insertions/204 deletions vs HEAD) — review before commit | **DONE** (no diff) | `git diff` at HEAD shows no working-tree changes to `AGENTS.md` (the 36-insertion/204-deletion snapshot in the ledger was stale; nothing to review or commit) |
| HYGIENE-GIT | Commit policy per repository coauthor rules; clean tracked tree at final gate | **DONE** | tasks 11.1–11.5 landed (`7705bd8`, `8387bf6`); final-gate check: clean tracked tree at final SHA (see GATE-FINAL) |

## H. Final verification gate

| ID | Obligation | Status | Evidence |
|---|---|---|---|
| GATE-FINAL | Full build (aggregator) + `dev/verify_next_phase.sh` (no-pair) + `--pair` optional-target documented; Python tests + timing/tooling/visualization smoke tests; headline axiom audit incl. documented `native_decide` exceptions; visualization renders recorded; acceptance ledger zero open rows; clean tracked tree | **DONE** | 2026-12-10 final-candidate refresh at `05d5258` — fresh 18-section suite, all sections exit 0 (`docs/planning/final-verification-manifest.md` §3): canonical aggregator build; compiled typed consumer `dev/final_typed_consumer.lean` (axiom audit: all trio-only except `weighted_selection` ← the documented production `mixedProduction_accept_three_exchanges` `native_decide`, identical to production's own closure — no new admissions); `dev/verify_next_phase.sh --pair` green (315 tests OK, incl. the 2,401-pair certificate); all three operator packs pass with fixtures byte-identical (13 sha256 recorded, manifest §2); both spectral checkers PASS (566 configurations; rho = 1/98, gap 97/98; 36018 microscopic + 3234 macrostate eigenfunction identities; 196 complete common orthogonal bases); oracle + API-edge checks pass; upstream import probe + contribution draft compile; root `make test` green (315 tests + 31 visualization tests). Fresh visualization render/export AT the final candidate (supersedes the recorded-artifacts approach): the 155-scene study re-rendered fresh at 480p15 + HTML/PDF/handout exports regenerated, glossary re-rendered and exported in dark and light, lint clean (manifest §3 rows 19–20). End-of-formalization axiom-closure audit at the final revision, differences-only vs the reviewed 2026-11-29 baseline: zero baseline deltas, no `sorryAx`, no custom axioms, all non-trio dependencies are documented closed-scalar `native_decide` (`docs/planning/reviews/2026-12-10-final-headline-axiom-closure.md`). Fresh adversarial semantic audit (read-only, fresh context): 0 HIGH findings; both doc-staleness MEDIUMs (README, ledger G9 residue) repaired in the same commit; the typed-consumer gate-wiring MEDIUM is resolved by recording (the consumer is deliberately NOT wired into the default gate because its `#print axioms` audit output is an opt-in audit module per AGENTS.md); 4 LOW findings recorded in manifest §5. Honest research residue (g9 doc): symbolic maximizing-mode identification, coupling-tight constant, per-start tight mixing-time profile. |
| GATE-RECORD | Final acceptance matrix refresh + docs/findings/README state at final SHA; audit doc final | **DONE** | 2026-12-10: verification manifest regenerated at `05d5258` (final candidate; the old Dec-7 manifest superseded); README stale "still open" claims repaired to the compiled reality (higher-mode identification, spectral radius pins, refuted dominance, two-sided worst-case mixing bounds; residue = the three g9 research questions); ledger G9 residue lists aligned with `research-questions-g9.md` in both row copies; audit doc final at `docs/planning/reviews/2026-12-10-final-headline-axiom-closure.md`; typed-consumer limitation (anonymous ladder `example` pins) recorded rather than papered over |

## I. Upstream contributions and dependency sustainability (contract §7–§8; goal tasks 8–9)

| ID | Obligation | Status | Evidence |
|---|---|---|---|
| UPSTREAM-INVENTORY | Inventory of upstream mathematics used by Shufflemath (reuse record), reusable local mathematics, proposed upstream contributions, pinned versions, and dependency-upgrade testing commands (contract §7 final bullet, §8) | **DONE** | `docs/planning/upstream-contributions.md`: pinned versions (Lean `v4.37.0-rc1`, Tau Ceti `6a08df592dbe`, Mathlib `9a422c5b432b`, official-repo-only policy); reuse record of `Shufflemath/TauCetiBridge.lean` (16 bridge theorems + 3 instances over `Kernel.ofPMF`, `Invariant`/`IsReversible` ofPMF criteria, `tvDist_eq_tsum_abs_singleton`) + screened spectral declarations in `dev/tauceti-integration/prepare_probe.py` `MODULES`; local-mathematics candidate table (fiber disintegration IDENTIFIED, ideal cut-list ASSESSED-not-candidate, BL/association-scheme IDENTIFIED-deferred, ImperfectMixture as compatibility layer); upgrade-testing commands (§5) |
| UPSTREAM-CONTRIB-LAZY | PR-ready upstream contribution prepared locally for a reusable theorem missing upstream: general η-lazy mixture of a kernel (contract §7 "Prepare contributions locally"; no submission without operator authorization) | **DONE** (local only, NOT submitted) | `dev/upstream-contrib/lazy-kernel-mix.lean` + `dev/upstream-contrib/README.md`: `lazyKernelMix` generalizes `lazyKernel` to `η ∈ [0,1]`; all declarations proved against pinned Tau Ceti (`lake env lean dev/upstream-contrib/lazy-kernel-mix.lean` → zero errors, zero `sorry`): Markov property, endpoints, transition-matrix identity `(1-η) • P + η • 1`, eigenvalue movement `l ↦ (1-η)l + η`, exact invariance/detailed-balance preservation for `η < 1`; upstream conventions mirrored from `Lazy.lean`; local compatibility layer documented in `Shufflemath/FiniteDeck/ImperfectMixture.lean` until upstream availability |
| UPSTREAM-SUSTAINABILITY | Maintainable process for benefiting from future Tau Ceti improvements (contract §8): pinned versions, upstream declarations used, local compatibility adapters, replaceable local theorems, known gaps + proposed contributions, upgrade-testing commands; controlled upgrade procedure; integration-boundary inspection | **DONE** | `docs/planning/upstream-contributions.md` §1 (pins, official-repo-only policy), §2 (reuse record: 17 bridge theorems + screened spectral declarations), §3 (local-math candidate/replaceability table), §4 (contributions #1 drafted, #2/#3 identified), §5 (upgrade-testing commands), §6.1 (compatibility-adapter register with replacement conditions), §6.2 (gap register G1–G3), §6.3 (controlled upgrade procedure: isolation-first, 6 steps, rollback), §6.4 (integration-boundary inspection); tooling: `dev/tauceti-integration/bootstrap_deps.sh` + `prepare_probe.py` prepare/verify-manifest (documented in `dev/tauceti-integration/README.md`) |

## J. Final repository-wide assessment (task 10; contract §12)

Fresh assessment at the final candidate revision, checked against the original
completion contract checklist (not against the task list or prior closures).
Reproducible evidence: `docs/planning/final-verification-manifest.md`.

| Contract §12 requirement | Status | Evidence (manifest row) |
|---|---|---|
| Every actionable in-scope obligation completed with adequate semantic evidence | DONE | ledger sections A–I; only standing `NOTEBOOK-HONESTY` discipline row open (evidenced throughout) |
| Both operator-owned acceptance suites pass; original fixtures unchanged | DONE | manifest rows 4–6 (all three packs); fixture-integrity (§2: 13 sha256; unchanged since `5f4dcb1` / `484598e` / `8ced998`) |
| Canonical Lean library builds with pinned Tau Ceti | DONE | manifest row 1 (`lake build Shufflemath` at `05d5258`) |
| All required Lean consumers and verification targets compile | DONE | manifest rows 2–3 (compiled typed consumer + `verify_next_phase.sh --pair`, exit 0), rows 11–12 (import probe + upstream draft) |
| Headline declarations satisfy intended quantified statements and trust requirements | DONE | end-of-formalization axiom-closure audit at the final revision (manifest row 21; `docs/planning/reviews/2026-12-10-final-headline-axiom-closure.md`: zero baseline deltas, no `sorryAx`/custom axioms); operator suite axiom profiles (rows 4–6: `mixed_cost` axiom-free; `native_decide` only in documented closed-scalar proofs); typed-consumer audit row 2 (no new admissions) |
| Independent spectral checker passes | DONE | manifest rows 7–8 (both checkers; 566 configurations PASS; rho = 1/98, gap 97/98; 36018 + 3234 eigenfunction identities) |
| All applicable production Python tests pass | DONE | manifest rows 3, 17, 18 (315 gate tests incl. pair certificate; 4 adversarial; `make test` 315 + 31 visualization) |
| Measurement/optimization/recommendation workflows function end to end | DONE | manifest rows 14–16 (recommend CLI, mixed-k search, budget optimizer) + row 3 (quality-data interface, synthetic records labeled) |
| Required visualizations render and export successfully | DONE | manifest rows 18–20: fresh full re-render AT the final candidate (155-scene study re-rendered fresh at 480p15 + HTML/PDF/handout exports; glossary dark + light; lint clean; artifact hashes recorded) — supersedes the recorded-artifacts approach |
| Documentation accurately describes the final implemented system | DONE | README repaired at `6e053ee` (stale "still open" claims fixed to the compiled reality); manifest regenerated at `05d5258`; inventory current |
| Tau Ceti interoperability and dependency-upgrade procedures documented and tested | DONE | tasks 8–9; manifest row 13 (probe tests OK); `dev/tauceti-integration/README.md` |
| Reusable local mathematical developments assessed for upstream contribution | DONE | task 8; `docs/planning/upstream-contributions.md` §3–§4 (contribution #1 drafted, fully proved, NOT submitted) |
| Fresh adversarial semantic audit actively attempts falsification | DONE | manifest row 22 (fresh read-only context audit over all high-risk surfaces: 0 HIGH findings; both doc-staleness MEDIUMs repaired, gate-wiring MEDIUM resolved by recording, 4 LOWs recorded) + row 17 (independent exact enumeration; no bound violation) + rows 7–8 (independent oracles) |
| Reproducible final verification manifest | DONE | `docs/planning/final-verification-manifest.md` (commands, results, pins, revision) |

**Assessment conclusion:** the repository is complete against the selected
dependency revision (`6a08df5`); completion does not depend on any unmerged
upstream work. The deck-level `U D_i H = Q_i U` identity formerly recorded as
the "R1 residue" open research question is now settled by the associativity
cancellation `fiber_cut_reset` (`Shufflemath/FiniteDeck/IdealListIdentity.lean`):
it reassociates the observation square `cutPick_obs_square` with the reset
decomposition `sourceIdealResetKernel_eq_obs_fiberLaw` and the left-inverse law
`fiberLaw_recovers`, requiring no new combinatorics. G9 higher-mode
spectral/mixing-time bounds are in scope under the active completion work orders
and are tracked there, not deferred as research residue.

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

- **2026-12-04 (R4/R5 CLI wiring):** `experiments/recommend_cli.py` originally selected
  the minimum-cost candidate over the unit/weighted synthetic scenarios only — no
  validated cost-table or raw-timing entry point, no JSON export of cost provenance,
  and no propagated cost interval. Fixed with `--cost-table` +
  `experiments/cost_table.py` (validation, linear uncertainty propagation, JSON
  provenance) and `--timing-tsv`/`--timing-csv` + `experiments/timing_schema.py`
  (raw-row validation, median-per-completed derived costs, per-action observed
  intervals, honest empirical status). **Recorded finding (not a defect):** in the
  current recommendation framework the feasible frontier is budget/riffle-monotone, so
  any positive monotone cost table selects the same minimum-step candidate — two
  cost tables produce different reported costs/intervals but cannot flip the optimum
  in this framework. The two cost scenarios (unit/weighted) that DO change the
  preferred candidate remain `experiments/optimizer_mixed_search.py`'s obligation.

- **2026-12-05 (final-goal baseline, goal `20261205193012-08s885`):** baseline
  recorded at `40d33bd` — build green (18721 jobs), original operator gate PASS,
  December-5 additive suite 6 FAIL + 1 ERROR (known failures; repair obligation),
  operator fixture sha256 hashes for BOTH suites recorded, Tau Ceti not yet a
  dependency at the baseline revision. Full record:
  `docs/planning/reviews/2026-12-05-final-goal-baseline-40d33bd.md`. Per operator
  clarification, closed rows above are subject to reconciliation against the
  original contract; closed status alone is not accepted as completion evidence.
  **Update (later 2026-12-05):** an initial mirror-based pin was corrected by
  operator direction to the **official** `TauCetiProject/TauCeti` repository at
  the same reviewed commit `6a08df5` (public upstream only; no local
  checkouts/machine paths; Mathlib + Tau Ceti public caches; bootstrap
  documented in `dev/tauceti-integration/`). Post-correction: build green
  (18721 jobs), import probe 0 errors, operator gate passed,
  `verify_next_phase.sh` 258 tests OK.

- **2026-12-05 (goal `20261205193012-08s885`, tasks 3–4):**
  *Task 3 (interop layer):* new `Shufflemath/TauCetiBridge.lean` (aggregator-
  wired, commit `2fc6217`) connects the production `Dist`/`FiniteKernel`
  representations to Tau Ceti kernels through the exposed
  `Kernel.ofPMF_apply` equation (upstream's `Kernel.ofPMF` is not `@[expose]`d
  and cannot be delta-unfolded downstream in Lean 4.34 module mode). All eight
  §3 preservation properties are proved against the production definitions:
  singleton masses, normalization, deterministic kernels/point masses, kernel
  application, composition (correct orientation), pushforward/observation,
  stationarity/detailed balance, and TV distance with explicit factor-of-two
  normalization accounting. Exact rational arithmetic remains the executable
  source of truth; targeted imports only (3 Tau Ceti modules). Build green
  (18749 jobs) + `verify_next_phase.sh` 258 tests OK.
  *Task 4 (December-5 regressions):* all seven `check_remaining.py` regressions
  repaired in the production modules — false first-mode lower bound replaced by
  the endpoint-maximum formula (`spectral_first_mode.py`), unsupported mixture
  branches now report explicit unknown with validated nonnegative normalized
  priors and parameter domains (`robust_bounds.py`), empty Markov word has mass
  one (`clumped_sources.py`), `histogram_protocol.propagate` validates
  normalization and common margins even for zero steps, and the recommendation
  CLI text formatter renders `incomplete_search` faithfully instead of claiming
  global infeasibility (`recommend_cli.py`). `dev/operator_acceptance_20261205/
  run.sh`: 7/7 green; original gate still green (258 tests); both operator
  fixture sets byte-unchanged. Per the independent review, the agent's
  status-prose edit of `docs/standards/semantic-acceptance.md` (commit
  `c891d81`) was reverted — the operator-owned standard is restored to its
  `5f4dcb1` original; this progress is recorded here instead. Stale first-mode-
  rate convergence claims corrected in the ledger G9 rows and
  `research-questions-g9.md`.

- **2026-12-07 (work order 1, December-7 continuation gate):** the
  expected-red baseline of `dev/operator_acceptance_20261207/check_remaining.py`
  (10 methods; 32 failing assertions and 9 errors at `7e04676`) is driven to
  fully green (`afef284`): the recommendation CLI parses `--epsilon` exactly
  from its original string with explicit-argument > preset > fallback
  precedence and rejects NaN/infinite/out-of-(0,1] values
  (`recommend_cli.py`); the admissible exchange range k in 1..min(m, N-m) and
  pile-config/marked-count validation land in `spectral_first_mode.py`;
  word-law probability domain validation lands in `clumped_sources.py`;
  `parse_record` deck-size semantics and the censored-tail likelihood are
  corrected in `quality_data.py`; and `certificate_tv` now implements the
  supported one-sampled-subset-exchange bound
  min(1, (1 - C(m,k)*C(N-m,k)/C(N,m)) + product_tv(m, N-m, r, s)) with
  domains validated before computing (`robust_bounds.py`) - the formula was
  checked against the operator's exact literal-deck enumeration oracle before
  implementation, per the pack README. Gates: `check_remaining.py` 10/10 OK;
  `dev/operator_acceptance_20261207/run.sh` green (20261205 pack, spectrum +
  signed-modes checkers, import probe); `python3 -m unittest discover -s
  tests`: 305 OK; operator packs and fixtures byte-unchanged. The guide's
  remaining semantic obligations (work orders 2-6: BL spectral theory, R1
  closure, certified mixed optimization, finite model/product work, final
  verification) are untouched - Python-gate green is not acceptance.

- **2026-12-07 (work order 2a, guide §2.1 transfer lemma):** the projection
  draft skeletons (`dev/qwen-hints`, since removed) are ported into canonical
  modules: `Shufflemath/Markov.lean` gains `applyFn_comp` (row-action
  functoriality, `applyFn (comp K L) f = applyFn K (applyFn L f)`) and scalar
  extraction `applyFn_mul_left` / `applyFn_smul`; the new
  `Shufflemath/FiniteDeck/ProjectedModes.lean` defines `blProjectedMode` -
  the microscopic signed mode `F_j` pushed through
  `uniformCountFiberMembership` - and proves `blProjectedMode_eigen`:
  `applyFn (blExchangeKernel p) f_j = blEigenvalue N m k j * f_j`, general
  over admissible `p` with `j <= p.r` and `p.r + j <= p.N`, by chaining
  `applyFn_comp`, `g4MacroIntertwining`, and the microscopic eigenfunction
  identity. The module is aggregated in `Shufflemath.lean` and listed in
  `dev/verify_next_phase.sh`. Gates: targeted build, `lake build Shufflemath`
  (18761 jobs), `./dev/verify_next_phase.sh` - all green at `f6c86ca`;
  production suite unchanged and green. The remaining guide §2 obligations
  (eigenfunction expansion, TV contraction, iterated spectral gap) are
  untouched - a single transfer lemma is not spectral acceptance.

- **2026-12-07 (work order 2b, projected-basis building blocks):**
  `Shufflemath/BernoulliLaplaceGeneral.lean` gains strict positivity of the
  stationary mass `blStationary_pos` (`264913b`) - the window bounds force
  both hypergeometric factors positive; this is the positivity input for the
  eigenbasis norm-squares. `ProjectedModes.lean`/`SignedPairEigenfunction`
  side: macrostate interval cardinality (`08d8782`), projected-mode
  orthogonality under detailed balance (`aadd532`), and the j=0 projected
  mode as constant 1 (`8859ec5`). Intermediate: guide §2.2-2.4 (common
  nonzero/orthogonal/complete basis, finite exact mean-zero spectral radius,
  upper/lower TV contraction + mixing-time bounds, explicit Commander gap,
  balanced periodic control) remain open - building blocks are not spectral
  acceptance.

- **2026-12-07 (work order 3, R1 closure):** `fiber_cut_reset`
  (`Shufflemath/FiniteDeck/IdealListIdentity.lean`, `98a0146`) proves
  `(U;D);H = Q;U` for an arbitrary partition and cut pick by reassociating
  the observation square `cutPick_obs_square` with the reset decomposition
  `sourceIdealResetKernel_eq_obs_fiberLaw` and the left-inverse law
  `fiberLaw_recovers` - no new combinatorics; settles the deck-level R1
  residue recorded in section J. `idealCutListKernel_apply_eq_obs_exchangeMid_fiberLaw`
  (`151ce9e`) instantiates the list theorem for an ARBITRARY start law
  (pairs with `cutListSwapKernel_tv_eq` as the arbitrary
  physical-vs-ideal comparison); typed consumer probe `cut_singleton`
  compiles against the production theorem (`8416a04`) - the R1 kernel names
  are real exports. The 187-riffle certificate is preserved unchanged.

- **2026-12-07/09 (work order 4, certified mixed optimization - Commander
  domain):** WO4a landed the executable-to-semantic bridge in
  `Shufflemath/FiniteDeck/MixedChainBridge.lean` (`5157467`..`20ec221`,
  aggregator- and gate-wired): the `Represents` invariant,
  `chainStep_preserves_Represents`, `chainLaw_represents` (typed-list
  induction), `sum_rows_eq_sum_chainProb`, `chainLaw_mass_eq`,
  `reducedChainTV_eq_half_abs_sum`, and the start-legality guard
  (`start_mem_chainStates_iff`, `represents_pointMass_single`) for the
  original-owner r=m start. WO4b landed the literal physical protocol and
  its soundness in `Shufflemath/FiniteDeck/MixedPhysical.lean` +
  `Shufflemath/FiniteDeck/MixedPrefixBridge.lean` (`34b89b0`..`9a2ebed`):
  `mixedPhysicalList` (cost-1 sampled exchanges followed by exactly
  `c.r` left / `c.s` right binary riffles - no fake ideal operations,
  `rawExchange` not used), unit-cost export `mixedPhysicalList_cost`
  (`= mixedCostProd c`), the exchange-prefix membership identification
  (`physical_step_membership_square`, `prefix_map_membership`), the
  terminal riffle/schedule-composite identification with the exact
  reduced-chain TV bound (`hbridge`, `riffleTV_le_reducedChainTV`,
  `FiberDisintegration.tv_lift_isometry`), and the two headline theorems
  `mixedPhysicalList_sound` (TV ≤ `mixedCertifiedBudget c`, exact product
  term preserved per the guide's prohibition on collision-sum substitution)
  and `mixedPhysicalList_tv_lt_of_feasible` (`mixedFeasibleProd c` ⇒ actual
  TV < 1/1000 on that list). Gates at `9a2ebed`: targeted builds green,
  `lake build Shufflemath` green, `./dev/verify_next_phase.sh` exit 0 (305
  Python tests OK); the gate's targeted list now includes the three mixed
  modules (`96103f8`). Tracked by the MIXED-SOUND row (section D).
  **Open within WO4**: the arbitrary-pile / original-owner histogram
  representation and executable-evaluator-to-guarded-quotient connection
  (guide §4.2 final paragraph); work orders 2b-2.4, 5, 6 remain
  outstanding.

- **2026-12-09 (work order 2b, guide §2.2 spectral core):** the
  nonvanishing / orthogonality / basis chain for the projected modes has
  landed, gate green. (1) Projected-mode positivity at the hi state
  (`blProjectedMode_hi_pos`, `weightedInner_blProjectedMode_self_pos`,
  `50460be`). (2) The `k = 1` eigenvalue ladder in closed form
  (`blEigenvalue_one = 1 - j(N+1-j)/(m(N-m))`) with consecutive-difference
  positivity and strict decrease (`blEigenvalue_one_sub_succ_pos`,
  `blEigenvalue_one_lt_of_lt`, `blEigenvalue_one_ne_of_lt`, `c447296`).
  (3) Pairwise orthogonality for EVERY admissible `k` through the `k = 1`
  kernel (`weightedInner_blProjectedMode_eq_zero_of_lt`,
  `weightedInner_blProjectedMode_eq_zero_of_ne_index`, `38c4987`):
  repeated eigenvalues at general `k` (e.g. `lambda_1 = lambda_3 = 0` at
  `N = 8, m = r = 4, k = 2`, verified numerically) are resolved because
  the modes and stationary law are `k`-independent (`blProjectedMode_k_congr`,
  `blStationaryDist_k_congr`, both `rfl`), per strategy §2.3. (4) The
  eigenbasis export (`fa6b2a5`): `blProjectedModeFamily` (the `d+1` modes
  indexed by `Fin (d+1)`), `blProjectedModeFamily_linearIndependent` (Gram
  argument: vanishing combination paired with `f_i`, off-diagonals zero by
  (3), diagonals positive by (1)), `blFinrank_functions`
  (`finrank = d + 1 = Fintype.card (BLState)`), `blProjectedModeBasis` and
  `blProjectedMode_span_top` - a complete common eigenbasis of the macro
  BL exchange chain for every admissible `k`, degenerate eigenvalue pairs
  included. Remaining in guide §2: the finite exact spectral radius `rho`
  and the TV contraction / mixing-time bounds (§2.3, incl. the TauCeti
  kernel-spectral consumer) - the basis export is not spectral-radius or TV
  acceptance.

- **2026-12-09 (work order 2b, guide §2.3 finite exact spectral
  radius):** `Shufflemath/FiniteDeck/BLRadius.lean` landed
  (`430fb19`, gate green): `blModeDegree p = min (min m (N-m)) (min r
  (N-r))` and the exact rational radius `blSpectralRadius p = fold max 0
  |lambda_j| (j = 1..d)` (empty max = 0).  The per-mode bound
  `|lambda_j| <= 1` is proved via the guide's L2 Jensen route (row-wise
  Jensen on the projected mode, detailed-balance contraction,
  bilinearity, and cancellation of the positive weighted square norm -
  `blEigenvalue_abs_le_one`), giving `0 <= rho <= 1`
  (`blSpectralRadius_nonneg`/`_le_one`) and attainment by a nonconstant
  mode when `d >= 1` (`blSpectralRadius_attained`).  Both oracle pins
  verify the closed rational computation (no permutation-space
  computation, no `native_decide`): `N = 8, m = r = 4, k = 2` gives
  `rho = 1/6` (degenerate ladder, `lambda_1 = 0`, attained at `j = 4`),
  and Commander `N = 99, m = r = 50, k = 25` gives `rho = 1/98` (49
  modes, attained at `j = 1`) through `Nat.choose_eq_factorial_div_factorial`
  + `Nat.choose_eq_zero_of_lt` + the `norm_num` factorial plugin,
  cross-checked against `dev/tauceti-integration/check_spectrum.py`.
  Remaining in guide §2: the TV lower/upper bounds on `rho` and the
  mixing-time statements (§2.3 remainder; the TauCeti kernel-spectral
  consumer landed at `3dec583`).

- **2026-12-09 (guide §1: spectral TV worst-case bounds, complete):**
  `Shufflemath/FiniteDeck/BLTVBounds.lean` landed the whole spectral-TV
  program from `docs/planning/proof-strategies/2026-12-09-finish-after-9181298.md`
  §1a-§1c (`4d1b5c5` lower bound; `7a13681` upper bounds + mixing time,
  gate green, 305 Python tests OK).  **Lower bound (§1a):**
  `blProjectedMode_worst_tv_ge` - for every `1 <= blModeDegree p` and
  every `t` there is a starting point mass `x` with
  `tv(run t delta_x, pi) >= rho^t/2`, via the maximizing macrostate of
  an attained eigenmode (`blSpectralRadius_attained`), eigenfunction
  iteration `E(run^t delta_x, f_j) = lam^t f_j x`, and mean zero
  `E(pi, f_j) = 0`; the worst-case TV decay rate `rho^t/2` is tight, so
  no better exponent than `rho^t` is provable.  **Upper bound (§1b):** the centered density
  `g_mu = (mu - pi)/pi` evolves by the eigenbasis: one-step contraction
  `bl_applyFn_contraction` (`weightedInner pi (applyFn K g) (applyFn K g)
  <= rho^2 * weightedInner pi g g` for mean-zero `g`, via the complete
  projected eigenbasis and `|lambda_j| <= rho`), iterated in
  `blDensityIter_sq_le`; the chi-square identity `blCenteredDensity_sq`
  converts the L2 norm into `sum_x (mu x - pi x)^2 / pi x`, and
  `bl_chi2_pointMass` evaluates it at a point mass as `1/pi x - 1`.
  Assembled as `bl_tv_sq_le`: `4 * tv(run t mu, pi)^2 <= rho^{2t} *
  chi2(mu)`, with `blProjectedMode_tv_sq_le` the point-mass
  specialization.  **Mixing time (§1c):** `bl_tv_mixing` - for every
  `rho < 1` and `eps > 0` there is an explicit `T` with `tv(run t mu,
  pi) < eps` for all `t >= T` and all starts `mu`, via the uniform
  chi-square bound `chi2(mu) <= M - 1` with `M = max_x 1/pi x` and
  `exists_pow_lt_of_lt_one`; no positive-gap claim is made at `rho = 1`,
  and `rho = 0` / `d = 0` are handled uniformly (mixing in one step).
  No new spectral theory, no `native_decide`, standard axioms only.

- **2026-12-09 (guide §2: mixed all-start soundness + production
  selection):** (1) `Shufflemath/FiniteDeck/MixedAllStart.lean`
  (`231fc93`, aggregator- and gate-wired) transports the mixed physical
  protocol's soundness from the identity deck to **every deterministic
  start**: every literal step is an action kernel
  (`physicalFixedPairKernel_is_pak` via the two-stage-pushforward
  collapse; `mixedPhysicalList_is_pak` folds the whole list into one
  convolution-noise action kernel), the row at an arbitrary start is the
  identity-start row pushed through the deck bijection
  `deckTransRight d : p ↦ p.trans d` (`pak_row_map`), the uniform law is
  invariant under that bijection (`GSR.map_bijective_uniformDist`), and
  `Dist.tv_map_eq_injective` makes the TV exactly equal at the two
  starts: `mixedPhysicalList_sound_allStarts` (TV ≤
  `mixedCertifiedBudget c` for every start),
  `mixedPhysicalList_tv_lt_of_feasible_allStarts`, and the combined
  `mixedPhysicalList_allStart_certificate` (TV < 1/1000 ∧
  `protocolCost = mixedCostProd c`). No reproof of the spectral or
  membership machinery, no weakening of the exact product-TV scalar.
  (2) `Shufflemath/FiniteDeck/MixedSelection.lean` (`91e2d36`,
  aggregator- and gate-wired) instantiates the generic fold engine on
  the actual 7,744-candidate production domain: `gFolds_spec` with
  `acc = none`, `mixedProdBetter`, `mixedCostProd`, `mixedFeasibleProd`
  (`gBest_production_spec`, `gBest_production_selected` - optimality
  over certified feasible candidates only, not over actual TV);
  `gParetoFrontier_iff` on the production domain with the certified
  budget as scalar bound (`gParetoFrontier_production_iff`, `_feasible`,
  `_certificate`); and the guide §2 weighted-cost variant: declared
  nonnegative rational weights (`WeightedCost`: base, per-card,
  riffle), exact rational cost `sum_k (base + k*perCard) + (r+s)*riffle`
  (`mixedWeightedCost`), the cost codomain generalized from `Nat` to a
  linear order (`gFolds_spec_ordered` - same fold engine, no new
  optimizer), and `mixedPhysicalListW` attaching the declared costs to
  the **same literal step kernels**: `kernelOfCosted_mixedPhysicalListW`
  (same execution), `protocolCost_mixedPhysicalListW` (matching cost),
  `gBest_weighted_selected` (all-start TV < 1/1000 at the exact
  weighted cost); `mixedWeightedCost_unit` shows unit weights recover
  the production cost exactly. Gate green at `91e2d36`: aggregator
  build green, `./dev/verify_next_phase.sh` exit 0 (305 Python tests
  OK; targeted list extended with MixedSelection). Tracked by the
  MIXED-SOUND row (section D); the open residue there is unchanged
  (arbitrary-pile extension, guide §3).

- **2026-12-09 (guide §3: arbitrary-pile lift, representation half):**
  `Shufflemath/FiniteDeck/ArbitraryPileLift.lean` (`a02661c`,
  aggregator- and gate-wired) lands the arbitrary-pile / original-owner
  histogram representation for ANY number of piles and colors: the typed
  exchange step `PairExchange p s` (piles `i ≠ j`, size `k ≤ n i, n j`),
  its costed physical execution `exchangeCosted`, and the block schedule
  `physicalRiffleList` of per-pile binary riffle counts. The
  observation-square induction `obsAlloc_compList_block` /
  `observedRun_block` shows the observed allocation run factors through
  `fixedPairKernel` per step; `marginalLaw_obsAlloc_eq_uniformAlloc` +
  `ownerColor_pointMass_eq_fiberLaw` + `sortedAlloc_run_eq` identify the
  sorted-position matching fiber with the uniform allocation law, giving
  `allocTV_eq_histTV` (exact allocation TV = histogram TV from any start)
  and the deck certificate `arbitraryPile_deck_certificate`: TV of the
  literal costed protocol (sampled exchanges ++ per-pile riffles) from a
  named start deck to `GSR.uniformDist (Deck N)` is at most the pile
  telescope `Σ_i C(n_i, 2)/2^{t_i}` plus the exact reduced-chain TV term;
  `arbitraryPile_protocol_cost` exports the protocol cost as
  `(xs.length) * cost + Σ_i t_i * c_i`. No allocation enumeration, no
  weakened hypotheses; `HasCommanderFiberCounts`/`hMembershipExchange`
  untouched. Gate green at `a02661c`: `lake build Shufflemath` (19199
  jobs), `./dev/verify_next_phase.sh` exit 0 (305 Python tests OK).
  Tracked by the MIXED-SOUND row (section D). **Still open there**: the
  executable-evaluator-to-guarded-quotient connection (guide §3a) and the
  §3b small witness instantiation.

- **2026-12-09 (guide §3a: executable profile bridge, chunk 1+2):**
  `Shufflemath/FiniteDeck/ExecutableProfile.lean` (`0298bca`,
  aggregator- and gate-wired) lands the executable profile carrier and its
  identity with the guarded quotient mass, mirroring
  `experiments/histogram_protocol.py` (`transition_row`) exactly: bounded
  profile domain `BoundedProfile c k = Fin c → Fin (k+1)` filtered by sum
  `= k` and componentwise `≤` the row entries (the same bounded
  enumeration as the Python generator's `range(min(src,k)+1)`, no
  permutation scan, no allocation enumeration); `execNumerator` (integer
  product of binomials), `execUpdate` (row mass transfer), `execLandingSet`
  (landing filter), `execQuotientMass` = landing sum over
  `(choose (∑ h, H i h) k * choose (∑ h, H j h) k : Rat)`, denominator
  divided once. Representatives are chosen only in proofs:
  `execLandingSet_sum_eq_guardedNumeratorSum` (dependent `Finset.sum_bij`)
  replaces the image-sum of
  `fixedPairQuotientMass_eq_guardedNumeratorSum` with the executable
  landing-set sum, lifting each legal profile to microscopic pick
  witnesses via `pickProfileFamily_card_eq_guarded` (positive numerator ⇒
  nonempty pick families; `execNumerator_pos` supplies positivity from
  `Nat.choose_pos`), and `execQuotientMass_eq_fixedPairQuotientMass`
  closes the chain (`execUpdate_int` casts `profileUpdateH` through the
  Nat transfer; row sums via `histogramRowSum` + `A.property`).
  Table-state equivalence with observable histories both directions:
  `tableFeasible_of_reachObs` / `reachObs_of_tableFeasible` (via
  `feasibleTable_reachableHist`). `pickProfile_le_ownerHist` /
  `pickProfile_le_k` bound microscopic pick profiles by table entries
  (`Finset.card_le_card` on filtered piles). Computability checked with
  `#eval` on finite profile domains; exact rational arithmetic only, no
  kernel axioms, no weakened hypotheses (`HasCommanderFiberCounts` /
  `hMembershipExchange` untouched). Gate green at `0298bca`: `lake build
  Shufflemath` (19201 jobs), `./dev/verify_next_phase.sh` exit 0 (305
  Python tests OK). Tracked by the MIXED-SOUND row (section D).
  **Still open there**: the destination row-mass theorem (`fixedPairQuotient_at`
  + `Dist.map_mass_eq_univ_fiber` + `fixedPairKernel_mass_choose`), the
  List-based schedule evaluator (`execStepRows`/`execPropagate`/stationary
  cast via `feasibleTable_stationary_mass`) with serialized-vector export
  and Python cross-check, candidate selection over a declared finite
  domain, and the §3b witness instantiation.

- **2026-12-10 (guide §3a: destination row mass, schedule evaluator, and
  executable export cross-check):** the §3a residue from `0298bca` lands in
  three commits. (1) Destination row mass (`5cf288f`, `ExecutableProfile.lean`):
  `fixedPairQuotient_at` + `fixedPairKernel_mass_choose` identify each
  destination row mass with the fixed-pair quotient kernel row mass. (2)
  List-based schedule evaluator + one-step semantic bridge (`32ccf57`,
  `Shufflemath/FiniteDeck/HistogramProtocol.lean`, aggregator- and gate-wired):
  the `tableObs`/`tableOf` bijection between feasible tables and reachable
  observation points; the executable sparse evaluator `execDestinations`/
  `execStepRowOf`/`execMergeRow`/`execMergeAll` with the `tableProb`/
  `psMassSum` readers (mirroring `histogram_protocol.py`'s bounded profile
  enumeration and its `out[new_table] = out.get(new_table, 0) + w` merge — no
  permutation enumeration); merge correctness `execMergeRow_tableProb`/
  `execMergeAll_tableProb`; `execQuotientMass_eq_mass_tableObs` (each
  executable step row's mass equals the fixed-pair quotient kernel mass at the
  corresponding observation); and the one-step correspondence
  `execStepRows_represents_step` (a sparse list representing a law is carried
  to a list whose `tableProb` equals the kernel-pushforward mass). (3)
  Executable export driver + Python cross-check (`15ddb82`,
  `dev/export_histogram_protocol.lean` + `tests/test_histogram_protocol_lean.py`):
  a standalone fully computable Lean mirror of the production evaluator, run
  via `lake env lean --run` and cross-checked value-for-value against
  `experiments.histogram_protocol` on the contract cases (two-pile BL
  specialization, 3 piles/3 colors, `k = 0`, zero categories, a zero-count
  color column, repeated destinations, empty and two-step propagation, and
  stationary masses); 10 new tests, suite 315 OK, gate green. This satisfies
  goal §2's executable-counterpart requirement — the semantic correspondence is
  certified by computation against the reference, not merely by a theorem about
  the noncomputable kernel. Tracked by the MIXED-SOUND row (section D).
  **Still open there**: candidate selection over a declared finite domain and
  the §3b witness instantiation; the schedule-level nodup/feasible-key
  preservation and stationary cast/combine (`32ccf57` residue) remain as the
  executable bridge to the §3b `histTV`.


---

_Last updated: 2026-12-14 - `Dist` application-macro removal of the OPTIMIZER-REPAIR row landed: the global `Dist` disambiguation macro is removed from `Shufflemath/Finite.lean` per the operator's directive; production modules are unaffected (bare `Dist` resolves namespace-locally inside `namespace Shufflemath`); the three ambiguous bare-`Dist` type positions in the frozen consumers are explicitly qualified as namespace-only corrections — `consumers/biased_histories.lean` (`Shufflemath.Dist (Equiv.Perm (Fin N))`), `consumers/correlated_cut_first.lean` (`Shufflemath.Dist (Fin 4 → Fin 2)` in `cf22Law`), `consumers/positive_minorization.lean` (`Shufflemath.Dist (Deck N)` in `c_contraction`) — each resolves to the same `Shufflemath.Dist` abbrev, no meaning/value/contract change; `robust_certificates.lean` and `periodic_control.lean` untouched; all five consumers compile clean (exit 0, no warnings — the `correlated_cut_first` `declaration uses sorry` cascade was downstream of the ambiguity error); `lake build Shufflemath` green; `check_obligations.py` exit 0, all checks PASS. Only final evidence regeneration at the repaired candidate revision remains on that row. Prior 2026-12-14 - O2 connection of the OPTIMIZER-REPAIR row landed (`Shufflemath/FiniteDeck/CorrelatedCutFirst.lean`: sequential remaining-count reference word mass `refWordMass` with remaining-count LEFT probability `l'/(l'+r')`, closed form `refWordMass_eq` (count-matching words `lcount!·(n-lcount)!/n!`, mismatched words `0`), `ref_factorial_eq_invChoose`, computable `refWordLaw` proven equal to `uniformInterleavingWordLaw` (`refWordLaw_eq_uniformInterleaving`) and `referenceProcessKernel` proven equal to `referenceKernel` (`referenceProcessKernel_eq_referenceKernel`); 2+2 pin: all six legal words at `1/6`, mismatched words `0`; frozen `correlated_cut_first.lean` consumer compiles unmodified; all five consumers and the full obligation gate green); O1–O5 are all discharged on that row; remaining operator directives: the global `Dist` application-macro removal from `Shufflemath/Finite.lean` and final evidence regeneration at the repaired candidate revision. Prior 2026-12-14 - O4 defect repair of the OPTIMIZER-REPAIR row landed (`Shufflemath/FiniteDeck/RobustControl.lean`: the perfect uniform reset `fairFullDeckGSR4` replaced by the actual finite fair GSR permutation-action kernel of `BinaryStableSort.pullLaw 4 2`; exact row-TV pins `1/2`, `9/32`, `37/256`, `149/2048` at `a = 2, 4, 8, 16` via `localTV_eq_tv_pullLaw` + `decide` scalar pins; `robust_recovery` rebuilt at `δ = 1/2` via `apply_tv_of_row_bound`; typed controls `fairFullDeckGSR4_ne_uniform_reset` and `fair_gsr_no_zero_row_bound` block perfect-reset regression; frozen `robust_certificates.lean` consumer compiles unmodified); only the O2 connection remains open on that row. Prior 2026-12-14 - O1 of the OPTIMIZER-REPAIR row landed (`Shufflemath/FiniteDeck/BiasedHistories.lean` Consumers section completed, aggregator- and gate-wired: iid per-card history product with conditional reindexing, actual-stable-sort composition identity `biasedHistories_comp_pullLaw`, exact collision product `biasedCollision_prob` including zero-probability labels, TV bound `biasedRankLaw_tv_le_collision ≤ min 1 (choose(N,2)·∏_t Σ_a p_t(a)²)`; full `check_obligations.py` gate passes with all five consumers; the frozen O1 consumer received one recorded annotation-only correction — a `noncomputable` codegen marker on its value-position example, since every `Dist` construction in the pinned Mathlib is noncomputable, so no correct definition can compile there — type/value/contract unchanged); O2 connection and the O4 `fairFullDeckGSR4` defect repair remain open on that row. Prior 2026-12-13 - O3 of the OPTIMIZER-REPAIR row landed (`Shufflemath/FiniteDeck/PositiveMinorization.lean`, aggregator- and gate-wired: positive minorization `alpha = eta·N!/a^N` for the stable-sort mixture kernel, stationary uniform, one-step/t-step contraction, instance `alpha = 1/9` and one-step TV `20/27`; frozen consumer `positive_minorization.lean` compiles unmodified; a documented application-form `Dist` name-disambiguation macro shim in `Shufflemath/Finite.lean` — rewrites bare `Dist (...)` to `Shufflemath.Dist (...)`, meaning-preserving, field notations unaffected — was the sole consumer-compilation blocker; operator `check_frames.py --lean` still passes); O1, O2, O4 remain open on that row. Prior 2026-12-13 - O5 of the OPTIMIZER-REPAIR row landed (`Shufflemath/FiniteDeck/BalancedPeriodic.lean`, aggregator- and gate-wired, plus the `Dist.run` dot-notation alias in `Shufflemath/Finite.lean`: deterministic-complement `k=2` full exchange on disconnected two-cycles, stationary uniform law, TV `5/6` from a point mass at every time, `k=1` swap contrast with four `1/4` outcomes and the odd cycle, positive minorization `m=2`, `alpha=3/4` proved before spectral constants; consumer `dev/acceptance_20261210/consumers/periodic_control.lean` compiles, all O5 pins pass); only O1–O4 remain open on that row. Prior 2026-12-13 - Piece D of the OPTIMIZER-REPAIR row landed: D1+D2 (`cc1b4be`, declared/weighted cost = `CostedKernel.protocolCost` of the literal physical protocol; weighted selection + Pareto corollaries) and D3 (`Shufflemath/FiniteDeck/GeneralSearch.lean`, aggregator- and gate-wired: proven zero-exchange removal `gen_zeroRemove`; executable two-pile six-card instance — `twoPileReduced` 3,066 candidates, `twoPile_reduce` proven cost-dominance over the full 19,660,725-candidate domain, `twoPile_selected` executable selection with physical-kernel TV < 1/1000; driver `dev/two_pile_search_driver.lean` selects the cost-34 oracle optimum `(8 exchanges, r=(14,12))` at its own certified budget 388586611/391820820480 < 1/1000; `check_frames.py --lean` passing); only O1–O5 remain open on that row. Prior 2026-12-12 - operator rejection 2026-12-10 recorded as the OPTIMIZER-REPAIR row (section E): `WitnessSelection.lean` retired/quarantined as historical conditional arithmetic (unchanged; fail-first evidence preserved in the non-gating `driver_current` branch); the repaired arbitrary-pile optimizer landed in `GeneralOptimizer.lean` (Pieces A/B/C `68297a2`/`efdba45`/`6db952d` — genFeasible enforces the GenFrame, per-step legality, maxK, and the per-candidate certified budget locally and decidable; structural domain-coverage iff; selection + selected-candidate soundness) and the repaired-contract consumer gate passes at `6bede2f` (`check_witness_optimizer.py` exit 0, all P1–P5 PASS); Piece D (cost correspondence, weighted/Pareto, executable non-Commander demo) and O1–O5 remain open on that row. Prior 2026-12-10 - §3b witness instantiation (`fab3dec`, docstring `5143cb6`: `WitnessSixCard.lean` — typed positive-control certificate `witness3b_deck_certificate`, cost 54, telescope 3/16384, histTV half-sum, schedule-level executable bridge) and §3a candidate selection (`4b98c47`: `WitnessSelection.lean` — declared finite domain `witnessDomain`, budget feasibility `wFeasible`, fold selection specs, incomplete-search semantics) recorded above; MIXED-SOUND row complete (gate green, 315 Python tests OK). Prior 2026-12-10 earlier: guide §3a destination row mass (`5cf288f`), list-based schedule evaluator + one-step semantic bridge (`32ccf57`), and executable export driver + Python cross-check (`15ddb82`: computable Lean mirror of `histogram_protocol.py` cross-checked against the production API; suite 315 OK, gate green) recorded above. The §3a candidate selection and §3b witness instantiation are landed (`4b98c47`, `fab3dec`, `5143cb6`); the schedule-level executable bridge to the §3b `histTV` is closed by `w_compList_tableLaw`/`w_readout_mass`/`witness3b_stationary_mass`. No open items in the mixed-optimization track. Prior 2026-12-09: guide §3 arbitrary-pile lift (`a02661c`) and §3a executable profile bridge chunk 1+2 (`0298bca`: bounded profile domain, landing-set sum = guarded numerator image sum, `execQuotientMass = fixedPairQuotientMass`, ReachObs table equivalence; gate green, 305 Python tests OK) recorded above. Prior same day: guide §2 mixed all-start soundness + production selection recorded above (`231fc93` MixedAllStart relabeling transport; `91e2d36` MixedSelection production fold spec, Pareto instantiation, weighted-cost variant; gate green, 305 Python tests OK). Prior same day: guide §1 spectral TV bounds recorded above (`4d1b5c5` worst-case lower bound `rho^t/2`; `7a13681` one-step eigenbasis contraction, chi-square identities, `bl_tv_sq_le`, and the `bl_tv_mixing` mixing-time theorem; gate green, 305 Python tests OK). Prior same day: work order 2b's guide §2.2 spectral core recorded above (positivity, k=1 ladder, all-k orthogonality, eigenbasis export; `50460be`..`fa6b2a5`, gate green). Prior same day: work orders 2b (building blocks), 3 (R1 closure), and 4's Commander-domain half (WO4a bridge + WO4b literal-physical soundness, MIXED-SOUND row) recorded above; arbitrary-pile WO4 extension and work orders 2b-2.4, 5, 6 of `docs/planning/goals/2026-12-07-fresh-context-final-completion.md` remain outstanding. Prior: work order 2a recorded above: the guide §2.1 transfer lemma (projected BL modes, `f6c86ca`) is landed with gates green. Prior: work order 1 recorded above - the December-7 continuation gate Python pack is green at `afef284` (production suite 305 OK). Prior: final-goal baseline recorded at `40d33bd` for goal `20261205193012-08s885` (run-to-done, full audit tier): see `docs/planning/reviews/2026-12-05-final-goal-baseline-40d33bd.md`; tasks 3-4 progress recorded above (interop bridge landed; December-5 regressions 7/7 green; operator-owned standard restored to its `5f4dcb1` original). Prior R1 closure record stands. Operator direction: closed rows are reconciled against the original contract rather than accepted as-is; G9 spectral obligations are not exempt as research residue; final acceptance may loop back to repair._
