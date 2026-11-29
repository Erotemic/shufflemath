# Acceptance matrix — goal 20261128183707-6129jh

Basis `ba7ae4a2f2f5`. Operator rejected the completion assessment. This matrix tracks the **original confirmed goal**, not a replacement or narrower acceptance contract. Current guide: [closure handoff](proof-strategies/2026-11-29-current-closure-after-ba7ae4a.md). Source-reviewed declarations below are evidence of implemented mathematics, not independent compiler results. Prior build/axiom evidence lives in the literature manifest and the November 29 audit. Verify against live HEAD and the actual theorem signatures; if an equivalent stronger theorem exists, record it rather than repeat it.

Status: **landed** = canonical source present with reported prior build; **open** = required bridge not found; **partial** = genuine infrastructure or special case, insufficient for full row; **operator-excluded** = explicitly outside the confirmed goal. A blocked row stays open, not excluded. Record successful build command, theorem locator (fully quantified statement), assumptions and HEAD alongside each row before final acceptance. The 70 Python tests passing is regression evidence only.

## Literature-informed contract

| Row | Evidence in reviewed source | Missing deliverable / acceptance condition | Status | Guide |
|---|---|---|---|---|
| L0 manifest/attribution | `2026-11-28-literature-informed-manifest.md`, references.bib/crosswalk | Keep statuses and rank vs pullback orientation current; resolve contradictory deferral wording | landed; refresh at closure | §6 |
| L1 operational 43 | `RiffleSchedule.riffleSchedule_22_21_cost_and_certificate` | Check actual distinct physical kernels, exact cost and strict TV < 1/1000 from all deterministic 99-card starts; no repeat proof | landed | §1 |
| L2a lift | `tv_lift_isometry`, `tv_fiber_lift`, `tv_fiber_uniform` | Exact deterministic readout and uniform fiber lift | landed | reuse |
| L2b cell count | `redistributionFiber_card_eq_cells`, `_eq_zero_of_card_ne`, `preReset_event_mass_match`, `_mismatch` | Exact arbitrary-partition counts and impossible allocation zero | landed | reuse |
| L2c ideal shell | `redistributionShell_stationary_mass`, `wStarLaw_mass`, `ideal_tv_eq_tv_wStar`, support lemmas | Actual hypergeometric-size mixture of concrete `twoPileSwap` kernels, all starts; existing `twoPile_randomSizeCut_ideal_apply` is ideal shell mixture | partial | §3.1 |
| L2d finite pre/post | `tv_finiteActual_le_ideal_add_budgets_membership`, `finiteActualLaw_tv_ge_projection` | Actual Deck→Deck finite resets, not allocation-conditioned surrogate; upper/lower bounds | partial | §3.2 |
| L2d multi-round | `nRoundLaw_tv_eq_preReset_membership_tv`, `nRoundLaw_tv_le_one_add_nround`, `MultiPhaseTelescope.protocol_tv_le_telescopeBound` | Actual all-finite repeated fixed-cut execution; ideal destination resets only in reference, legal paired phase list | partial | §3, §5 |
| L3a shifted subsets | `card_admissible_seq`, `fiber_count_eq_choose` | Positive n,a, including impossible cases; no enumeration | landed | reuse |
| L3b recurrence | `countDesc_eq_semanticDescentCount` | Executable Worpitzky inversion agrees with semantic counts | landed | reuse |
| L3c exact TV | `localTV_eq_tv_pullLaw`, `productTV_eq_tv_product_pullLaw`, `tv_gsrPermutationLawProduct_eq_scalar` | Both orientation laws labelled; physical forward interleaving/compose semantics where used | landed arithmetic; physical orientation bridge review | §1.3 |
| L3c 32-riffle | `riffleSchedule_16_16_cost_and_certificate` | Actual 3+16+16 schedule and strict bound all starts | landed | reuse |
| L3c direct baseline | `DirectBaseline.fullDeckBinaryRiffleKernel`, `directBaseline_execution_tv`, `directBaseline_99_17_certified`, `directBaseline_99_16_fails`, `directBaseline_17_cost_lt_terminal` | Actual 3-exchange-free full-deck 17-riffle schedule, exact execution TV (any start), cost t*c_full, t=16 fails, t=17 strict | landed | §1.3 |
| L4 every candidate | `exactCertifiedBudget`, `collisionCertifiedBudget`, `riffleSchedule_direct_execution_tv_le_exactBudget`/`_collisionBudget`/`_minBudget`/`_min_clipped`, `riffleSchedule_direct_execution_cost`, `bestCandidate_schedule_tv_cost`; `rowTV_correctedU_exactProductTV` / `rowTV_correctedU_collision` (generic a,b) | Generic unequal-alphabet row and threshold-free operational bound, soundness for each accepted pair | landed with exact+collision+min+clipping+cost export + fold-composition (all d, all candidates) | §1, §2 |
| L4 selection | `foldBest_spec`, `boundedFamily_mem_iff`, `boundedFamily_16_16_optimal`, `bestCandidate_schedule_tv_cost`, `boundedFamily_16_16_operational_certificate` | Preserve equal-cost verified fold; lift result to actual schedule | landed fold + operational composition (cost/TV/start-universal) | §2 |
| L4 cost/frontier | `optCost=3+r+s`; `collisionCertifiedBudget`; `weighted_cost_ge_16_16`, `weighted_cost_strict_of_ne`, `collision_weighted_cost_ge_min`, `collision_witness_choice`; `foldBestCost`/`bestCandidateCost`/`bestCandidateCost_feas_le`/`bestCandidateCost_16_16` (generic fold); `DirectBaseline.*` direct certified candidate; `experiments/` reports | Weighted exact costs, explicit bounded family and candidate coverage, certified feasibility and minimum within family, Pareto/report including direct baseline; varying exchange k/count where supported by actual generic certificates | partial: weighted minimum (exact + collision) landed; explicit family/coverage landed; direct-baseline candidate landed (`DirectBaseline.*`); weighted-cost fold (guide §2.1) landed; Pareto/report remaining | §2, §5 |
| L5 structural projection | `postResetWithLaw_tv_eq_preResetDestAllocLaw_tv`, `projectedError_le_fullPreReset_tv`, `biasedTwoPileKernel_projected_bound` | Reuse these. A generic contraction is not the sharper bound | landed structural | §4 |
| L5 quantitative projection | independent `check_boundary_and_optimizer.py` | Prove inverse prefix/suffix bound n/(4a) and integrate actual physical cut and finite terminal riffles; proposed 66 witness. If pursuing a different bound, demonstrate actual improvement or substantiate no-improvement in specified family, not failure to formalize | open | §3–4 |
| L5 bias | `biasedLabels_mass`, `biasedRankLaw`, `biasedTwoPileKernel`; toy compiled numbers | Prove or otherwise certify model-specific projected error; IID pmax route, explicit orientation; synthetic sensitivity grid can remain exact Python, clearly labelled | partial | §4.5 |
| L6 core | G0–G8 table below | All nondeferred rows completed, not merely listed | open | §5–6 |
| L6 audit | `reviews/2026-11-29-headline-certificates-axiom-audit.md` and addendum | Final semantic and transitive audit after all new headline certificates, build/verify and docs/exports/tests/manifest | partial | §6 |

## Remaining core gates (original G0–G8; C0–C8 crosswalk)

| Gate | Existing foundation | Acceptance to reconcile / finish | Status |
|---|---|---|---|
| G0/C0 | `dev/verify_next_phase.sh`, theorem manifest, prior builds | Current inventories and actual target builds incl. previous missing Commander/utility modules; record evidence/performance baseline rather than rescan every edit | refresh |
| G1 | `TwoPile`, `G1EdgeCases`, `AllocationProjection` | Generic Deck, membership, equivalence/surjectivity, N=0/m=0/m=N examples, independent of Commander | landed foundation; check old acceptance |
| G2 | `TwoPileFiber`, `HistogramFiber`, disintegration, `MultiPileFiber` | Fiber counts and uniform lift, verify Commander specializations and small examples | landed foundation; check old acceptance |
| G3 | `SubsetExchange`, `PhysicalSwap`, `LiteralSwapKernel`, `FixedPairExchange` | Arbitrary legal N,m,k membership law, zero k, symmetry/stationarity and concrete physical square; check exact Commander instance | landed two-pile foundation; check old acceptance |
| G4 | `BLRefinement`, A3 and TerminalReset | Unconditional concrete A3 bridge and generic BL refinement; check no invented exchange assumption | landed foundation; check old acceptance |
| G5/C1,C3 | `HistogramCounts`, `FixedPairExchange.fixedPairHist_comp_square`, `fixedPairQuotient_uniform_fiber_lift`, `MultiPileOrbit` | Arbitrary-pile physical swap, reachable histogram margins and stationary mass link, two-pile reduction and compiled 3-pile example; do not block on excluded ProfileCount | partial |
| G6/C2,C3,C4 | `glueBlocks_preservesEveryPile`, two-pile corrected U and `RiffleSchedule` | Arbitrary-pile embedded local laws, zero piles/zero riffles, genuine finite list, general TV comparison and terminal bound | partial |
| G7/C6 | `ChangingPiles`, `DealDraw`, `DealBatch`, `IndexedTransfer.indexedTransfer_reference`, `tuple_uniform_law`, `indexedRun_reference` | Actual heterogeneous ordered run, legal capacity changes, conditional transfer projection, uniform reference, perturbation and compiled 12-card toy; no dependent inductive carrier needed | open / not excluded |
| G8/C5,C7 | `positionSwapKernel_tv_run_uniform_of_law`, `histObserve_run`, L4 fold | Exact position-swap allocation/histogram commuting square + inherited finite-N bound from every initial law; generic cost/protocol certificates and non-Commander examples; weighted bounded optimization | partial |
| C8 | Existing docs/exports/tests | Current README/findings, model scopes, exact computation and cost reports, build targets; review all remaining core items against original gate table | open |

For earlier gate details use [original roadmap](roadmaps/2026-11-15-arbitrary-finite-deck-generalization.md) §5 and [master plan](proof-strategies/2026-11-28-master-completion-plan.md) §1. The guide supplies dependency order, not a substitute for these acceptance statements.

## Explicit exclusions and completion guard

- ProfileCount/A1.2 and its blocked raw-subtype/profile-count bridge: preserve WIP; do not import it into canonical builds. Explicit histogram evaluator depending on this excluded bridge is scoped separately, not permission to abandon structural G5.
- Global actual-TV optimality, asymptotic cutoff/spectral theory, empirical human-shuffle fitting, permutation enumeration at N=99, optional G9 research. No demand for F5-B full-deck global optimality. Direct **bounded-model** baseline remains required.
- No blanket deferral of G0/G8/F5-adjacent obligations, no newly parked G7. Any ambiguity that materially changes scope must be resolved by operator, not silently by the agent or auditor.

For each open/partial row, add `status`, `HEAD`, `canonical declaration`, `actual statement/model assumptions`, `build command/result`, and `next obstruction` as appropriate. A completed row is not a completed goal. Final gate requires all nonexcluded core rows complete, actual semantic evidence and the final audit. If genuinely blocked after alternate representations and independent work, report the blocker rather than claim success. Keep earlier logs and audits as history; do not alter harness state via this document.
