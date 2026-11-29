# Literature-informed proof handoff: from known mathematics to operational optimization

> Reconciled at ba7ae4a: this is the original mathematical/acceptance reference, not the active queue. Read [current closure handoff](2026-11-29-current-closure-after-ba7ae4a.md) and [acceptance matrix](../2026-11-29-closure-acceptance-matrix.md). Landed L0–L3 results and fold work should not be repeated; the current matrix identifies their remaining operational bridges. ProfileCount/A1.2 is explicitly parked, while all other nondeferred core G0–G8 obligations remain required. The current goal takes precedence over obsolete execution order and optional research.


Baseline: pushed `fcee5c5171914cfd6b7ccd501039aeffc356ceb6`. GitHub compare against `05ddae6140b9` shows only documentation/hints/experiment changes, not changes to the `Shufflemath/` Lean library. Local source inspection is of the latter uploaded snapshot. Your live checkout can be ahead. Reconcile declarations before coding. These instructions supplement, not replace, the November 28 master completion plan and `docs/planning/roadmaps/2026-11-28-literature-informed-priorities.md`. The full arbitrary-finite-deck goal remains. The current critical path is minimum **certified** physical operation cost within an explicit model/search family.

## Read this first

Three proof reductions are worth prioritizing:

1. Do not build another specialized exchange-subset counting argument for the physical-cut theorem. Count the pre-reset decks that produce a given target allocation by a single `multiPile_card` on the intersection cells of two partitions. Then post-reset divides by the destination within-pile factorial product. This is a constructive, finite double-coset proof. It works for unequal source/destination pile counts and capacities. See companion D.
2. Prove the classical exact GSR law by an equivalence from admissible labelings to strictly increasing integer sequences, and hence to fixed-cardinality subsets. Existing sorted-key rank lemmas already give the semantic half. For Eulerian numbers, derive the triangular Worpitzky system from the normalization of the label law. This gives a verified recurrence without a second difficult permutation insertion/removal bijection. See companion E.
3. A pre-cut local shuffle does not need to randomize *all* order to mix the allocation. Project the local error to the outgoing card subsets before taking the TV bound, then use suffix ideal resets. For forward GSR a simple tie-breaking coupling gives a cross-category collision bound `k*(n-k)/a`, smaller than the all-pairs bound for nontrivial cuts. Do not silently transfer that proof to inverse stable-sort. See companion F.

## Execution order (each checkpoint has an independent acceptance test)

| Checkpoint | Deliverable | Depends on | Acceptance |
|---|---|---|---|
| L0 | Reconcile HEAD, export citations, choose operation orientation | none | Source manifest distinguishes compiled theorem, draft, exact Python calculation, empirical assumption |
| L1 | Operational exchange/left/right action schedule, actual TV and cost | existing `TerminalReset`, `BinaryStableSort`, previous `OperationalSeeds.lean` | theorem states `kernelOfCosted` of concrete 3/22/21 schedule, not a common placeholder kernel |
| L2a | Abstract lift/observation TV isometry and deterministic reset transport | `FiberDisintegration`, `Dist.kernel_contraction` | `TVLiftSeeds.lean` integrated with no new axioms |
| L2b | Cell-partition image equivalence and constant pre-reset count | `multiPile_card`, `cell_image_iff` | fixed redistribution, pointwise mass formula; impossible allocations have zero mass |
| L2c | Uniform ideal shell, reachable table mixture, exact ideal TV, support restriction and lower bound | L2a,b | arbitrary source/dest capacities; two-pile random-size cut as corollary; every deterministic start |
| L2d | Finite pre/post and fixed-cut multi-round certificates | L2c, local row bound | deterministic cuts not confused with independent subset selection; prove triangle bound and projection lower bound |
| L3a | Sorted-key label constraints and shifted-subset equivalence | `rank_orderPreserve`, `rank_orderReflect`, `keyNat_lex` | exact mass formula for arbitrary positive n,a; small a and zero counts handled |
| L3b | Computable descent-count recurrence via Worpitzky inversion | L3a | agrees with semantic permutation counts; no `native_decide` over `Deck 99` |
| L3c | Exact single-pile / independent product TV and row transport | L3b | 32-riffle sufficient certificate; direct 99-card baseline; correct inverse vs forward laws |
| L4 | Finite optimizer, first 99-card report | L1,L2d,L3c | actual schedule and time cost, model-specific TV certificate, finite domain and exact comparison |
| L5 | Improve pre-cut error with projected bound, include biased scenarios | L2d,L3a | optional tighter certificates, no claim of verified human-shuffling model |
| L6 | Remaining entire-campaign general gates, exports, tests, documentation | earlier master plan | all required gates reconciled; unresolved results explicitly scoped |

L1 is intentionally first and should be quick, but do not let it prevent L2/L3 work. If L2b stalls on dependent partitions, implement L3a or exact arithmetic while keeping a precise log of the lemma that failed. Do not spend another session expanding huge finite permutation types or increasing recursion/heartbeat limits. No worktrees. Work in small buildable increments; reuse the existing module/export/verification conventions and `docs/standards/commit-co-author.md`.

## Crosswalk to exact source APIs (morning snapshot)

- `Shufflemath/Finite.lean`: `Dist.map_mass_eq_univ_fiber`, `FiniteKernel.apply_comp`, `comp_assoc`, `apply_id_left`, `apply_mass_dom`, `apply_mass_finsupp`, `distProduct_mass`, `distProductFinsupp_mass`.
- `TotalVariation.lean`: `Dist.kernel_contraction`, `Dist.tv_map_contraction`, `Dist.tv_triangle`, `Dist.pairedMixtureTV`, `tv_eq_tvFinsupp`, `kernel_apply_lipschitz`, `mixtureTV_le`, `distProduct_tv_subadditive`.
- `FiberDisintegration.lean`: `fiberLaw_mass`, `fiberLaw_recovers`, `marginalLaw_mass`, `marginal_comp_fiber_eq_uniform`; `UniformFiber.lean`: `uniformFiberMapEqFiberLaw`. Use `GenericQuotient.ReachObs` carrier for finite reachable observations, not all integer functions.
- `FiniteDeck/AllocationProjection.lean`: `obsAlloc`, `obsAlloc_pileCard`, `obsAlloc_eq_iff`, `obsAlloc_fiber_equiv`, `card_fiber_obsAlloc`, `allocation_card_mul`, `uniformDeck_pushforward_eq_uniformAlloc`. Prove surjectivity from a nonempty fiber using its positive factorial cardinality, not by enumerating allocations.
- `FiniteDeck/MultiPileFiber.lean`: `multiPile_equivFiber`, `multiPile_card`; `Partition.lean`, `PileEquiv.lean`, `PileFiber.lean` implement gluing; `HistogramCounts.lean`: `cell_image_iff`, `histogram_fiber_card`, `histogram_stationary_mass`. Reindex a general finite cell index once or generalize existing `Fin k` statements. Do not create a separate counting library for each new application.
- `FiniteDeck/Gate6Corrected.lean`: `rhoRoundFiniteCorrectedU_eq_perPilePowConv`, `rhoRoundFiniteCorrected_eq_productPullLaw` (equal alphabet form), `rhoRoundFiniteCorrectedU_tv_le`; `TerminalReset.lean`: `terminal_anyDeck_of_row_bound`, `terminal_22_21_anyDeck`. `BinaryStableSort.lean`: `pullLaw`, `compPow_pullLaw`, `powConv_pullLaw`, `roundEmbedMap_mul`, `comp_pak_eq_pak_conv`, `compPow_pak_eq_pak_powConv`. `ActionConvolution.lean`: `convOf_prod`, `convOfPow_map_comp`, `convOfPow_distProductFinsupp`. See earlier operational seed, do not duplicate.
- `GSRF42.lean`: `keyNat`, `keyNat_lex`, `rankEquiv`, `rank_orderPreserve`, `rank_orderReflect`, `rankVal_rankEquivSymm`, `rankOrderKeys_monotone`. `GSRPermutationLaw.lean`: `PermutationLaw.gsrPermutationLaw` is the **rank** law; `BinaryStableSort.pullLaw` is the inverted rank law. Existing physical-action certificates use the latter. Classical forward riffle has the former as its position pullback noise. Name both, verify both.
- `GSR.lean`: `uniformLabels`, `uniformDist`, `mass_uniformDist`, `map_uniform_mass`, `map_bijective_uniformDist`, `apply_uniform_uniform_eq_product`. All general proofs before specializing large finite types.
- `ProtocolCertificate.lean`: `kernelOfCosted`, `costed_terminalTV_le`; `Cost.lean`: `CostedKernel.protocolCost` and append/cons. `CostCertificate.lean`: `terminalBinaryProtocol` is an abstract scalar schedule with a single shared kernel parameter; it is not the actual physical proof. Preserve it as scalar arithmetic, add actual schedule.

## L1 instructions (operational semantics before optimization)

1. Compile the previous `dev/inkling-hints/2026-11-28/OperationalSeeds.lean` generic list/power/cost lemmas. Check existing names before adding duplicates.
2. Let `S := TerminalReset.S`. Define embedded left noise as map of `pullLaw m 2` paired with right identity, embedded right noise vice versa. Use `roundEmbedMap` and `permutationActionKernel`. Their cost parameters may differ. `S` already models independently uniform subset selection; do not label it deterministic cut.
3. Show product embedding is multiplication of left/right embeddings, each a homomorphism; prove disjoint supports commute pointwise. Use the product noise law and `comp_pak_eq_pak_conv`. The composite of `r` left then `s` right binary operations equals `permutationActionKernel (rhoRoundFiniteCorrectedU ... (2^r) ... (2^s) ...)`. `rhoRoundFiniteCorrectedU_eq_perPilePowConv` is exactly the existing target after the algebra.
4. For forward physical riffle variant replace `pullLaw` by rank law. Inversion changes actual permutation law, not its distance to uniform. Derive repeated forward power by inversion of product in reverse order and iid factor reversal (E.5). Do not just replace the name and reuse a law equality for inverse shuffle.
5. Define actual costed list `replicate 3 exchange ++ replicate r left ++ replicate s right`. Use `kernelOfCosted` and previous algebra; then export **one theorem** containing both cost `3*c_exchange + r*c_left+s*c_right` and terminal TV < eps for all deterministic d (specialize 22,21 first). Use `TerminalReset.terminal_anyDeck_of_row_bound` for other local counts/laws. Allow setup/final concatenation costs explicitly if comparing wall clock.
6. `terminalBudget_feasible_iff` certifies 43 as a minimum of the *collision upper-bound criterion* for exactly three uniform-subset exchanges. Do not reuse its scalar lower bound to claim minimum actual TV protocol. More than 3 exchanges, random sizes, direct shuffles and different piles are separate families.

## Attribution and status

Use existing keys in `references.bib`: `diaconis2022doubleEnumeration`, `simper2024contingency`, `nestoridi2019large`, `griffin2023unequal`, `bayer1992dovetail`, `aldous1986stopping`, `fulman1998biased`, `conger2006repeated`, `kemeny1976finite`, `rogers1981markov`, `patefield1981tables`, `eberl2016fisherYates`, `mathlib4Pinned2026`. Cite the source for the mathematical result, not the hint file as though it were the original discovery. The triangular recurrence follows from the classical Worpitzky identity; we derive it directly from Bayer--Diaconis label counting, not claim a new Eulerian identity. The new pre-cut counting/projection applications are candidate constructions; don't claim research novelty without further checking. Use `docs/related_work/2026-11-28-attribution-and-formalization-crosswalk.md` and module-level references.

Seed files are **uncompiled candidates**; run `lake env lean` on one scratch file at a time, then move polished lemmas to canonical modules and run full verification. Numerical checks are exact rational regression tests, not proof of the Lean statements. Do not change live goals or mark anything complete based on this handoff alone.
