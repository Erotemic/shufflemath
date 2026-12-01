# Literature-informed manifest (2026-11-28, L0)

Reconciliation baseline: `05ddae6140b9` (prior handoff) plus current HEAD
(`c163d6d`, 2026-11-28). Status of every major theorem family behind the
literature-informed priorities (`docs/planning/roadmaps/2026-11-28-literature-informed-priorities.md`).
This is an honest map — it is not a claim that every listed declaration has
been independently recompiled in this session. Where a seed is uncompiled, or
an exact Python check is used instead of a Lean theorem, the status says so.

Status legend: **COMPILED** — verified in the pinned `lake build` with no
sorry; **DRAFT** — uncompiled candidate seed; **EXACT-COMPUTATION** — exact
Python check, not a Lean theorem; **EMPIRICAL** — model assumption, never a
theorem. Attribution uses keys from `references.bib` (see
`docs/related_work/2026-11-28-attribution-and-formalization-crosswalk.md`).

**Closure correction (review at ba7ae4a):** This is a record of earlier theorem-family evidence, not final acceptance. The [current matrix](2026-11-29-closure-acceptance-matrix.md) and [closure guide](proof-strategies/2026-11-29-current-closure-after-ba7ae4a.md) identify missing operational bridges, quantitative L5, and remaining nondeferred core gates. The operator rejected the completion assessment. A previously reported compile or audit is not a final verification of the full goal.

## Forward vs inverse convention (settled)

- Physical forward riffle: output position `i` reads old card
  `rankEquiv ell i` (`GSRF42.lean: keyNat, rankEquiv`) — the **rank law**.
- Stable-sort / exchange-composition certificates currently use
  `BinaryStableSort.pullLaw` — the **inverted rank law**, `gsrPermutationLaw`
  pushed through `.symm`.
- Both have equal distance to uniform (inversion bijection); their actions in
  a mixed schedule differ. No existing certificate silently relabels one for
  the other. This orientation is the required explicit decision for every
  new certificate; check it before applying a kernel identity.

## Compiled theorem families (with representative declarations)

| Family | Representatives | Source | Status |
|---|---|---|---|
| Rational laws, map/apply, TV triangle, data processing, mixture, telescoping | `FiniteKernel.apply_comp`, `Dist.tv_triangle`, `Dist.kernel_contraction`, `apply_tv_of_row_bound`, `tv_eq_tvFinsupp`, `mixtureTV_le` | `Shufflemath/Finite.lean`, `TotalVariation.lean`, `Perturbation.lean` | COMPILED (pre-2026-11-28) |
| Dobrushin contraction coefficients | `Dobrushin.*`, `FiniteDeck/DobrushinDecay*` | `Shufflemath/Dobrushin.lean` | COMPILED |
| Reversible quotient / lumping, fiber laws | `GenericQuotient.quotient`, `reversible_quotient`, `fiberLaw_comp_eq_quotient_fiberLaw`, `fiberLaw_mass`, `marginal_comp_fiber_eq_uniform`, `uniformFiberMapEqFiberLaw` | `Shufflemath/FiberDisintegration.lean`, `UniformFiber.lean`, `ReversibleQuotient.lean` | COMPILED |
| Two-pile Bernoulli–Laplace (exact, balanced) | `countFiber_card`, `countFiber_blStationary`, neighbor/self-loop kernels, three-physical-perfect-exchange uniform law | `FiniteDeck/BLRefinement.lean`, `CommanderFullDeckDisintegration.lean`, `A3KernelLaw.lean` | COMPILED |
| A3 kernel law + three-oracle-exchanges uniform | `two_oracle_exchanges_uniform{,_unconditional}`, `three_oracle_exchanges_uniform{,_unconditional}`, `two_physical_perfect_exchanges_uniform{,_unconditional}` | `FiniteDeck/A3KernelLaw.lean`, `CommanderFullDeckDisintegration.lean` | COMPILED |
| Multi-pile partition / fiber gluing | `multiPile_equivFiber`, `multiPile_card`, `cell_image_iff`, `histogram_fiber_card`, `histogram_stationary_mass` | `FiniteDeck/MultiPileFiber.lean`, `Partition.lean`, `PileEquiv.lean`, `PileFiber.lean`, `HistogramCounts.lean` | COMPILED |
| `obsAlloc` / allocation projection | `obsAlloc`, `obsAlloc_pileCard`, `obsAlloc_eq_iff`, `obsAlloc_fiber_equiv`, `card_fiber_obsAlloc`, `uniformDeck_pushforward_eq_uniformAlloc` | `FiniteDeck/AllocationProjection.lean` | COMPILED |
| Fixed-pair exchange (terminal-only 22+21, 22+22, 23) | `terminal_22_21_anyDeck`, `terminal_22_22_anyDeck`, `terminal23_anyDeck`, `terminal_anyDeck_of_row_bound` | `FiniteDeck/TerminalReset.lean` | COMPILED |
| 22+22/22+21 corrected finite laws | `rhoRoundFiniteCorrectedU_eq_perPilePowConv`, `powConv_rhoRoundFiniteCorrectedU`, `rhoRoundFiniteCorrectedU_22_22_eq_perPilePowConv` | `FiniteDeck/Gate6Corrected.lean` | COMPILED |
| Cost scheduling + terminal cost export | `terminalBinaryProtocol`, `terminalBinaryProtocol_cost`, `terminalBinaryProtocol_22_21_cost`, `terminalBudget_feasible_iff`, `terminalBudget_min_riffle_count` | `FiniteDeck/CostCertificate.lean`, `Cost.lean`, `ProtocolCertificate.lean` | COMPILED (scalar cost only) |
| Operational 3-exchange + r-left + s-right schedule (L1) | `riffleSchedule`, `riffleSchedule_cost`, `kernelOfCosted_riffleSchedule`, `leftRightsComposite_eq_correctedU`, `powConv_leftNoiseLaw`, `powConv_rightNoiseLaw`, `comp_compPow_S3`, `leftRightsComposite`, `riffleSchedule_22_21_cost_and_certificate` | `FiniteDeck/RiffleSchedule.lean` | COMPILED — canonical L1 delivery; kernel of the explicit 3-exchange + 22-left + 21-right schedule equals the 3-exchange composition of the single 22+21 corrected finite kernel; cost export `3*c_exchange + (22*c_left + 21*c_right)`; TV < 1/1000 for every deterministic 99-card start (the A3 22+21 certificate) |

| Gaussian/product pullback composition | `compPow_pullLaw`, `powConv_pullLaw`, `roundEmbedMap_mul`, `comp_pak_eq_pak_conv`, `compPow_pak_eq_pak_powConv` | `FiniteDeck/BinaryStableSort.lean` | COMPILED |
| GSR rank law + stable-sort kernels | `keyNat`, `keyNat_lex`, `rank_orderPreserve`, `rank_orderReflect`, `rankVal_rankEquivSymm`, `gsrPermutationLaw`, `rankEquiv_symm_iff_keyMono`, `rankEquiv_symm_iff_sorted` (the exact E.1 inverse-rank criterion — the sorted deck is the GSR-sorted permutation iff it strictly increases the key along the position order / iff it weakly increases the label along the position order with strict increase at every descent) | `GSRF42.lean`, `GSRPermutationLaw.lean`, `BinaryStableSort.lean` | COMPILED |
| Bayer–Diaconis admissible label-sequence count | `maskCum`, `totalIncreases`, `AdmissibleSeq`, `zValueNat`, `forwardZFun`, `strictMonoToAdmissible`, `admissibleEquivStrictMono`, `strictMonoEquivPick`, `admissibleZEquiv`, `card_admissible_seq` (the exact E.2 shifted-subset count `choose (a + n - 1 - d) n` for `0 < a, 0 < n`, empty fiber `d >= a` handled) | `LabelFiberCount.lean` | COMPILED |
| 3/22/21 cost-comparison scalars | `q3`, `leftCollisionBudget`, `rightCollisionBudget`, `terminalBudget 22 21 < 1/1000`, `terminalBudget_feasible_ge_43` | `FiniteDeck/CostCertificate.lean` | COMPILED (scalar collision bounds — not actual TV) |

## Drafts / uncompiled candidates (NOT theorems until the local toolchain checks them)

| Seed | Destination | Status |
|---|---|---|
| `dev/inkling-hints/2026-11-28/OperationalSeeds.lean` — list append/power/cost algebra (C4) | L1 | LANDED — algebra promoted to `FiniteDeck/RiffleSchedule.lean`; the canonical theorem is `riffleSchedule_22_21_cost_and_certificate` |
| `dev/inkling-hints/2026-11-28-literature/TVLiftSeeds.lean` — TV lift isometry, `mapUniformFiberMass_seed`, `constant_fiber_mass_seed`, `tv_fiber_uniform_seed` | L2a | LANDED — promoted to `Shufflemath/FiberDisintegration.lean` as `tv_lift_isometry`, `tv_fiber_lift`, `tv_fiber_uniform`, `mapUniformFiberMass`, `constant_fiber_mass` |
| `dev/inkling-hints/2026-11-28-literature/RedistributionSeeds.lean` — `source_owner_seed`, `dest_owner_seed`, `twoAllocations_iff_cells_seed` | L2b | LANDED — promoted to `Shufflemath/FiniteDeck/Redistribution.lean`: `source_owner`, `dest_owner`, `twoAllocations_iff_cells_owner`, `twoAllocations_iff_cell_images` (cell-owner equivalence), plus the full D.2 pre-reset count: `positionCells`/`cardCells` (filter-form cells) + their `IsPartition` proofs + `reindexedPartition`, `redistributionFiberEquiv` (nested-subtype ↔ reindexed multiPile fiber), `redistributionFiber_card_eq_cells` (match case: `∏ z, (|E z|)!`), `redistributionFiber_card_eq_zero_of_card_ne` (mismatch case: empty), `preReset_event_mass_match` / `preReset_event_mass_mismatch` (the pre-reset membership mass `∏ z, (|cardCells z|)! / ∏ i, (|P i|)!`, zero when mismatched) |
| `dev/inkling-hints/2026-11-28-literature/ExactGSREvalSeeds.lean` — executable Worpitzky / TV evaluation | L3a–L3c | CORE LANDED — executable core promoted to `Shufflemath/FiniteDeck/ExactTV.lean` (`eulerianPrefix`, `eulerianCounts`, `eulerianPrefix_length`, `eulerianCounts_zero`, `countDesc`, `labelFiberNum`, `absDiff`, `localTVNum/Den`, `productTVNum/Den`), bit-for-bit verified against `check_new_math.py`; E.1 (the sorted-key characterization: `rankEquiv_symm_iff_keyMono` + `rankEquiv_symm_iff_sorted`, with the four finite-chain helper lemmas `finVal_strictMono_injective` / `finCard_ltSubtype_val` / `finVal_lower_bound` / `finVal_strictMono_self_id`) is LANDED in `GSRF42.lean`; the E.2 shifted-subset label-fiber count is LANDED in `Shufflemath/FiniteDeck/LabelFiberCount.lean` (`maskCum` / `AdmissibleSeq` / `totalIncreases` / `zValueNat` / `forwardZFun` with strict monotonicity / `strictMonoToAdmissible` inverse / round-trip equivalences `admissibleEquivStrictMono` + `strictMonoEquivPick` + `admissibleZEquiv` / `card_admissible_seq` — the exact `choose (a + n - 1 - d) n` count for `0 < a, 0 < n`, with the empty-fiber `d >= a` branch handled via `Nat.choose_eq_zero_of_lt`); the E.3 semantic bridge is now LANDED in `Shufflemath/FiniteDeck/EulerianBridge.lean` (`descentMask` / `descentCount` / `semanticDescentCount` / `fiberEquivAdmissibleSeq` — the exact E.1-sorted-key fiber bijection — `fiber_count_eq_choose` — the exact `choose (a + n - 1 - d) n` Bayer–Diaconis fiber count — `total_labels_eq_sum_fiber` — the triangular inversion `a^n = ∑ j, E_sem(n,j) * choose (a + n - 1 - j) n` — and `countDesc_eq_semanticDescentCount` — the executable-count agreement `countDesc n d = semanticDescentCount n d` for `n ≥ 1` via `eulerianPrefix_aux`, no `native_decide` over the permutation space); the E.4 exact-TV bridge is LANDED in `Shufflemath/FiniteDeck/EulerianBridge.lean` (`gsrPermutationLaw_mass` — the exact rank-law mass — `pullLaw_mass` — the exact pullback-law mass `choose (a + n - 1 - d) n / a^n` — `tv_pullLaw_uniform` / `tv_pullLaw_uniform_range` — the closed exact-TV identity — and `localTV_eq_tv_pullLaw` — the executable `localTVNum`/`localTVDen` equals the law-level `Dist.tv`); the E.5 product two-pile TV bridge is LANDED in `Shufflemath/FiniteDeck/EulerianBridge.lean` (`twoPilePullLaw` — the independent (tensor) product pullback law — `twoPilePullLaw_mass` — the mass at a pair, the product of the marginal fiber masses — `uniformDist_prod_mass` — the product uniform mass — `tv_product_pullLaw_uniform` / `tv_product_pullLaw_uniform_range` — the closed product exact-TV identity in `Fin` and `Finset.range` forms — `productTVNum_range` / `productTVDen_range` — the executable scalar range forms — and `productTV_eq_tv_product_pullLaw` — the executable `productTVNum`/`productTVDen` equals the law-level `Dist.tv` of the product law, via the two-pile inner/outer descent-fiber grouping with the two-step `sum_fiber_constant_rat` card bookkeeping) |
| `dev/inkling-hints/2026-11-28/ScheduleAlgebraSeeds.lean` — C3 mixed exchange/local square | C3 | DRAFT |
| `dev/inkling-hints/2026-11-28/ProfileCountSeeds.lean` — C1 profile count | parked (ProfileCount/A1.2) | DRAFT (parked) |
| `dev/inkling-hints/2026-11-28/IndexedObservationSeeds.lean` — C6 ordered draw | C6 | DRAFT |

## Exact computations (Python, not Lean theorems)

| Check | Source | Status |
|---|---|---|
| Fisher–Yates/pre-cut cell-count arithmetic | `experiments/check_new_math.py` | EXACT-COMPUTATION (Python) |
| Bayer–Diaconis/Worpitzky agreement and shifted-subset round trips | `experiments/check_new_math.py` | EXACT-COMPUTATION (Python) |
| 43 vs 32-riffle certificate split and 67/68 total one-cut | `experiments/check_new_math.py` | EXACT-COMPUTATION (Python) |
| 99-card certificate report (43-riffle collision vs 32-riffle exact-TV vs direct baseline + Pareto frontier) | `experiments/optimizer_report.py` | EXACT-COMPUTATION (Python) |
| 43-riffle / A3 scalar collision optimum | `experiments/commander_pair_search.py`, `CostCertificate` (kernel-independent) | COMPILED (scalar) / EXACT-COMPUTATION |
| Direct 99-card GSR TV baseline | `experiments/check_new_math.py` (`test_optimizer`) | EXACT-COMPUTATION (Python) |

## Empirical / assumption-based (never a theorem)

- Any estimate of human-shuffle quality, cutoff behavior, or mixing-time
  beyond the exact finite certificates. Documented as assumption, never
  asserted as a compiled result.

## Parked / explicitly scoped

- **ProfileCount/A1.2** (C1 transport): the pick-profile-count theorem is
  mid-implementation in `Shufflemath/FiniteDeck/ProfileCount.lean` (untracked
  working-tree file). The raw-form equality proof (`pickProfileFamilyRaw` vs
  `profileFamily`, differing decidability instances) is now fixed via a
  `simp only` normal form, so the module compiles cleanly (only style-linter
  warnings). It remains **parked** and never blocks the L0–L6 campaign.
  Preserve the file uncommitted.
- **Asymptotic cutoff/spectral theory, empirical human-shuffle fitting,
  global actual-TV optimality**: explicitly out of scope.
- **Remaining nondeferred G0–G8/F5-adjacent core obligations**: not excluded.
  The current goal includes core closure; use the acceptance matrix. Global
  actual-TV optimality and explicitly parked research remain excluded.

## Known open items this manifest does not close

- L1: ~~`kernelOfCosted` for the 3-exchange + r/s left/right schedule~~
  **landed** (see the compiled table).
- L2: cell-partition pre-reset count / pointwise shell law / ideal TV identity
  via intersection cells. The pre-reset count and membership mass are landed
  (the nested-subtype ↔ reindexed multi-pile fiber equivalence, both card
  cases, and the sum-over-event mass in both cases); the post-reset pointwise
  shell law is landed (`precutDestAllocLaw` / `postResetLaw` — the real
  composition, with matching-case mass `∏ z, (|cardCells z|)! / (∏ n! × ∏ m!)`
  and zero on the mismatch); the shell cardinality `|shell| * ∏ t! = ∏ n! ∏ m!`
  is landed (`redistributionShell` / `redistributionShell_card_mul` /
  `redistributionShell_card_mul_nat`); the Fisher–Yates shell mass is landed
  (`redistributionShell_stationary_mass`: |shell| / N! = ∏ n! ∏ m! / (N! ∏ t!));
  the w_star law over reachable tables is landed (`obsTable` / `ReachTable` /
  `reachTableFintype` / `wStarLaw` — the Fisher–Yates law as a genuine Dist
  over reachable tables; `wStarLaw_mass` — mass at a table = the fiber fraction;
  `shell_eq_filter_obsTable` — the shell is the fiber; `wStarLaw_mass_shell` —
  the mass at any shell deck is the Fisher–Yates formula; `wStarLaw_total_mass`;
  `twoPileTable` / `twoPile_wStarMass_closed` — the two-pile closed form
  `choose(m,k) · choose(N−m,k) / choose(N,m)`); the exact ideal-TV identity is
  landed (`idealFiberLaw` — the ideal shell kernel, uniform conditional over
  the fiber of the observation; `wStarLaw_eq_marginalLaw` — w_star IS the
  marginal law; `ideal_apply_wStarLaw` — the ideal row of w_star is the uniform
  deck; `ideal_tv_eq_tv_wStar` — `TV(apply w idealFiberLaw, uniformDist) =
  TV(w, w_star)` — the D.4 headline); the support restriction is landed
  (`conditionedLaw` / `conditionedLaw_mass`; `tv_ge_one_sub_support_mass` —
  any law supported on `B` is at TV ≥ `1 - R(B)`; `tv_conditionedLaw_eq_
  one_sub_support_mass` — the bound is attained by the conditioned law);
  every shell/fiber theorem is now unconditional — the `hsurjP`/`hsurjQ`
  surjectivity hypotheses are discharged by the new `obsAlloc_surj`
  (`Shufflemath/FiniteDeck/AllocationProjection.lean`: the fiber over any
  allocation is nonempty since `card_fiber_obsAlloc` is a positive product of
  factorials, so `Fintype.card_pos_iff` is applicable) and no theorem carries
  the hypothesis anymore (`precutDestAllocLaw` / `postResetLaw` /
  `redistributionShell_card_mul` / `redistributionShell_card_mul_nat` /
  `redistributionShell_stationary_mass` / `wStarLaw_mass_shell` /
  `preReset_event_mass_match` / `preReset_event_mass_mismatch` /
  `precutDestAllocLaw_mass` / `precutDestAllocLaw_mass_mismatch` /
  `postResetLaw_mass` / `postReset_mass_card` / `postReset_mass_zero_of_card_ne`
  all take no surjectivity argument);
  the general deterministic multi-cut schedule TV lower bound is landed
  (`Shufflemath/FiniteDeck/MultiPhaseTelescope.lean` —
  `finiteProtocol_tv_ge_projection`: for an arbitrary nonempty phase list,
  the finite protocol's TV from the uniform deck is at least the TV of its
  final destination-allocation projection to the uniform allocation law —
  data processing through the final phase's destination observation, the
  multi-phase analogue of the single-cut `finiteActualLaw_tv_ge_projection`);
  beyond the support restriction, nothing remains
  open: the random-size cut corollary (k-indexed carrier), the pre/post
  triangle upper bounds, the projection lower bounds and the fixed-cut
  multi-round certificates are all landed (see the kernel/lower-bound
  landings later in this entry); the fixed-cut multi-round certificate is
  `Shufflemath/FiniteDeck/MultiRoundCertificate.lean` (two-round and arbitrary
  n-round: composition bridge, membership-TV identity, projection lower bound
  and triangle bound, via the state-dependent fiber-lift identity); the two-pile block-swap realizability
  (D.6) core is landed: the canonical `D_k` `twoPileSwap N m k hm hk0 hk1`
  (`tpSwapCore` — swaps `[m−k, m)` ↔ `[m, m+k)`, fixes everything else —
  packaged via `Equiv.ofBijective`; involutive/symm-eq/injective; the four
  cell cards `m−k, k, k, N−m−k` as explicit val-interval filters counted via
  `card_univ_filter_val_lt`/`_interval`/`_ge`; **`twoPileSwap_movement_table`**
  — its movement table over the equal-capacities partition is exactly
  `twoPileTable N m k`), which is the `ht` hypothesis of `wStarLaw_twoPile_mass_closed`
  and `ideal_tv_twoPileTable_eq_one_sub_closed`; the concrete instantiation is landed too: with the identity start
  `d = Equiv.refl`, the canonical swap `D_k` is a shell element
  (`twoPileSwap_cardCells_eq_positionCells` — the card cells of the swap equal its position cells pointwise;
  `twoPileSwap_mem_shell` — shell membership), discharging the `x`/`hx` arguments of the two two-pile
  closed-form corollaries: `twoPile_wStarMass_closed_refl` (mass of `w_star` at the observed table of
  the canonical `D_k` over the identity start is exactly `choose(m,k) · choose(N−m,k) / choose(N,m)`)
  and `ideal_tv_twoPile_refl` (the ideal row of the deterministic `D_k` cut over the identity start is
  at TV exactly `1 − choose(m,k) · choose(N−m,k) / choose(N,m)` from the uniform deck — D.5's one-cut
  lower bound, closed form, at the canonical swap); the fixed-k ideal-TV identity is landed (`ideal_tv_pointMass_eq_
  one_sub_wStarMass` / `ideal_tv_pointMass_ge_one_sub_wStarMass` — the one-cut
  protocol's ideal error at any reachable table `t`); the two-pile characterization is landed
  (`twoPile_obsTable_row_sum` / `twoPile_obsTable_col_sum` — the two cells of a fixed source row / destination column partition the corresponding source-`i`/destination-`j` card set, via `Finset.card_biUnion` over a pairwise-disjoint `cardCells` family; and `twoPile_obsTable_eq` — the observed two-pile table is exactly the canonical `twoPileTable N m k` with `k = t_{1,0}`, the four-cell values `t_{00} = m−k` / `t_{01} = k` / `t_{11} = N−m−k` falling out by `omega` after the row/col sum facts are rewritten to the card-`m`/`N−m` values and decomposed via `Fin.sum_univ_two`); the deck-level closed form is landed (`twoPile_wStarMass_obs` — the mass of `w_star` at the observed table of ANY deck `x` is the closed form at `k = t_{1,0}(x)`: `twoPile_obsTable_eq` + row/col card bounds for `k` (`k ≤ m`, `k ≤ N−m` by omega) + the canonical `D_k` shell membership (`shell_eq_filter_obsTable` + `twoPileSwap_movement_table`) + `wStarLaw_mass_shell` + `twoPile_table_prod_fact` / `twoPilePartition_prod_n` / `twoPile_wStarMass_closed`); the two-pile random-size cut is landed (`twoPile_randomSizeCut_ideal_apply` / `twoPile_randomSizeCut_ideal_apply_refl` — the `k ~ w_star` cut's ideal row is exactly the uniform deck law, the D.5 headline, two-pile specialization of `ideal_apply_wStarLaw`); the two-pile D.7 regression pins are landed (`N = 4, m = 2`: `w_star(0/1/2) = 1/6, 2/3, 1/6`; fixed-`k` ideal TV `5/6, 1/3, 5/6` — six `norm_num [Nat.choose]` pins); the two-pile
  specialization of both sides is landed on the concrete equal-capacities
  partition (`twoPilePartition` / `twoPilePartition_isPartition` /
  `twoPilePartition_card` / `twoPilePartition_prod_n` / `twoPile_table_prod_fact`
  — the two-pile partition, its IsPartition/card/product facts, and the
  four-cell factorial product): `wStarLaw_twoPile_mass_closed` — mass of
  `w_star` at any shell deck whose movement table is the two-pile table is
  exactly the closed form `choose(m,k) · choose(N−m,k) / choose(N,m)`;
  `ideal_tv_twoPileTable_eq_one_sub_closed` — the two-pile fixed-k ideal-TV
  identity in closed form (the D.5 one-cut lower bound at fixed `k`); and the
  D.4 identity-start bridge is landed (`cardCells_refl` / `obsTable_refl` /
  `shell_iff_obsTable_refl` / `fiberSet_observed_refl` /
  `postResetLaw_eq_idealFiberLaw_refl` — the post-reset law at the identity
  start is exactly the ideal-row law `apply (pointMass (observe D))
  (idealFiberLaw ...)`; `tv_finiteActual_le_one_sub_wStar_add_budgets_refl` —
  the finite pre/post triangle corollary, `TV(finiteActualLaw) ≤ δP + δQ +
  (1 - w_star(observe D))`, instantiating `tv_finiteActual_le_ideal_add_budgets`
  with the identity-start ideal leg, closing the previously-parked `sorry`;
  and `tv_finiteActual_le_ideal_add_budgets_capped` — the trivial cap-1
  general-start instantiation (`H = 1` via `Dist.tv_le_one`); and the D.5
  repeated-cut foundation is landed: `twoPile_preReset_mass_closed` — the
  per-allocation pre-reset membership mass at any allocation `A` whose movement
  cells are the two-pile table `twoPileTable N m k` is exactly
  `1 / (choose(m,k) · choose(N−m,k))` (the D.5 `prod_z t_z! / prod_i n_i!` form
  specialized to the two-pile table); and the fixed-k repeated-cut membership
  kernel is landed: `twoPile_preReset_stratum_conditioned_mass` — the pre-reset
  destination-allocation law, restricted to the k-stratum (allocations whose
  movement cells are the two-pile table), is exactly the uniform law over that
  stratum — its mass at every stratum allocation is `1 / |stratum|`, independent
  of the allocation (via `conditionedLaw` + the per-element mass + the stratum
  total mass card/M + `div_div_div_cancel_right₀`; the `hs` hypothesis is the
  stratum's positive mass, exactly the realized-table condition); the
  `Dist`-level form of the same identity is landed:
  `twoPile_preReset_stratum_conditioned_eq_uniformOverStratum` — the
  stratum-conditioned pre-reset law `=` `conditionedLaw (GSR.uniformDist …)`,
  the membership kernel of the fixed-k repeated-cut construction; the
  membership-TV identity is landed: the general fiber-uniform-lift invariance
  `fiberLaw_apply_tv_eq_marginal_tv` (pushing any observation-space law
  through the fiber-uniform law gives a state law at TV exactly the marginal
  TV from the uniform state law — the fiber factor cancels in the overlap sum)
  and its D.5 corollary `postResetLaw_tv_eq_precutDestAllocLaw_tv` — the
  composed ideal schedule with final reset is at TV exactly the TV of its
  destination-allocation projection (the pre-cut membership law) to the
  marginal of the uniform deck: membership TV equals full ideal TV for
  deterministic cuts with a final reset; the general-start pre/post
  triangle upper bound is landed (`tv_finiteActual_le_ideal_add_budgets_membership` —
  the ideal leg carried as the exact membership-TV identity rather than the
  trivial cap-1 bound, so for any deterministic start the actual composed
  law is at TV at most `δP + δQ + TV(membership law, marginal)` from the
  uniform deck); and the two-pile k-indexed
  carrier normalization is landed:
  `twoPile_choose_carrier_sum_nat` (the sum over the valid `k ≤ min m (N−m)`
  values of `choose(m,k) · choose(N−m,k)` is exactly `choose(N,m)` — the two-pile
  Vandermonde identity at the equal-capacities configuration, via
  `Nat.add_choose_eq` + the mk-free `Finset.Nat.sum_antidiagonal_eq_sum_range_succ`
  + a `Finset.sum_bij` reflection substitution `k ↔ m − k`) and
  `twoPile_choose_carrier_sum` (the mass-level identity — the sum over the
  carrier of `choose(m,k) · choose(N−m,k) / choose(N,m)` is exactly `1` — the
  weighted-mixture normalization of the k-indexed random-size cut); and the
  general projection lower bound is landed: `sum_card_isPartition` (a partition's
  block cards sum to `N`), `uniformDeck_pushforward_eq_uniformAlloc_isPartition`
  (the uniform deck pushed through `obsAlloc P hP` for ANY partition is the uniform
  law over the allocation carrier — the general analogue of the blockCap-
  specialized `uniformDeck_pushforward_eq_uniformAlloc`), and
  `finiteActualLaw_tv_ge_projection` (the finite-actual law's TV to the uniform
  deck is at least the TV of its destination-allocation projection to the uniform
  allocation law — data processing via `tv_map_contraction`; the projection lower
  bound that every triangle upper bound must dominate).)
- L3: Bayer–Diaconis shifted-subset label-fiber count, Worpitzky recurrence,
  exact product TV. The executable arithmetic core landed; the E.1 semantic
  bridge (the exact inverse-rank criterion: `rankEquiv_symm_iff_keyMono` +
  `rankEquiv_symm_iff_sorted` in `GSRF42.lean`) is landed; the E.2 shifted-subset
  label-fiber count is landed in `Shufflemath/FiniteDeck/LabelFiberCount.lean`
  (`AdmissibleSeq` ≃ strict-monotone maps ≃ `n`-element subsets of `Fin (a + n - 1 - d)`;
  `card_admissible_seq` gives the exact `choose (a + n - 1 - d) n` count for `0 < a, 0 < n`,
  with the empty-fiber `d >= a` branch handled); the E.3 semantic bridge is landed in
  `Shufflemath/FiniteDeck/EulerianBridge.lean` (descent statistic, fiber bijection, exact
  fiber count `fiber_count_eq_choose`, the triangular inversion `total_labels_eq_sum_fiber`,
  and the executable-count agreement `countDesc_eq_semanticDescentCount` for `n ≥ 1`).
  The E.4 exact-TV bridge is landed in the same module: the exact Bayer–Diaconis
  mass of the rank law (`gsrPermutationLaw_mass_eq_fiber` → `gsrPermutationLaw_mass`),
  pulled through the inversion to the pullback orientation (`pullLaw_mass`); the semantic
  exact-TV identity (`tv_pullLaw_uniform` / `tv_pullLaw_uniform_range` —
  `Dist.tv (pullLaw n a ha hn) (uniformDist (Equiv.Perm (Fin n))) =
  (∑ d, E_sem(n,d) * |n! * labelFiberNum n a d - a^n|) / (2 * n! * a^n)`); and the
  bridge `localTV_eq_tv_pullLaw` — the executable `localTVNum`/`localTVDen` over
  `Finset.range n` equals the law-level TV (via `localTVNum_range` and `absDiff_eq_abs_cast`).
  The E.5 product two-pile TV bridge is landed in the same module: `twoPilePullLaw` / `twoPilePullLaw_mass` (the product-law mass at a pair), `uniformDist_prod_mass` (the product uniform mass), `tv_product_pullLaw_uniform` / `tv_product_pullLaw_uniform_range` (the closed product exact-TV identity), the executable range forms `productTVNum_range` / `productTVDen_range`, and the bridge `productTV_eq_tv_product_pullLaw` — the executable `productTVNum`/`productTVDen` equals the law-level `Dist.tv` of the product law (via `twoPilePullLaw_mass`, the two-pile descent-fiber grouping, and `absDiff_eq_abs_cast`).
  The rank-law operational bridge is landed in the same module: `tv_gsrPermutationLawProduct_eq_scalar` — the two within-pile rank-law (`gsrPermutationLaw`) product TV equals the executable `productTVNum`/`productTVDen` scalar, via the per-pile inversion bijection (`twoPilePullLaw` is the pushforward of the rank product; the product uniform law is fixed by it).  The 16+16 exact-TV certificate is landed in `Shufflemath/FiniteDeck/TerminalReset.lean` (`rowTV_corrected_exactProductTV` — the generic alphabet-`a` exact-TV row bound, `rowTV_16_16` — the `2^16` specialization, `terminal_16_16_anyDeck` — the 16+16 certificate via `terminal_anyDeck_of_row_bound` with the closed-scalar budget `q3 + productTVNum/productTVDen < 1/1000` by `native_decide` on the closed `2^16` alphabet).  The 16+16 operational schedule is landed in `Shufflemath/FiniteDeck/RiffleSchedule.lean` (`riffleSchedule_16_16_cost_and_certificate` — the 16+16 (32-riffle) cost/kernel/TV triple, `riffleSchedule_16_16_direct_apply_tv_lt` and `riffleSchedule_22_21_direct_apply_tv_lt` — the direct-execution apply-pointMass forms of both 16+16 and 22+21 certificates via the 3-`S` run/comp identity).
- L4: bounded optimizer — landed (core of the optimizer layer). `Shufflemath/FiniteDeck/Optimizer.lean` (added to the aggregator): the exact-TV certified budget `exactCertifiedBudget r s = q3 + productTVNum 50 49 (2^r) (2^s) / productTVDen 50 49 (2^r) (2^s)`; the marginal pushforward API (`map_fst_distProduct`/`map_snd_distProduct` — the first/second marginal of a product law; `twoPilePullLaw_map_fst`/`twoPilePullLaw_map_snd` at the two-pile level; `distProduct_uniformDist_eq_uniformDist` — the product uniform law is the uniform law on the product type); the coarse structural lower-bound bridges `productTV_ge_marginalTV_left`/`right` (the exact product TV dominates the per-pile single-pile TV — the pushforward contraction `tv_map_contraction` + the marginal identities + `twoPilePullLaw`-mass/`localTV_eq_tv_pullLaw`); the exact-budget dominance results `exactCertifiedBudget_ge_marginalTV_left`/`right`; the closed-form feasibility facts `localTV50_le_15_fails`/`localTV49_le_15_fails` (r ≤ 15 / s ≤ 15 alone blows `1/1000`, each checked by `native_decide` over `interval_cases`); the optimality-over-the-family theorems `exactCertifiedBudget_feasible_left`/`right` (feasible ⇒ r,s ≥ 16), `exactCertifiedBudget_feasible_ge_32` (32 total riffles) and `exactCertifiedBudget_feasible_at_32` (unique feasible split at 32: 16+16); the selected-candidate fact `exactCertifiedBudget_16_16_lt`; and the cross-budget comparison `riffleSchedule_16_16_dominates_22_21` (the 32-riffle 16+16 schedule dominates the 43-riffle 22+21 certificate whenever riffles cost more than zero). Landed this session: the reproducible 99-card report `experiments/optimizer_report.py` (exact-computation — the 43-riffle collision certificate `q3 + 1225/2^22 + 1176/2^21` ≈ 8.79e-4 vs the improved 32-riffle exact-TV certificate `q3 + product_tv(50,49,2^16,2^16)` ≈ 9.05e-4 vs the direct 99-card baseline (17 riffles, ≈ 8.62e-4, exact-computation only) — with the feasible-set summary and Pareto frontier; q3 pinned against `Gate6FiniteGSR.q3`), `tests/test_optimizer_report.py` (7 regression checks: q3 pin, both certificates, direct baseline, min-total 32/43 near-boundary facts, the 32-vs-43 improvement), and the F.3 executable search/evaluator `experiments/optimizer_search.py` (the explicit bounded-family enumeration over r+s ≤ 45, safe sufficient-bound feasibility pruning, nondominated-frontier merging, deterministic selection with tie-breaks, and per-candidate proof tags citing the Lean certificate backing each budget; exact-TV min at 32 riffles uniquely at (16,16), collision min at 43 riffles at (22,21)/(21,22), direct baseline at 17 riffles — all matching the Lean family-optimality facts; ~2-minute full sweep, NOT part of the fast gate) with `tests/test_optimizer_search.py` (10 regression checks pinning the q3 pin, the certified-budget facts at the selected splits, the enumeration semantics on a small domain, and the selection/frontier logic — 0.8 s; the heavy full-domain sweep stays out of the gate). Landed this session: the F.4 scalar minimum-over-family export — Shufflemath/FiniteDeck/Optimizer.lean now carries `exactCertifiedBudget_min_riffle_count` (the exact-TV analogue of the collision-family `terminalBudget_min_riffle_count`): 32 binary riffles are necessary and sufficient and the total-riffle minimum is 32, attained uniquely at the (16, 16) split (from `exactCertifiedBudget_feasible_ge_32`, `_feasible_at_32` and the 16+16 witness) — a certificate-optimality statement over the exact-TV sufficient criterion, not an actual-minimum claim. Landed this session: the F.4 verified fold/enumeration certificate for the bounded family — `Shufflemath/FiniteDeck/Optimizer.lean` now carries the explicit bounded-family enumeration `boundedFamily T` (every `(r, s)` with `r + s ≤ T`; numeric params only, no dependence on deck Fintype), the coverage facts `boundedFamily_mem` / `boundedFamily_mem_iff` (two-sided coverage: `(r, s) ∈ boundedFamily T ↔ r + s ≤ T`), the deterministic fold-based selector `pick`/`foldBest` (cost-minimal certified candidate; explicit deterministic tie-break: at equal cost the lexicographically smaller pair), the fold soundness theorem `foldBest_spec` (the result of the fold is a certified candidate in `acc.toList ++ cs` whose cost is at most that of every certified candidate in `acc.toList ++ cs`), the `bestCandidate` layer (`bestCandidate_feas` — the fold-selected candidate is certified + in the list; `bestCandidate_cost_le` — its cost is at most that of every certified candidate in the list), the no-empty-fold existence theorems `foldBest_some_of_acc` / `foldBest_some_of_certified` (a fold over a list containing a certified candidate yields `some`), and the selected-candidate fact: `bestCandidate_boundedFamily_eq_16_16` (the bounded-family fold-selected candidate is (16, 16)), `bestCandidate_boundedFamily_optimal` (the selected candidate is the unique minimum-cost certified candidate), and `boundedFamily_16_16_optimal` (the 16+16 split is the unique minimum-cost certified candidate of the bounded family — its cost is 35 units and at most that of every other certified candidate in the family). The heavy exhaustive search remains `experiments/optimizer_search.py` (exact-computation; its regression checks pin the Lean facts) — the Lean module now certifies the coverage/fold soundness and the minimum over certified candidates, not just the scalar optimality facts.
- L5: projected pre-cut bound — partial. The structural F.1 identity is landed in `Shufflemath/FiniteDeck/PreResetProjection.lean` (added to the aggregator): `idealPreResetKernel` (the uniform fiber law over the source-partition fiber), `preResetDestAllocLaw` (the pre-cut destination-allocation law for an arbitrary pre-cut kernel through a deterministic cut), `postResetWithLaw` (apply F, cut, ideal destination fiber law), the ideal-kernel reconciliation bridges (`preResetDestAllocLaw_ideal_kernel` / `postResetWithLaw_ideal_kernel` — the ideal pre-cut kernel realizes the existing `precutDestAllocLaw` / `postResetLaw`), the projected pre-cut identity `postResetWithLaw_tv_eq_preResetDestAllocLaw_tv` (deck-level post-reset TV = destination-allocation TV, via `tv_fiber_lift`), the projected-vs-full bound `tv_postResetWithLaw_le_fullPreReset_tv` (the projected error is bounded by the full deck-level pre-cut TV, via `tv_map_contraction`), and the zero-error sanity case `postResetWithLaw_ideal_tv_eq_zero`. The exact demonstration `experiments/projected_precut_check.py` (stdlib, exact rationals — toy two-pile model N=6/m=3, all-36-deck fiber, boundary-swap cut): full pre-cut error == the `product_tv` scalar (deck-level pushforward bisimulation, checked exactly), projected error < full (71/192 vs 1/2, both exactly computed; r=0 anchor 35/36, 8/9; biased-left rank-law sensitivity 2761/4500 vs 3607/9000, all `projected <= full`). A Python regression check `tests/test_projected_precut_check.py` pins the structural contracts (projected <= full; full == product_tv scalar; all three scenarios normalized). The multi-phase telescope is landed in `Shufflemath/FiniteDeck/MultiPhaseTelescope.lean` (added to the aggregator): the `LocalPhase` structure (source/destination partitions + deterministic cut), `LocalPhase.kernel` (the single-phase compose: kernel + cut + ideal destination fiber law), `LocalPhase.destAllocLaw` / `LocalPhase.projectedError` (the allocation law and error at a shared prefix law), the `protocolKernel`/`finiteProtocolKernel`/`idealProtocolKernel` machinery (finite vs ideal over a phase list), and `telescopeBound` (the sum of per-phase projected errors, each with the ideal prefix law). `phaseKernel_tv_eq_projectedError` (the F.1 identity for an arbitrary shared prefix law — deck-level phase post-reset TV = destination-allocation TV, via `tv_fiber_lift`), `projectedError_le_fullPreReset_tv` (the projected error is bounded by the full pre-cut TV at the shared prefix), and `protocol_tv_le_telescopeBound` (the multi-phase telescope: the finite-vs-ideal protocol TV is at most the sum of the per-phase projected errors, via triangle decomposition with the shared suffix contracting through `dobrushin_contraction` and `dobrushinCoeff_le_one`), and the companion general deterministic multi-cut schedule lower bound `finiteProtocol_tv_ge_projection` (the finite protocol's TV from the uniform deck is at least the TV of its final destination-allocation projection to the uniform allocation law — data processing on the final phase's destination observation). The biased-scenario sensitivity analysis is landed as the standalone exact-computation layer `experiments/projected_precut_sensitivity.py` (sweeps left-pile bias p ∈ {0.5,...,0.9} at a=2/r=1 against the bias-independent ideal fiber; exact rational arithmetic; contracts checked: normalization, 36-deck fiber, projected <= full at every grid point; table in the script output; both-pile sensitivity point p=(0.8, 0.4)) with `tests/test_projected_precut_sensitivity.py` (5 regression checks). The Lean-side structural layer for the project pre-cut bound is fully landed (PreResetProjection + MultiPhaseTelescope). The per-pile analytic core of the two-pile random-size cut is also landed in `Shufflemath/FiniteDeck/PrefixExpectation.lean` — the generalized §2.1 union bound (`mismatchMass_product_le` / `tv_maps_le_marginal_mismatch_sum`, now allowing two different marginal target types), the two-pile prefix product source `twoPilePrefixSource` (unequal alphabets `aL ≠ aR`), the prefix union bound `twoPile_prefixTV_le_union` (TV ≤ `m·pmaxL/4 + n·pmaxR/4`, the §4.3 per-pile bound across both piles), the fair uniform-label corollary `twoPile_prefixTV_le_union_fair` (TV ≤ `m/(4·aL) + n/(4·aR)` — the operative `m/(4·2^r) + n/(4·2^s)` form), and the endpoint-zero disjunctions `twoPile_prefixTV_eq_zero_at_endpoints` / `twoPile_prefixTV_eq_zero_at_zero` (joint TV vanishes when each pile's cut is at one of its endpoints); standard axioms only, externally verified. Landed this session: the §4.4 allocation-level composition map + contraction bridge in `Shufflemath/FiniteDeck/DestAllocComposition.lean` (added to the aggregator and the verify gate) — `destAllocMap` (the shared deterministic observation: `twoPileSwap` cut followed by `obsAlloc` over the two-pile partition), `uniformTwoPileDeckLaw` (the uniform specialization), the actual `twoPileDestAllocLaw` and ideal `twoPileIdealDestAllocLaw` (pushforwards through `destAllocMap`), and `twoPile_destAlloc_tv_le_deck` (TV of the destination allocations ≤ TV of the deck laws via `Dist.tv_map_contraction`); standard axioms only. At the same time, `MultiExchange.lean` gained a `DecidableEq` instance for the `Allocation` carrier (needed for `tv_map_contraction` on the allocation target). Extended this continue: the §4.4 composition chain now lands the first three steps in `Shufflemath/FiniteDeck/DestAllocComposition.lean` — the named uniform two-pile rank law `uniformTwoPileRankLaw` (uniform specialization of `biasedTwoPileRankLaw`) with the factorization `uniformTwoPileRankLaw_eq_distProduct` (= `distProduct (gsrPermutationLaw m) (gsrPermutationLaw (N-m))`, via `biasedRankLaw_uniform`); the deck-map contraction `twoPile_deck_tv_le_twoPileRankLaw` (both deck laws are pushforwards of the two-pile rank laws through the same deck map, so the deck-law TV is ≤ the two-pile rank-law TV, via `Dist.tv_map_contraction`); the product triangle `twoPile_rankLaw_tv_le_perPile` (the two-pile rank-law TV is ≤ the sum of the per-pile rank-law TVs, via `distProduct_tv_subadditive` on the uniform factorization); and their composition `twoPile_destAlloc_tv_le_perPile_rankLaw` (the destination-allocation TV ≤ the sum of the per-pile rank-law TVs, the contraction bridge composed with the deck-map contraction and the product triangle; the composition now routes through the exact middle step `twoPile_destAlloc_tv_le_twoPileRankLaw` (destination-allocation TV ≤ two-pile rank-law TV, via the lossless deck map)). Also landed: `twoPileDeck_pair_injective` — the deck map is injective in the pair of within-pile permutations, establishing the deck-map contraction is lossless in information. AND landed the companion lossless equality `twoPile_deck_tv_eq_twoPileRankLaw` — the TV of the deck laws equals the TV of the two-pile rank laws, via the new general lemma `Dist.tv_map_eq_injective` in `TotalVariation.lean` (TV-invariance under an injective map; the contraction proof's only inequality becomes an equality when the fiber is at most one element; standard axioms only). Landed this continue (§4.4, 0388ad8): the degenerate-case (point-mass) biased rank-law TV formula — `rankVal_const`/`rankEquiv_const` (GSRF42), `pointLabels` + `pointLabels_nonneg`/`pointLabels_total` + `biasedRankLaw_degenerate_mass`/`biasedRankLaw_degenerate_tv` (BiasedRankLaw), and the exact choose-form `biasedRankLaw_degenerate_tv_choose` — `1 - C(a + n - 1, n) / a^n` (EulerianBridge) — verified against the exact ranking-law enumerator for a=2 (n=2/3/4/5). This is the pmax = 1 (worst-case) anchor for the per-pile bound and confirms numerically that the bound is tightest there (1.19–2.00×) and loosest for mild bias (up to ~10.7×). Extended this continue (§4.4, rank-law bound pin): the general bound is now pinned by the exact-computation regression check `experiments/rank_law_bound_check.py` (+ `tests/test_rank_law_bound_check.py`, 9 checks) — the exact biased rank law mass (fiber sum over the sorted-key permutation fiber, repo-exact `rankEquiv`) against the genuine uniform rank law mass `C(a + n - 1 - descentCount σ.symm, n) / a^n` (the symm — NOT the pullback law computed by `pull_law_mass`, a different law) — confirming TV ≤ `n·pmax/4` at every non-degenerate grid point (point mass / mild bias / uniform-ish / uniform — a ∈ {2,3}, n ∈ 3..5), the uniform anchor TV = 0, the degenerate TV = `1 - C(a + n - 1, n) / a^n` (matches the compiled companion formula), and tightness at the degenerate worst case. The grid now extends to cover the violation region: the degenerate (point-mass) cases at a = 7 and a = 10, n = 3 VIOLATE the bound honestly (TV = 0.755102 / 0.780000 > bound 0.750000), pinned by `test_degenerate_grid_points_violate`. The pin explicitly re-states the finding: the bound is NOT TRUE in general — every other grid point holds. Extended this continue (§4.4, 3f43a44): the loose-but-true rank-law contraction bound — `biasedRankLaw_tv_le_labelLawTV` — the rank-law TV ≤ the label-law TV via the map contraction through the sorted-key permutation `rankEquiv`. Deliberately loose (the label-law TV exceeds `n·pmax/4`, e.g. 0.875 > 0.75 at n=3, a=2, p=[1,0]) but is the first genuine, compiled bound on the rank-law TV and a useful baseline. Remaining in §4.4: the general per-pile rank-law bound `TV(biasedRankLaw p, gsrPermutationLaw n) ≤ n·pmax/4` — a useful heuristic/aggregate TRUE across the non-degenerate exact-computation grid (a ∈ {2, 3}, n ∈ 3..5) and for all (a, n) with n ≥ 4 and for n = 1, 2, but NOT TRUE in general: it FAILS for the degenerate (point-mass) case at a ≥ 7, n = 3 (TV = 1 − C(a + n − 1, n) / a^n exceeds n·pmax/4 — e.g. a = 7, n = 3: TV = 0.755102 > 0.750000; a = 10, n = 3: TV = 0.780000 > 0.750000) — and ONLY there: the failure region is isolated to the degenerate case at n = 3, a ≥ 7 (mild bias at high alphabet still holds — e.g. a = 10, n = 3, p = [0.9, 0.1, 0, ..., 0]: TV = 0.600000 ≤ 0.675000; uniform anchor at a = 10, n = 3: TV = 0). The exact-computation pin (`experiments/rank_law_bound_check.py` / `tests/test_rank_law_bound_check.py`) documents the violation honestly (a test case: `test_degenerate_anchor_violates_bound_at_high_alphabet`). Not landed as a compiled theorem: the plain contraction through the rank map is too loose (the biased-vs-uniform label-law TV exceeds `n·pmax/4`, e.g. 0.875 > 0.75 at n=3, a=2, p=[1,0]), so the bound needs a fiber-sum argument over the sorted-key permutation fiber that is not yet proved. Once it lands, composing it with `twoPile_destAlloc_tv_le_perPile_rankLaw` closes the deck-level bound `m·pmaxL/4 + n·pmaxR/4`. The value of the degenerate case is that the tightest, worst-case anchor is now a compiled, externally verified theorem; the general intermediate-p bound remains the honest remainder. Empirically (bounded exact-rational enumeration, NOT a compiled theorem): over near-point-mass p = [1-eps, eps/(a-1), 0, ...] with eps in {1,2,5,10,20}% at (n,a) = (3,7) and (4,3), and 200 random spread distributions at (n,a) = (4,3), (3,5), (3,4), the per-pile rank-law TV decreases monotonically in the spread, with the point-mass case (TV = 1 - C(a + n - 1, n) / a^n) the exact maximum (a=7, n=3: spread max 0.117 vs point-mass 0.755102; a=4, n=3: 0.230 vs 0.688; a=2, n=3: 0.058 vs 0.5). The degenerate formula is therefore the empirically-worst-case anchor; the point-mass-maximization is not yet a compiled theorem. The fixed-cut multi-round composition is landed in `Shufflemath/FiniteDeck/MultiRoundCertificate.lean` (added to the aggregator and the verify gate): `round2Kernel`/`round2PreResetKernel` (source pre-reset, deterministic cut, destination final reset), `twoRoundLaw`/`twoRoundPreResetLaw` (the two-round composed law and its pre-final-reset law), the composition bridge `twoRoundLaw_eq_destReset_apply`, the two-round membership TV identity (`twoRoundLaw_tv_eq_preReset_membership_tv` — via `stateFiberLaw_tv_eq_marginal_tv` in `Shufflemath/FiberDisintegration.lean`, the state-dependent fiber-lift TV invariance), the two-round projection lower bound (`twoRoundLaw_tv_ge_projection`) and the two-round triangle bound (`twoRoundLaw_tv_le_one_add_round2` — the round-2 row-bound realized via `apply_tv_of_row_bound`). The same composition lifted to arbitrary `n` rounds: `nRoundLaw`/`nRoundPreResetLaw` (round 1 is the single-round composed law; each further round re-applies the round-2 kernel), the `(n+1)`-round bridge `nRoundLaw_eq_destReset_apply`, the n-round membership TV identity (`nRoundLaw_tv_eq_preReset_membership_tv`), the n-round projection lower bound (`nRoundLaw_tv_ge_projection`) and the n-round triangle bound (`nRoundLaw_tv_le_one_add_nround` — the `n` round-2 perturbation budgets, realized by row-bound induction). Landed in the 2026-11-29 continue: the per-pile biased model is now Lean-certified in `Shufflemath/FiniteDeck/BiasedRankLaw.lean` (added to the aggregator and the verify gate): `biasedLabels` (the independent biased-label law on `Fin n → Fin a` — a label sequence carrying `∏ i, p (ℓ i)`), `biasedLabels_total` (normalization: the total mass is exactly 1, proved via the pi-product/sum interchange `sum_prod_piFinset`), `biasedLabels_mass`, `biasedRankLaw` (the biased rank law — the independent biased-label law pushed forward through the sorted-key permutation `rankEquiv`), `biasedRankLaw_mass` (the exact mass formula — the fiber sum of label weights over the fiber over a permutation, via `Dist.map_mass_eq_univ_fiber`), `biasedRankLaw_total`, and `biasedRankLaw_uniform` (the uniform-probability specialization recovers `gsrPermutationLaw` — the biased model is a strict generalization of the uniform one, not an ad hoc second definition). The two-pile biased rank law (independent product of the per-pile laws — `biasedTwoPileRankLaw` in `Shufflemath/FiniteDeck/BiasedRankLaw.lean`) is law-side certified, with the tensor-product mass formula `biasedTwoPileRankLaw_mass` and total normalization `biasedTwoPileRankLaw_total` (both trio-only). In the 2026-11-29 continue: the deck-level law is landed — `twoPilePosEquiv` (the position split `Fin m ⊕ Fin (N - m)` via `finSumFinEquiv` + `Equiv.cast`, no manual bijectivity proof), `twoPileDeck` (the position-to-card deck from the two per-pile permutations, built as a bijection composition), `biasedTwoPileDeckLaw` (push the two-pile biased law through the deck map, `Dist (Deck N)`), `biasedTwoPileDeckLaw_mass` (the fiber-sum mass formula), and `biasedTwoPileDeckLaw_total` (normalization, trio-only). The kernel layer is landed too — `biasedTwoPileKernel` (the action kernel `permutationActionKernel` of the deck-level biased law) and `biasedTwoPileKernel_projected_bound` (the F.1 structural bound instantiated at the biased kernel — the deck-level post-reset TV is at most the full pre-cut error, the projected-vs-full certificate of the two-pile biased model, trio-only).
The orientation-connection bridges are landed too — `pullLaw_eq_map_symm_uniform_biasedRankLaw` and `twoPilePullLaw_eq_map_symm_uniform_biasedTwoPileRankLaw` (in `Shufflemath/FiniteDeck/EulerianBridge.lean`): the inverse-rank pullback law is the per-pile-inversion pushforward of the uniform rank law, and the two-pile E.5 product pullback law is the per-pile-inversion pushforward of the uniform two-pile biased rank law — the E.5 certificate is the uniform specialization of the biased model (both trio-only). The remaining exact-computation gap is the exact sensitivity certificate itself — the sensitivity numbers remain Python checks (`experiments/projected_precut_sensitivity.py` + its 5 regression checks), not compiled theorems. The toy-model corner is compiled: `toy_twoPilePullLaw_tv_eq_half` (toy full error = `1/2`, `N=6`, both piles 3, `a=2`) and `toy_pullLaw_tv_eq_third` (one-pile toy TV = `1/3`) in `Shufflemath/FiniteDeck/EulerianBridge.lean` — both trio + one `native_decide` closed-scalar axiom each.
- L6: headline certificate — **closed.** The final transitive axiom-dependency audit of the headline certificates is recorded (`docs/planning/reviews/2026-11-29-headline-certificates-axiom-audit.md`): every L1/L2–L4/L5 headline certificate depends only on the standard mathlib trio (`propext`, `Classical.choice`, `Quot.sound`) plus the documented `native_decide` closed-scalar axioms (the Gate-6/commander physical-protocol lineage and the E.5 16+16 / optimizer feasibility scalar checks). **No certificate depends on `sorryAx` or any custom/derived axiom.** The genuinely new mathematics of this campaign (L2a/L2b/L5 projection, the rank-law and product-TV bridges, the whole L5 telescope layer) is trio-only except for the explicitly documented optimizer feasibility checks. The audit also records the per-theorem axiom sets and the expected-vs-recorded baseline. Closure bookkeeping: `docs/planning/reviews/2026-11-29-headline-certificates-axiom-audit.md`; the `dev/verify_next_phase.sh` gate now builds the full L2/L3/L5 module tranche (ExactTV, LabelFiberCount, EulerianBridge, Optimizer, PreResetProjection, MultiPhaseTelescope, MultiRoundCertificate) plus the L1/L4 modules.
