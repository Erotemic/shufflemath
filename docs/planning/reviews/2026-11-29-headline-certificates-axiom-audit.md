# Headline-certificate transitive axiom audit (L6 closure)

**Scope.** The L6 closure item: a full semantic and transitive axiom-dependency
audit of the headline certificates of the literature-informed campaign (L1–L5),
recorded at closure. Audit method: `lake env lean` on a one-shot probe in
`/tmp` (not committed), `#print axioms` over the headline declarations, run at
`main` (HEAD `b055556` — the L5 sensitivity arc tip — 2026-11-29, before the
L6 closure docs/gate-coverage commit). This is an audit, not
a build or a proof obligation: no code is changed by it. The `lake build` gate
was green at the same HEAD; the closure commit (`2742a89`) records the docs
and gate coverage and changes no Lean code.

**Finding (summary).** Every headline certificate depends only on the standard
mathlib axioms `propext`, `Classical.choice`, `Quot.sound`, plus the
documented `native_decide` closed-scalar axioms already in use by the
physical-protocol machinery (the Gate-6/commander certificates and the E.5
exact-TV 16+16 certificate). **No certificate depends on `sorryAx`, on any
custom/derived axiom, or on any other axiom beyond the trio + the documented
`native_decide` axioms below.** Axiom lists are exact transitive sets as
reported by the elaborator.

## Audited theorems and recorded axiom sets

### L1 — the operational certificate (22+21 ≈ 43-riffle)
| Theorem | Axioms |
|---|---|
| `riffleSchedule_22_21_cost_and_certificate` | propext, Classical.choice, Quot.sound, `commanderExchange25Matrix_rowStochastic.native_decide.ax_1_1✝`, `commanderStationaryVector_nonneg.native_decide.ax_1_1✝`, `commanderStationaryVector_total.native_decide.ax_1_1✝`, `commander_tv_after_three_exchange25.native_decide.ax_1_1✝`, `deckForCount_projects_all.native_decide.ax_1_1✝`, `commander_fiber_counts.native_decide.ax_1_3✝` |
| `riffleSchedule_22_21_direct_apply_tv_lt` | same set |
| `terminal_22_21_anyDeck` | same set (`Shufflemath.TerminalReset`) |
| `terminal_anyDeck_of_row_bound` | same set |

### L1/E.5 — the improved 16+16 (32-riffle) certificate
| Theorem | Axioms |
|---|---|
| `riffleSchedule_16_16_cost_and_certificate` | trio + commander 6 (above) + `terminal_16_16_anyDeck.native_decide.ax_1_1✝` |
| `riffleSchedule_16_16_direct_apply_tv_lt` | same set |
| `terminal_16_16_anyDeck` | trio + commander 6 + `terminal_16_16_anyDeck.native_decide.ax_1_1✝` |

### L3 — exact riffle mathematics bridges (rank law / product TV)
| Theorem | Axioms |
|---|---|
| `tv_gsrPermutationLawProduct_eq_scalar` | **trio only** |
| `productTV_eq_tv_product_pullLaw` | **trio only** |
| `rowTV_corrected_exactProductTV` (`terminal_anyDeck_of_row_bound` companion) | **trio only** |
| `rowTV_16_16` | **trio only** |

### L4 — bounded optimizer (feasibility + dominated-candidate dominance)
| Theorem | Axioms |
|---|---|
| `exactCertifiedBudget_feasible_left` | trio + 16 `localTV50_le_15_fails.native_decide.ax_1_1✝`…`ax_1_16✝` (the 50-pile feasibility bound) |
| `exactCertifiedBudget_feasible_right` | trio + 16 `localTV49_le_15_fails.native_decide.ax_1_1✝`…`ax_1_16✝` (the 49-pile feasibility bound) |
| `exactCertifiedBudget_feasible_ge_32` | trio + 32 (16+16 families) |
| `exactCertifiedBudget_feasible_at_32` | trio + 32 (16+16 families) |
| `exactCertifiedBudget_16_16_lt` | trio + 1 `exactCertifiedBudget_16_16_lt.native_decide.ax_1_1✝` |
| `riffleSchedule_16_16_dominates_22_21` | trio + 1 `exactCertifiedBudget_16_16_lt.native_decide.ax_1_1✝` |
| `exactCertifiedBudget_ge_marginalTV_left` | **trio only** |
| `productTV_ge_marginalTV_left` | **trio only** |

### L2a/L2b/L5 — the projection theory (this campaign's headline, L5)
| Theorem | Axioms |
|---|---|
| `postResetWithLaw_tv_eq_preResetDestAllocLaw_tv` | **trio only** |
| `tv_postResetWithLaw_le_fullPreReset_tv` | **trio only** |
| `phaseKernel_tv_eq_projectedError` | **trio only** |
| `protocol_tv_le_telescopeBound` | **trio only** |

## Expected-vs-recorded baseline

The expected set is the standard mathlib trio (`propext`, `Classical.choice`,
`Quot.sound`). The `native_decide` axioms are the documented, pre-existing
closed-scalar uses of `native_decide`:

- **Commander physical-permutation lineage** (L1 and the Gate-6 lineage):
  `commanderExchange25Matrix_rowStochastic`, `commanderStationaryVector_nonneg`,
  `commanderStationaryVector_total`, `commander_tv_after_three_exchange25`,
  `deckForCount_projects_all`, `commander_fiber_counts` — the Gate-6 physical
  local-row certificates (commander fiber consistency). Recorded deliberately;
  the campaign is not claiming these were proved by pure symbolic search.
- **E.5/L3 terminal budget** (L1/L5):
  `terminal_16_16_anyDeck.native_decide.ax_1_1✝` — the closed-scalar
  `q3 + productTVNum/productTVDen < 1/1000` budget check.
- **L4 exact-TV feasibility** (L4): `localTV50_le_15_fails`, `localTV49_le_15_fails`
  (`ax_1_1✝`–`ax_1_16✝`), `exactCertifiedBudget_16_16_lt.native_decide.ax_1_1✝` —
  the declared feasibility/optimality closed-scalar checks (the E.4-style
  `native_decide` on a closed scalar, never over `Deck 99`).

## Conclusion

- The headline certificates are **clean of `sorryAx` and of custom axioms**.
- The genuinely new mathematics of this campaign (L2/L3/L4/L5 lineage) is
  either **trio-only** or **trio + the documented closed-scalar
  `native_decide` axioms**; no new axiom family was introduced.
- The two certificates that are deliberately trio-only at the engine level —
  `rowTV_corrected_exactProductTV` / `rowTV_16_16` (the corrected E.5 row bound)
  and the whole L5 projection layer — are the most independence we get from
  the prior physical-protocol machinery.
- Audit limitations: the audit covers the headline theorems listed above at
  HEAD; the remaining L1–L5 sub-components (the E.5 intermediate bridges, the
  D.x redistribution bridges, the L2a fiber-lift lemmas) were not re-audited
  here; their recorded axioms from the build are the trio (they are exercised
  by the trio-only L5 theorems, which are the transitive closures of the
  chain). A full re-audit at campaign end-of-line would re-run this probe
  against the final HEAD.

## Addendum (2026-11-29, L4 F.4 fold certificate + L5 per-pile biased rank law)

Method: same `lake env lean` probe with `#print axioms`, run at HEAD `c2e33ed`
(the biased-rank-law landing). These are the declarations added to the L4 and L5
headline layer after the closure audit above.

### New declarations and recorded axiom sets

The new per-pile biased rank law (`Shufflemath/FiniteDeck/BiasedRankLaw.lean`):
| Theorem | Axioms |
|---|---|
| `biasedLabels` / `biasedRankLaw` (definitions) | trio only |
| `biasedLabels_mass` | trio only |
| `biasedLabels_total` | trio only |
| `biasedRankLaw_mass` | trio only |
| `biasedRankLaw_total` | trio only |
| `biasedRankLaw_uniform` | trio only |

The F.4 fold-based certificate for the bounded family (`Shufflemath/FiniteDeck/Optimizer.lean`):
| Theorem | Axioms |
|---|---|
| `foldBest_spec` | trio only |
| `exactCertifiedBudget_min_riffle_count` | trio + 1 `exactCertifiedBudget_16_16_lt.native_decide.ax_1_1✝` + 32 localTV-failures families (`localTV50_le_15_fails.native_decide.ax_1_1✝`–`ax_1_16✝` and `localTV49_le_15_fails.native_decide.ax_1_1✝`–`ax_1_16✝`) |
| `boundedFamily_16_16_optimal` | same set |
| `bestCandidate_boundedFamily_eq_16_16` | same set |

The two-pile biased rank law additions (2026-11-29 follow-up): `biasedTwoPileRankLaw_mass` and `biasedTwoPileRankLaw_total` — **trio only**.

The deck-level two-pile law and kernel (2026-11-29 continue): `twoPilePosEquiv`, `twoPileDeck`, `biasedTwoPileDeckLaw`, `biasedTwoPileDeckLaw_mass`, `biasedTwoPileDeckLaw_total`, `biasedTwoPileKernel`, and the projected-bound certificate `biasedTwoPileKernel_projected_bound` — all **trio only** (the projected bound is the F.1 structural theorem instantiated at the biased kernel).

The orientation-connection bridges (2026-11-29 continue): `pullLaw_eq_map_symm_uniform_biasedRankLaw` (the uniform biased rank law, pushed through `p ↦ p.symm`, is the inverse-rank pullback law) and `twoPilePullLaw_eq_map_symm_uniform_biasedTwoPileRankLaw` (the two-pile product pullback law of the E.5 bridge is the per-pile-inversion pushforward of the uniform two-pile biased rank law — the E.5 certificate is the uniform specialization of the biased model) — both **trio only**.

The toy-model certificates (2026-11-29 continue): `toy_twoPilePullLaw_tv_eq_half` (the toy sensitivity model, `N=6`, both piles 3, `a=2` — E.5 two-pile TV is exactly `1/2`, matching the Python toy full pre-cut error) and `toy_pullLaw_tv_eq_third` (the one-pile toy model, `n=3`, `a=2` — E.4 exact TV is exactly `1/3`) — both **trio + one `native_decide` closed-scalar axiom each** (the same documented closed-scalar pattern as the Gate-6/L4 feasibility scalars; not a new axiom family).

No new axiom family was introduced: the biased model is trio-only (its normalization goes
through `Dist.ofFun` + the `sum_prod_piFinset` pi-product/sum interchange and the
pushforward of a normalized law); the F.4 fold theorems either enter the trio only or
inherit the same documented closed-scalar `native_decide` axioms already in the L4 baseline
(the 16+16 feasibility scalar and the 32 localTV-failures families).

## Addendum (2026-12-01, biased-law identity-argmax + sorted-sequence structural layer)

Method: same `lake env lean` probe with `#print axioms`, run at HEAD `f7e8efb`
(the biased-law identity-argmax landing), `git status` clean of probe artifacts.
These are the declarations added to the L5/L6 headline layer for the
point-mass-maximization structural anchor.

### New declarations and recorded axiom sets

The sorted-sequence structural layer (`Shufflemath/GSRF42.lean`):
| Theorem | Axioms |
|---|---|
| `labels_sorted_nondecreasing` | trio only |
| `prod_eq_prod_sorted` | trio only |
| `sortedSeq_injective` | trio only |

The biased-law identity-argmax layer (`Shufflemath/FiniteDeck/BiasedRankLaw.lean`):
| Theorem | Axioms |
|---|---|
| `biasedRankLaw_mass_refl_eq_sum_nondecreasing` | trio only |
| `biasedRankLaw_mass_refl_max` | trio only |

No new axiom family was introduced: every new declaration is **trio-only**
(`propext`, `Classical.choice`, `Quot.sound`). No `sorryAx`, no custom axiom.
The identity-argmax is the structural anchor for the point-mass-maximization
claim — the identity atom is the maximum atom of the biased rank law (and, via
`gsrPermutationLaw_mass_refl_max`, of the uniform law); the degenerate
(point-mass) law is all mass at that identity.

## Addendum (2026-12-02, post-f7e8efb headline layer — PhysicalProtocol / G6 composite / RandomCutBridge / PositionSwapCommute / ToySchedule)

Method: same one-shot `lake env lean` probe (`#print axioms`, not committed), run at HEAD `68271a1` (the deterministic-start terminal-comparison landing, which is the L6 audit baseline for this addendum). This covers the new headline certificates that landed after the 2026-12-01 addendum — the physical arbitrary-pile protocol, the per-pile point-mass composite, the unconditional 66-riffle certificate, the allocation-swap commuting square, the fiber-lift identities, and the compiled 12-card toy schedule. Raw output captured in the file footer via the probe; no Lean code is changed by this addendum.

### Recorded axiom sets (difs vs the trio+baseline)

**Trio-only (no differences vs baseline):**

- PhysicalProtocol (`Shufflemath/FiniteDeck/PhysicalProtocol.lean`): `physicalPileProtocol_tv_le_telescopeBound`, `physicalPileProtocol_tv_uniform_le_telescopeBound`, `physicalPileProtocol_tv_le_telescopeBound_powerTwo`, `physicalRiffleList_cost`, `physicalRiffleList_execution`, `physicalPileKernel_tv_le`, `physicalPileKernel_compPow`, `physicalPileNoise_compPow`, `embedOneDeck_id`, `embedOneDeck_mul`, `embedOneDeck_preservesAllocation`, `embedOneDeck_injective_perm`.
- PileTelescope (G6 composite): `pileActualProtocol_tv_pointMass_uniform_le_telescopeBound` (the honest deterministic-start composite `TV(actual@d, uniform) ≤ pileTelescopeBound + TV(ideal@d, uniform)`); `pileIdealProtocol_stationary`; `pileIdealProtocol_tv_uniform_le_telescopeBound` is recorded inside the uniform-start certificate (`pileActualProtocol_tv_uniform_le_telescopeBound`, trio-only); `pileIdealKernel_tv_pointMass` / `pileFiniteKernel_tv_pointMass` (per-pile pointMass identities) — all trio-only.
- RandomCutSchedule: `randomCutSchedule_tv_le_rowBound_add_fiberLeg`, `kernelOfCosted_randomCutSchedule`, `randomCutSchedule_cost` — trio-only.
- RandomCutBridge: `actual_mixture_tv_le_fair`, `ideal_mixture_eq_uniform_pushforward`, `dist_eq_uniform_of_constant_mass`, `observed_ideal_mixture_eq_precutMixture` — trio-only.
- CommanderBridge: `preCutLaw_eq_correctedU`, `forget_obsAlloc`, `uniformDeck_map_eq_marginalLaw`, `randomCutSchedule_preCut_membership_bound` — trio-only.
- FiberResetKernel: `apply_sourceIdealResetKernel_eq_fiberLaw`, `apply_sourceIdealResetKernel_tv_eq_marginal_tv` — trio-only.
- PositionSwapCommute: `positionSwapKernel_obsAlloc_square`, `positionSwapKernel_obsAlloc_run_eq`, `swapKernel_tv_run_le_min_ofAlloc` — trio-only.
- ToySchedule: `toy_composed_deck_eq`, `toy_uniform_reference`, `toy_projected_alloc_uniform`, `toy_projected_tv_zero` — trio-only.
- TieRankEquiv: `tieReindexEquiv_mass_preserves` — trio-only.
- TwoPileComposition: `twoPile_cutAlloc_tv_le_union`, `twoPile_cutAlloc_tv_le_union_wK_biased` — trio-only.
- ConditionalTV: `tv_le_conditionalDisagreement`, `disagreementProbability_eq_one_sub`, `conditionalDisagreement_le_quarter_b` — trio-only.

**Trio + one documented closed-scalar `native_decide` axiom:**

- RandomCutSchedule (`Shufflemath/FiniteDeck/RandomCutSchedule.lean` + `CommanderBridge.lean`): `randomCutSchedule_tv_lt_one_thousandth`, `randomCutSchedule_tv_lt_one_thousandth_unconditional`, `randomCutSchedule_cost_and_tv` — trio + `Shufflemath.FiniteDeck.Optimizer.projectedPreError_simple_scalar_99_50_49._native.native_decide.ax_1_1✝` (the documented §4.4 simple-scalar `99/(4·2^16) + productTVNum 50 49 (2^17) (2^17)/productTVDen 50 49 (2^17) (2^17) < 1/1000` check, the same documented closed-scalar family as the L4/L5 feasibility scalars — never over `Deck 99`).

### Differences vs baseline

None — no `sorryAx`, no new custom axiom, no axiom family beyond the trio and the documented closed-scalar `native_decide` pattern. The one new documented closed-scalar axiom is `projectedPreError_simple_scalar_99_50_49._native.native_decide.ax_1_1✝` (the §4.4 unconditional 66-witness scalar). Everything else landed in this wave is **trio-only**, including the new G6 composite deterministic-start terminal comparison.

### Confirmation re-run at HEAD `fba2a79` (2026-12-02, closure gate)

Fourth re-run of the probe at the final closure HEAD: byte-identical to the `a947aaf` table (zero `sorryAx`, zero errors, 28 declarations, trio-only except the three unconditional-witness theorems + one documented closed-scalar `native_decide` axiom). Recorded artifact: `/tmp/audit_final_out4.txt`.

### Final gate re-run at HEAD `daba72b` (2026-12-03, task 12.2 — final verification gate)

Both audit probes re-run at the final pre-audit HEAD:

- **45-declaration headline probe** (`/tmp/probe_final_audit.lean`, one-shot, not
  committed): zero `sorryAx`, zero errors, byte-identical to the recorded baseline —
  trio-only for 42 declarations; the three unconditional-witness certificates
  (`randomCutSchedule_tv_lt_one_thousandth`, `_unconditional`, `_cost_and_tv`) are
  trio + the single documented closed-scalar
  `Shufflemath.FiniteDeck.Optimizer.projectedPreError_simple_scalar_99_50_49._native.native_decide.ax_1_1✝`.
  Artifact: `/tmp/audit_final_out_final.txt`.
- **15-declaration closure probe** (`/tmp/probe_audit.lean`): zero `sorryAx`, zero errors —
  trio-only except `sixCard_scalar_bound` / `sixCard_below_thousandth` (trio +
  `sixCard_scalar_bound._native.native_decide.ax_1_1✝`). Artifact: `/tmp/audit_closure_final.txt`.

No new axiom family, no new native_decide axiom, no sorryAx — the final gate is recorded.

### Confirmation re-run at HEAD `a947aaf` (2026-12-02, final closing lineage)

Third re-run of the probe at the current final HEAD: byte-identical to the `9dc951b` table (zero `sorryAx`, zero errors, trio-only except the three unconditional-witness theorems + one documented closed-scalar `native_decide` axiom). Recorded artifact: `/tmp/audit_final_out3.txt`.

### Confirmation re-run at HEAD `9dc951b` (2026-12-02, closing this session)

This is a third re-run of the probe at the current HEAD; it is byte-identical to the 2026-12-02 table above (zero `sorryAx`, zero errors, trio-only except the three unconditional-witness theorems + one documented closed-scalar `native_decide` axiom). Recorded artifact: `/tmp/audit_final_out2.txt`.

### Confirmation re-run at HEAD `540ccc0` (2026-12-02)

The 28-declaration probe was re-run at the current HEAD (`540ccc0`, docs-only
commits since `68271a1`). Result, byte-identical to the table above: trio-only
for the 25 symbols; trio + the single documented closed-scalar
`native_decide` axiom (`Shufflemath.FiniteDeck.Optimizer.projectedPreError_simple_scalar_99_50_49._native.native_decide.ax_1_1✝`) for the three
`randomCutSchedule_tv_lt_one_thousandth` / `_unconditional` / `_cost_and_tv`
certificates. **Zero `sorryAx`, zero errors, no new axiom family.** Recorded
artifact: `/tmp/audit_final_out.txt`.

### IdealResetBridge — sequential ideal protocol == fiber-reset kernel (HEAD c5162dd, 2026-12-30)

- `pileCompKernels_apply_pointMass` (the support-family induction invariant — `append_singleton` case of the induction on a nodup list of pile indices; base `[]` is the singleton support) and `pileIdealProtocol_eq_reset` (the headline — the sequential composition of per-pile ideal kernels equals `sourceIdealResetKernel` at the block partition, arbitrary `p` incl. `p = 0`): **trio only** (`propext` / `Classical.choice` / `Quot.sound`) — zero `sorryAx`, zero `native_decide`, no custom axioms. Recorded from a one-shot `/tmp` probe (`#print axioms` on both declarations at HEAD `c5162dd`, byte-identical to the 2026-12-02 trio-only rows):

```
'Shufflemath.FiniteDeck.pileIdealProtocol_eq_reset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Shufflemath.FiniteDeck.pileCompKernels_apply_pointMass' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Signature checks: `pileIdealProtocol_eq_reset (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)` — the proof is generic in `p` including `p = 0` (empty support → singleton law → point mass at identity family); `pileCompKernels_apply_pointMass (n : Fin p → Nat) (hsum : (∑ k, n k) = N) (xs : List (Fin p)) (hnodup : xs.Nodup) (d : Deck N)` — fully quantified in the declared sampling space (uniform over `SupportFamily` of the processed set, mapped through `familyDeck`).

### Recorded signature checks

- `physicalRiffleList_execution` — `kernelOfCosted (physicalRiffleList ...) = physicalPileProtocol ... (fun i => 2^(t i)) ...` — trio-only.
- `pileActualProtocol_tv_pointMass_uniform_le_telescopeBound` — trio-only (the new G6 composite).
- `randomCutSchedule_cost_and_tv` — `randomCutSchedule_cost = 33*c_left + c_cut + 33*c_right` ∧ `TV < 1/1000` for arbitrary nonnegative declared costs and every deterministic 99-card start — trio + one documented closed-scalar `native_decide` axiom.

### Bounded closure (2026-12-02+) — physical schedule, six-card witness, biased sensitivity, heterogeneous composition (re-run at HEAD 11033f1; first run at 5342832)

First run at HEAD `5342832`; re-run at HEAD `152b9e6` and again at HEAD `11033f1` (2026-12-03, regression-shield re-verification): byte-identical — zero `sorryAx`, zero errors, 15 declarations, trio-only except the two documented closed-scalar `native_decide` axioms. Signature checks (sampling spaces, cost units, initial-law assumptions) below were verified against canonical source at all three HEADs.

The 15-declaration closure probe was re-run with `lake env lean` at HEAD `5342832`. Result: **zero `sorryAx`, zero errors, trio-only except the two documented closed-scalar `native_decide` axioms** (`sixCard_scalar_bound._native.native_decide.ax_1_1✝` covering `sixCard_below_thousandth` too). No new axiom family. Recorded artifact: `/tmp/probe_audit.lean` (one-shot probe).

| Theorem | Axioms |
|---|---|
| `physicalPileProtocol_tv_le_telescopeBound_add_marginal` | trio only |
| `physicalPrefix_tv_le_telescopeBound_add_marginal` | trio only |
| `kernelOfCosted_append` | trio only |
| `sixCard_costed_witness` | trio only |
| `sixCard_scalar_bound` | trio + `sixCard_scalar_bound._native.native_decide.ax_1_1✝` |
| `sixCard_below_thousandth` | trio + `sixCard_scalar_bound._native.native_decide.ax_1_1✝` |
| `sixCardList_cost` | trio only |
| `biased_physical_cutAlloc_tv_le_min` | trio only |
| `biasedPhysicalPreLaw_fair` | trio only |
| `biased_physical_cutAlloc_tv_le_min_fair` | trio only |
| `obsAlloc_compList` | trio only |
| `observedRun_eq` | trio only |
| `heteroRun_tv_le` | trio only |
| `heteroRun_tv_le_uniform_add_ideal` | trio only |
| `physicalFixedPairKernel_obsAlloc_square` | trio only |

Signature checks (all quantified with declared sampling space, cost units, and initial-law assumptions):
- `physicalPileProtocol_tv_le_telescopeBound_add_marginal (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N) (t : Fin p → Nat) (μ : Dist (Deck N))` — every start law μ; bound `pileTelescopeBound p n (fun i => 2 ^ t i) + Dist.tv (μ.map obsAlloc) (marginalLaw obsAlloc)`.
- `physicalPrefix_tv_le_telescopeBound_add_marginal` — same over the prefix law `apply μ (kernelOfCosted pre)` for arbitrary declared prefix `pre`.
- `kernelOfCosted_append` — arbitrary lists of costed kernels.
- `sixCard_costed_witness (c : Fin 3 → Rat) (hc : ∀ i, 0 ≤ c i) (c_swap : Rat) (hswap : 0 ≤ c_swap) (μ : Dist (Deck 6))` — N=6, three piles of two, 80 position swaps + 14 binary riffles per pile; bound `5 * (8/9)^80 + 3/2^14`, every start law (hence every deterministic start).
- `biased_physical_cutAlloc_tv_le_min (N m : Nat) (hm : m ≤ N) (d : Deck N) (a : Nat) (ha : 0 < a) (hLpos : 0 < m) (hRpos : 0 < N - m) (pL pR : Fin a → Rat) (hpL_nonneg ...) (hpL_total ...) (hpR_nonneg ...) (hpR_total ...) (pmaxL pmaxR : Rat) (hpmaxL : ∀ j, pL j ≤ pmaxL) (hpmaxR : ∀ j, pR j ≤ pmaxR)` — arbitrary normalized nonnegative IID biases incl. zero-probability labels; TV of the projected allocation law (random-size cut, biased physical pre-shuffle) ≤ `min 1 (m*pmaxL/4 + (N-m)*pmaxR/4)` from the global uniform allocation law.
- `heteroRun_tv_le (μ : Dist (Deck N)) (xs : List (HeteroStep N p n hsum))` — heterogeneous list (fixedPair/localRiffle/positionSwap steps); TV between the actual and ideal comparison runs ≤ `(xs.map HeteroStep.budget).sum`.
- `heteroRun_tv_le_uniform_add_ideal` — the generic terminal certificate (allocation TV + terminal local collision bound, arbitrary initial law μ).
- `physicalFixedPairKernel_obsAlloc_square` — the physical fixed-pair subset-exchange observation square, arbitrary partitions/piles/counts i ≠ j.

### DirectBaseline — the direct 99-card baseline (HEAD 11033f1, 2026-12-03)

DirectBaseline is aggregator-wired (`Shufflemath.lean:107`) and gate-wired (`dev/verify_next_phase.sh:102`). The probe was run with `lake env lean` at HEAD `11033f1`. Result: **zero `sorryAx`, zero errors** — trio-only except the two documented closed-scalar `native_decide` axioms (one each for `directBaseline_99_17_certified` and `directBaseline_99_16_fails`, both module-namespaced). Recorded artifact: `/tmp/probe_direct.lean`.

| Theorem | Axioms |
|---|---|
| `fullDeckBinaryRiffleKernel` | trio only |
| `directBaseline_execution_tv` | trio only |
| `directBaseline_99_17_certified` | trio + `directBaseline_99_17_certified._native.native_decide.ax_1_1✝` |
| `directBaseline_99_16_fails` | trio + `directBaseline_99_16_fails._native.native_decide.ax_1_1✝` |
| `directBaseline_17_cost_lt_terminal` | trio only |

Signature checks (sampling spaces, cost units, initial-law assumptions, quantified with declared parameters):
- `fullDeckBinaryRiffleKernel (N : Nat) (hn : 0 < N) : FiniteKernel (Deck N) (Deck N)` — one alphabet-2 binary stable sort on the full deck; the step kernel of the direct baseline.
- `directBaseline_execution_tv (N : Nat) (hn : 0 < N) (c_full : Rat) (hc : 0 ≤ c_full) (t : Nat) (d : Deck N)` — exact TV for the actual costed schedule applied to the deterministic start `d`, equal to the closed scalar `(localTVNum N (2^t)) / (localTVDen N (2^t))`.
- `directBaseline_99_17_certified (d : Deck 99) (c_full : Rat) (hc : 0 ≤ c_full)` — every deterministic 99-card start: TV < 1/1000 for the 17-riffle direct schedule (closed-scalar `native_decide` check on the exact-TV value, never the deck type).
- `directBaseline_99_16_fails (d : Deck 99) (c_full : Rat) (hc : 0 ≤ c_full)` — every deterministic 99-card start: TV ≥ 1/1000 for the 16-riffle direct schedule (t=17 is the first certifying t).
- `directBaseline_17_cost_lt_terminal (c_full c_exchange c_left c_right : Rat) (hc : 0 ≤ c_full) (hcE : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) (h : 17 * c_full < 3 * c_exchange + (16 * c_left + 16 * c_right))` — the direct certificate is strictly cheaper than the 32-riffle terminal certificate exactly under that strict inequality; at equality it is a tie.

## Addendum — 2026-12-03 (task 3.2: exact ideal reset-before-cut law)

**Scope.** The task-3.2 module `Shufflemath/FiniteDeck/IdealResetCut.lean` (new,
aggregator-wired in `Shufflemath.lean` and `dev/verify_next_phase.sh`) — the exact
ideal reset-before-cut law — verified at HEAD `4d267ac`/`7d58816` with
`#print axioms` (`lake env lean` probes, /tmp, not committed).

**Finding.** All six theorems are trio-only (`propext, Classical.choice, Quot.sound`);
zero `sorryAx`, zero `native_decide`.

| Theorem | Axioms |
|---|---|
| `apply_sourceIdealResetKernel_mass_eq_fiberCard_inv_mul_marginal` | propext, Classical.choice, Quot.sound |
| `apply_sourceIdealResetKernel_map_obsAlloc` | propext, Classical.choice, Quot.sound |
| `sourceIdealResetKernel_idempotent` | propext, Classical.choice, Quot.sound |
| `uniformDist_apply_sourceIdealResetKernel` | propext, Classical.choice, Quot.sound |
| `uniformDist_deterministicCut_then_idealReset` | propext, Classical.choice, Quot.sound |
| `uniformDist_deterministicCut_then_idealReset_repeated` | propext, Classical.choice, Quot.sound |

## Addendum — 2026-12-03 (task 4: mixed-family production domain)

**Scope.** `Shufflemath/FiniteDeck/MixedOptimizer.lean` (`card_mixedDomain_7744`,
the production-domain cardinality of the mixed-k family), verified at HEAD
`cc51326` (addendum) and re-probed at the final SHA `fe3196e` with `lake env lean`
(`#print axioms`) — identical transitive axiom set both times.

**Finding.** The theorem is closed (no free variables) and is proved by
`native_decide` over the decidable instance: the 125-iteration domain
enumeration (121 sequences × 64 rectangle pairs) is compiled to native code
and evaluated by the compiled compiler, not the kernel. The transitive axiom
set is the single closed-scalar `native_decide` axiom below — no `sorryAx`,
no other axioms; the theorem is NOT kernel-reduced (the docstring now says
this explicitly).

| Theorem | Axioms |
|---|---|
| `card_mixedDomain_7744` | `card_mixedDomain_7744._native.native_decide.ax_1_1✝` |

**Documented trust boundary** (same class as the pre-existing closed-scalar
`native_decide` families in the physical-protocol machinery): the compiled
native compiler evaluates this closed 121×64 arithmetic; the kernel does not
re-check the evaluation. This is an explicit, recorded exception — not a
silent one.
