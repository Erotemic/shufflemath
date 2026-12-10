# Final headline axiom closure — end-of-formalization audit

**Scope.** The explicitly requested end-of-formalization transitive axiom
review (finish guide §5: "Record evidence and axiom closure at the final
candidate revision, not an old manifest"; `AGENTS.md` audit protocol: compare
named theorem dependencies against the previously reviewed baseline, report
**differences only**, keep raw `#print axioms` output captured rather than
flooding stdout). Baseline:
`docs/planning/reviews/2026-11-29-headline-certificates-axiom-audit.md`
(recorded at HEAD `b055556` / addendum `c2e33ed`).

**Method.** One-shot `lake env lean` probe over `import Shufflemath` with
`#print axioms` on 68 named headline declarations (44 baseline + 24 new
headline layer), run at the final candidate revision
`05d525807271d8f2111e8b3d279c0166f3be0431` (2026-12-10). The probe lives in
`/tmp` and is not committed; the full declaration list is reproduced in §4 so
the audit is reproducible. Raw elaborator output was captured to a log file
during the run (not pasted here); the recorded axiom sets below are exact
transitive sets as reported by the elaborator, compressed to family notation
exactly as the 2026-11-29 baseline did.

## 1. Finding (summary)

- **No `sorryAx`. No custom/derived axioms. No new axiom family** beyond the
  documented closed-scalar `native_decide` uses.
- **All 44 baseline declarations reproduce their recorded axiom sets exactly**
  (differences from the baseline: none). Trio-only where the baseline recorded
  trio-only; the documented `native_decide` families (Commander physical
  lineage ×6, `terminal_16_16_anyDeck`, `localTV50_le_15_fails` ×16,
  `localTV49_le_15_fails` ×16, `exactCertifiedBudget_16_16_lt`, the two toy
  scalars) where the baseline recorded them.
- The 24 new headline declarations are **trio-only** or trio + a documented
  closed-scalar `native_decide` (§2).
- The compiled typed consumer (`dev/final_typed_consumer.lean`, commit
  `05d5258`) audits its own 18 theorems at the same revision: all trio-only
  except `weighted_selection` = trio +
  `mixedProduction_accept_three_exchanges._native.native_decide.ax_1_1✝`,
  **identical to the production theorem's own closure** — no new admission
  (guide §5 "No new admissions" holds).

## 2. Differences from the 2026-11-29 baseline (the only deltas)

Baseline declarations: **zero deltas** — every recorded set reproduces exactly.
The deltas are the new headline-layer rows themselves:

| Declaration | Axioms | Note |
|---|---|---|
| `blRowStochastic`, `blFirstModeFunc`, `blFirstModeFunc_nonzero` | trio | first-mode identity (G4/G9) |
| `commander_exchange25_minimizes_first_mode` | trio + own `native_decide.ax_1_1✝` | **newly recorded exception**: `native_decide` over the closed `Fin 49` comparison `\|factor 25\| ≤ \|factor k\|` (BernoulliLaplace.lean:85-88) — the same closed-scalar pattern (never over `Deck 99`/permutations); pre-existing, first audited here |
| `applyFn_signedMode_eq_blEigenvalue_mul`, `applyFn_iter_signedMode` | trio | higher-mode identification (G9.6.1) |
| `blSpectralRadius_attained`, `blSpectralRadius_eight_pin`, `blSpectralRadius_commander_pin` | trio | confirms the g9 "no `native_decide`, standard axioms only" claim for the radius pins/ladder |
| `blProjectedMode_eigen`, `blProjectedMode_worst_tv_ge`, `blProjectedMode_tv_sq_le`, `bl_tv_mixing` | trio | spectral TV envelope + mixing time |
| `deterministic99MinimalList_spec`, `deterministic99MinimalList_physical_vs_ideal_tv_le` | trio | deterministic-cut layer |
| `deterministic99MinimalList_cost_and_tv` | trio + Commander lineage ×6 | identical set to the L1 certificates — the documented physical-permutation lineage, no additions |
| `fiber_cut_reset` | trio | R1 ideal-list identity |
| `mixedPhysicalList_sound_allStarts` | trio | all-start physical soundness (structural) |
| `gBest_weighted_selected`, `mixedProduction_accept_three_exchanges` | trio + `mixedProduction_accept_three_exchanges._native.native_decide.ax_1_1✝` | the documented mixed-optimizer accept/reject closed-scalar check (MixedOptimizer.lean:609); the operator packs record this exception |
| `witness3b_deck_certificate` | trio | arbitrary-pile positive control |
| `applyFn_lazyMixtureKernel`, `applyFn_signedMode_lazyMixtureKernel`, `abs_lazyMixture_factor_le` | trio | imperfect-mixture layer (R6) |

Documentation note (honesty): `docs/planning/research-questions-g9.md` lists
`commander_exchange25_minimizes_first_mode` among established results; its
"no `native_decide`" claim is scoped to the `blEigenvalue` ladder pins, which
this audit confirms trio-only. The minimization theorem's own closed-scalar
`native_decide` is recorded here as a documented exception.

## 3. Closed-scalar exception inventory (unchanged families)

The only non-trio axioms in the entire audited set belong to these documented
closed-scalar `native_decide` families:

1. Commander physical-permutation lineage (6):
   `commanderExchange25Matrix_rowStochastic`, `commanderStationaryVector_nonneg`,
   `commanderStationaryVector_total`, `commander_tv_after_three_exchange25`,
   `deckForCount_projects_all`, `commander_fiber_counts` (ax_1_3).
2. `terminal_16_16_anyDeck` (E.5 terminal budget scalar).
3. `localTV50_le_15_fails` ×16 and `localTV49_le_15_fails` ×16 (L4
   feasibility bounds).
4. `exactCertifiedBudget_16_16_lt` (L4 optimality scalar).
5. Toy scalars: `toy_twoPilePullLaw_tv_eq_half`, `toy_pullLaw_tv_eq_third`.
6. Mixed optimizer: `mixedProduction_accept_three_exchanges` (accept/reject
   boundary; inherited by `gBest_weighted_selected` and the typed consumer's
   `weighted_selection`).
7. `commander_exchange25_minimizes_first_mode` own scalar (§2).

None is an enumeration of `99!` permutations; all are closed finite checks.

## 4. Reproduction (declaration list)

```
-- Baseline (2026-11-29), all resolved under these qualified names:
Shufflemath.FiniteDeck.RiffleSchedule.{riffleSchedule_22_21_cost_and_certificate,
  riffleSchedule_22_21_direct_apply_tv_lt, riffleSchedule_16_16_cost_and_certificate,
  riffleSchedule_16_16_direct_apply_tv_lt}
Shufflemath.TerminalReset.{terminal_22_21_anyDeck, terminal_anyDeck_of_row_bound,
  terminal_16_16_anyDeck, rowTV_corrected_exactProductTV, rowTV_16_16}
Shufflemath.FiniteDeck.{tv_gsrPermutationLawProduct_eq_scalar,
  productTV_eq_tv_product_pullLaw, postResetWithLaw_tv_eq_preResetDestAllocLaw_tv,
  tv_postResetWithLaw_le_fullPreReset_tv, phaseKernel_tv_eq_projectedError,
  protocol_tv_le_telescopeBound, pullLaw_eq_map_symm_uniform_biasedRankLaw,
  twoPilePullLaw_eq_map_symm_uniform_biasedTwoPileRankLaw,
  toy_twoPilePullLaw_tv_eq_half, toy_pullLaw_tv_eq_third}
Shufflemath.FiniteDeck.Optimizer.{exactCertifiedBudget_feasible_left,
  exactCertifiedBudget_feasible_right, exactCertifiedBudget_feasible_ge_32,
  exactCertifiedBudget_feasible_at_32, exactCertifiedBudget_16_16_lt,
  riffleSchedule_16_16_dominates_22_21, exactCertifiedBudget_ge_marginalTV_left,
  productTV_ge_marginalTV_left, foldBest_spec, exactCertifiedBudget_min_riffle_count,
  boundedFamily_16_16_optimal, bestCandidate_boundedFamily_eq_16_16}
Shufflemath.{biasedLabels_mass, biasedRankLaw_mass, biasedRankLaw_total,
  biasedRankLaw_uniform, biasedTwoPileRankLaw_mass, biasedTwoPileRankLaw_total,
  twoPilePosEquiv, twoPileDeck, biasedTwoPileDeckLaw, biasedTwoPileDeckLaw_mass,
  biasedTwoPileDeckLaw_total, biasedTwoPileKernel,
  biasedTwoPileKernel_projected_bound}
-- New headline layer (24):
Shufflemath.BernoulliLaplaceGeneral.{blRowStochastic, blFirstModeFunc,
  blFirstModeFunc_nonzero}
Shufflemath.BernoulliLaplace.commander_exchange25_minimizes_first_mode
Shufflemath.FiniteDeck.{applyFn_signedMode_eq_blEigenvalue_mul,
  applyFn_iter_signedMode, blSpectralRadius_attained, blSpectralRadius_eight_pin,
  blSpectralRadius_commander_pin, blProjectedMode_eigen,
  blProjectedMode_worst_tv_ge, blProjectedMode_tv_sq_le, bl_tv_mixing,
  deterministic99MinimalList_spec, deterministic99MinimalList_cost_and_tv,
  deterministic99MinimalList_physical_vs_ideal_tv_le, fiber_cut_reset,
  mixedPhysicalList_sound_allStarts, gBest_weighted_selected,
  MixedOptimizer.mixedProduction_accept_three_exchanges,
  witness3b_deck_certificate, applyFn_lazyMixtureKernel,
  applyFn_signedMode_lazyMixtureKernel, abs_lazyMixture_factor_le}
```

## 5. Conclusion

At the final candidate revision the headline certificate layer is **clean of
`sorryAx` and of custom axioms**; every non-trio dependency is a documented
closed-scalar `native_decide` check in the pre-existing families above, and no
baseline declaration changed its axiom set. The genuinely new mathematics
landed since the baseline (spectral radius + pins, TV envelope, deterministic
cut, R1, mixed all-start soundness, six-card witness, imperfect mixture) is
trio-only except for the two inherited documented exceptions
(`deterministic99MinimalList_cost_and_tv` ← Commander lineage;
`gBest_weighted_selected` ← mixed-optimizer scalar).