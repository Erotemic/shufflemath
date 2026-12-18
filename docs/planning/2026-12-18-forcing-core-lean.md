# Forcing core formalized in Lean: support lower bound, forcing inequality, merge monotonicity, confinement-form forcing (2026-12-18)

Lean increment for the planner's forcing-theorem track (next step 1 of
`docs/planning/2026-12-17-joint-resource-bound-probe.md`). New module
`Shufflemath/HumanTimeForcing.lean` (registered in the `Shufflemath.lean`
aggregator), four theorems, all building quiet with
`lake build Shufflemath.HumanTimeForcing`; the aggregator builds and
`./dev/verify_next_phase.sh` passes (exit 0, 453 Python tests OK).

## What is now proved

1. **`tv_ge_one_sub_support_card_div_card` (Lemma A).** For every exact finite
   distribution `μ` on a fintype `alpha`,
   `tv μ uniform ≥ 1 − |supp μ| / card alpha`.
   Proof: the overlap identity `tv = 1 − ∑ₓ min (mass μ x) (1/card)`
   (`tv_eq_one_sub_overlap`), pointwise bounded by the indicator of the support
   times `1/card` (mass vanishes off the support via
   `Finsupp.notMem_support_iff`; minima are at most `1/card`), and the
   indicator sum is `|supp| • (1/card)`. Tight: a point mass attains equality.

2. **`support_card_gt_factorial_pred_of_tv_le` (forcing inequality).** On
   `Equiv.Perm β` with `N = card β ≥ 1`, if `tv μ uniform ≤ eps` and
   `eps < 1 − 1/N`, then `|supp μ| > (N−1)!`.
   Proof: Lemma A plus `Fintype.card_perm` give `|supp|/N! > 1/N`; the
   factorial recursion `N! = N·(N−1)!` (from `Nat.factorial_succ` at `N−1`)
   converts this to `|supp| > (N−1)!`. Equivalently: any law supported on at
   most `(N−1)!` arrangements is at TV at least `1 − 1/N` from uniform.

3. **`factorial_mul_factorial_le_factorial_pred_add` and
   `prod_factorial_le_factorial_pred_of_length_ge_two` (merge monotonicity).**
   For positive part sizes `a`, `b`: `a!·b! ≤ (a+b−1)!` (induction on `b`,
   using `(b+1)! = (b+1)·b!` and `b+1 ≤ a+b`). Hence for any list `n₁..n_k`
   of positive sizes with `k ≥ 2`, `∏ nⱼ! ≤ (total − 1)!` (induction on the
   list length; the merge step `a!·b! ≤ (a+b)!` is
   `Nat.factorial_mul_factorial_dvd_factorial_add`). The extremal proper
   partition is `(N−1, 1)`, with product `(N−1)!`.

4. **`forcing_of_proper_confinement` (forcing theorem, confinement form).**
   If a deck law `μ` on `Equiv.Perm β` has `tv ≤ eps < 1 − 1/N` and its support
   is capped by `∏ⱼ nⱼ!` over a partition `n₁..n_k` of `N` with `k ≥ 2`
   positive parts, then `False`: the cap is at most `(N−1)!` by (3), but the
   forcing inequality (2) requires `|supp| > (N−1)!`.

## Design decision: the confinement cap is an explicit hypothesis

The module takes `hsupp : |supp μ| ≤ ∏ⱼ nⱼ!` as a hypothesis. The
**confinement theorem** — that a schedule's pulled-back active-set hypergraph
yields exactly this cap with `n_j` the component sizes — remains a paper
theorem (proof sketch in the 2026-12-17 note; verified tight on four (N=6)
plans by exact enumeration). Its Lean formalization needs the position-map
machinery (routing as a deterministic position map, blocks, pullback) and is
the next Lean target. The forcing theorem is therefore stated in the form
"no proper factorial-product confinement is compatible with `tv < 1 − 1/N`",
which is exactly the analytic core; plugging in the confinement cap upgrades
it to "feasible ⇒ connected hypergraph".

## Consequences for the certified bounds

None yet — the certified interval is unchanged: **[228, 230496] s proven,
121476 s conjectural** at (N=500, eps=1/1000, reference profile). The candidate
`T ≥ 246 s` (228 riffles + 18 forced cuts) stays a candidate: certifying it
needs the cut-tree lemma `g(m) = ceil(m/cap) − 1` in Lean (the
stack-monotonicity step is the flagged target) and, for the connectivity
upgrade, the confinement theorem. This module discharges the analytic core
both would sit on.

## API notes recorded for future modules

- `Fintype (Equiv.Perm β)` does **not** synthesize from `[Fintype β]` alone in
  this toolchain (instance search does not unfold the `Equiv.Perm` abbrev at
  instance transparency); with `[DecidableEq β]` it does — the established
  pattern in `FiniteDeck/ProjectionTVExclusion.lean`
  (`[Fintype α] [DecidableEq α] [Nonempty α]`). `Fintype.card_perm` itself
  needs only `[Fintype α]`.
- `Dist.tv_eq_one_sub_overlap` (TotalVariation.lean), `GSR.mass_uniformDist`
  (`= (card)⁻¹`, definitionally — sometimes already reduced in goals, so a
  `rw [mass_uniformDist]` can find no pattern).
- `Finsupp.notMem_support_iff : a ∉ f.support ↔ f a = 0` (camelCase;
  `apply_eq_zero_of_not_mem_support` does not exist in this Mathlib).
- `Nat.factorial_mul_factorial_dvd_factorial_add` lives in
  `Mathlib/Data/Nat/Choose/Basic.lean`.
- `List.mem_cons_self` has fully implicit arguments
  (`{a} {l}`); pass membership proofs by `by simp` or leave them implicit.
- `if_pos`/`if_neg` are deprecated in favor of `ite_eq_left`/`ite_eq_right`.

## Next steps

1. **Lean:** the confinement theorem (pulled-back active sets → component cap)
   and the cut-tree lemma (with the stack-monotonicity step); together they
   certify the candidate 246 s.
2. **Handling integer program** (merge pricing) at (N=500, p=10, cap 50);
   small-case validation first.
3. **TV-decay rate lower bound** per action — still the open mechanism for the
   conjectural gap.
4. Queued: bivariate power-sum two-card evaluator (K2 at a = 65536), then the
   §D2 pair-survival DP at (n=500, p=10, r=16).