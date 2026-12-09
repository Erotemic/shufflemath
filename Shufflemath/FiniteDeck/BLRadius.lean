module

public import Shufflemath.FiniteDeck.ProjectedModes
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open BernoulliLaplaceGeneral

/-!
# Finite exact spectral radius of the Bernoulli--Laplace exchange (guide §2.3)

The rational Johnson ladder `blEigenvalue N m k j` diagonalises the macro
Bernoulli--Laplace exchange chain on the projected modes
(`blProjectedMode_eigen`): the constant mode `j = 0` has eigenvalue `1`
(`blEigenvalue_zero`), and the `d + 1` projected modes form an eigenbasis
(`blProjectedMode_span_top`, `blFinrank_functions`).  The finite exact
mean-zero spectral radius is therefore the closed rational maximum

```
rho = max_{1 <= j <= d} |lambda_j|        (empty maximum = 0),
d   = blModeDegree = min (min m (N - m)) (min r (N - r)).
```

This module defines `rho`, proves `0 <= rho <= 1` — the per-mode bound
`|lambda_j| <= 1` runs the L2 (Jensen) contraction on the eigenfunction:
row-wise Jensen `(Σ_y P(x,y) f y)^2 <= Σ_y P(x,y) f y^2` (rows summing to
one) gives `<P f, P f>_π <= <f, f>_π`, while bilinearity and the eigen-
equation give `<P f, P f>_π = lambda^2 <f, f>_π`; the stationary-weighted
square norm `⟨f_j, f_j⟩_π` is strictly positive
(`weightedInner_blProjectedMode_self_pos`), so cancelling yields
`lambda^2 <= 1` — and proves that `rho` is attained by some nonconstant
mode whenever `d >= 1`.  The TV contraction and mixing-time bounds built on
`rho` (guide §2.3, next step) use these three facts; the exact values are
pinned below against the independent oracle
`dev/tauceti-integration/check_spectrum.py` (which asserts the Commander
nonconstant maximum `1/98` over the full 49-mode ladder).
-/

/-- The mode degree `d = min (min m (N - m)) (min r (N - r))`: the number of
nonconstant projected modes is `d`, and the Johnson ladder entries
`lambda_j` for `1 <= j <= d` are genuine eigenvalues of the macro exchange
chain (the modes exist exactly on this range). -/
def blModeDegree (p : ExchangeAdmissible) : Nat :=
  min (min p.m (p.N - p.m)) (min p.r (p.N - p.r))

/-- **Finite exact mean-zero spectral radius** (guide §2.3): the maximum of
`|lambda_j|` over the nonconstant modes `j = 1..d`, as an exact `Rat` fold
with empty maximum `0`.  No maximizing index is located symbolically; the
fold is a closed rational computation. -/
def blSpectralRadius (p : ExchangeAdmissible) : Rat :=
  Finset.fold max 0 (fun j => |blEigenvalue p.N p.m p.k j|)
    (Finset.Ico 1 (blModeDegree p + 1))

/-! ### The per-mode bound `|lambda_j| <= 1` -/

/-- **L2 (Jensen) contraction on the eigenfunction** (guide §2.3): every
ladder entry in the mode range has `|lambda_j| <= 1`.  Proof: `f_j` is an
eigenfunction (`blProjectedMode_eigen_apply`) with strictly positive
stationary-weighted square norm (`weightedInner_blProjectedMode_self_pos`).
Row-wise Jensen `(Σ_y P(x,y) f y)^2 <= Σ_y P(x,y) f y^2` (the rows are
probability masses) gives `<P f, P f>_π <= <f, f>_π` — the inner double sum
is swapped with `Finset.sum_comm`, and the `x`-flow at fixed `y` collapses
to `π(y)` by detailed balance (`blDetailedBalance`) plus the row-sum-one
identity.  Bilinearity gives `<λ f, λ f>_π = λ^2 <f, f>_π`; cancelling the
positive norm yields `λ^2 <= 1`, hence `|λ| <= 1`.  (The guide's "L2
Jensen" option — no sup-norm maximum is needed.) -/
theorem blEigenvalue_abs_le_one (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N)
    (hd : j ≤ blModeDegree p) :
    |blEigenvalue p.N p.m p.k j| ≤ 1 := by
  set f := blProjectedMode p j hj hjN
  set lam := blEigenvalue p.N p.m p.k j
  have hpos : 0 < weightedInner (blStationaryDist p) f f :=
    weightedInner_blProjectedMode_self_pos p j hj hjN hd
  -- The eigenfunction equation in sum form.
  have heig : ∀ x, lam * f x
      = ∑ y, Dist.mass (blExchangeKernel p x) y * f y := by
    intro x
    have := blProjectedMode_eigen_apply p j hj hjN x
    simp only [applyFn] at this
    exact this.symm
  -- Row-wise Jensen for a probability-mass row `w`:
  -- `(Σ_y w y * f y)^2 <= Σ_y w y * f y^2`, via the identity
  -- `Σ_y w y (f y - c)^2 = Σ_y w y f y^2 - c^2` with `c = Σ_y w y f y`
  -- and `Σ_y w y = 1`.
  have hjensen : ∀ x, (∑ y, Dist.mass (blExchangeKernel p x) y * f y) ^ 2
      ≤ ∑ y, Dist.mass (blExchangeKernel p x) y * f y ^ 2 := by
    intro x
    set w := Dist.mass (blExchangeKernel p x)
    set c := ∑ y, w y * f y
    have hwnn : ∀ y, 0 ≤ w y :=
      fun y => Dist.mass_nonneg (blExchangeKernel p x) y
    have hexpand : ∑ y, w y * (f y - c) ^ 2
        = ∑ y, w y * f y ^ 2 - c ^ 2 := by
      have h1 : ∑ y, w y * (f y - c) ^ 2
          = ∑ y, (w y * f y ^ 2 - 2 * c * (w y * f y) + c ^ 2 * w y) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
      have h2 : ∑ y, (w y * f y ^ 2 - 2 * c * (w y * f y) + c ^ 2 * w y)
          = (∑ y, w y * f y ^ 2) - 2 * c * (∑ y, w y * f y)
            + c ^ 2 * ∑ y, w y := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      rw [h1, h2]
      have hwc : ∑ y, w y * f y = c := rfl
      have hww : ∑ y, w y = 1 := Dist.sum_mass (blExchangeKernel p x)
      rw [hwc, hww]
      ring
    have hnonneg : 0 ≤ ∑ y, w y * (f y - c) ^ 2 :=
      Finset.sum_nonneg (fun y _ => mul_nonneg (hwnn y) (sq_nonneg _))
    linarith
  -- `<P f, P f>_π <= <f, f>_π`: row-wise Jensen, the double-sum swap, and
  -- detailed balance (the `x`-flow at fixed `y` sums to `π(y)`).
  have hstep1 : weightedInner (blStationaryDist p) (fun x => lam * f x)
      (fun x => lam * f x) ≤ weightedInner (blStationaryDist p) f f := by
    -- Step 1: rewrite the eigenfunction equation into the weighted square.
    have e1 : weightedInner (blStationaryDist p) (fun x => lam * f x)
        (fun x => lam * f x)
        = ∑ x, Dist.mass (blStationaryDist p) x
          * (∑ y, Dist.mass (blExchangeKernel p x) y * f y) ^ 2 := by
      simp only [weightedInner]
      apply Finset.sum_congr rfl
      intro x _
      rw [heig x]
      ring
    -- Step 2: row-wise Jensen under the stationary weights.
    have e2 : ∑ x, Dist.mass (blStationaryDist p) x
        * (∑ y, Dist.mass (blExchangeKernel p x) y * f y) ^ 2
        ≤ ∑ x, Dist.mass (blStationaryDist p) x
          * ∑ y, Dist.mass (blExchangeKernel p x) y * f y ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hjensen x)
        (Dist.mass_nonneg (blStationaryDist p) x)
    -- Step 3: swap the double sum and pull `f y ^ 2` out of the inner sum.
    have e3 : ∑ x, Dist.mass (blStationaryDist p) x
        * ∑ y, Dist.mass (blExchangeKernel p x) y * f y ^ 2
        = ∑ y, f y ^ 2
          * ∑ x, Dist.mass (blStationaryDist p) x
            * Dist.mass (blExchangeKernel p x) y := by
      have h1 : ∑ x, Dist.mass (blStationaryDist p) x
          * ∑ y, Dist.mass (blExchangeKernel p x) y * f y ^ 2
          = ∑ x, ∑ y, Dist.mass (blStationaryDist p) x
            * (Dist.mass (blExchangeKernel p x) y * f y ^ 2) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
      have h2 : ∑ x, ∑ y, Dist.mass (blStationaryDist p) x
          * (Dist.mass (blExchangeKernel p x) y * f y ^ 2)
          = ∑ y, ∑ x, Dist.mass (blStationaryDist p) x
            * (Dist.mass (blExchangeKernel p x) y * f y ^ 2) :=
        Finset.sum_comm
      have h3 : ∑ y, ∑ x, Dist.mass (blStationaryDist p) x
          * (Dist.mass (blExchangeKernel p x) y * f y ^ 2)
          = ∑ y, f y ^ 2
            * ∑ x, Dist.mass (blStationaryDist p) x
              * Dist.mass (blExchangeKernel p x) y := by
        apply Finset.sum_congr rfl
        intro y _
        have hre : ∑ x, Dist.mass (blStationaryDist p) x
            * (Dist.mass (blExchangeKernel p x) y * f y ^ 2)
            = ∑ x, f y ^ 2
              * (Dist.mass (blStationaryDist p) x
                * Dist.mass (blExchangeKernel p x) y) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
        rw [hre, ← Finset.mul_sum]
      rw [h1, h2, h3]
    -- Step 4: detailed balance collapses the `x`-flow at fixed `y` to `π(y)`.
    have e4 : ∑ y, f y ^ 2
        * ∑ x, Dist.mass (blStationaryDist p) x
          * Dist.mass (blExchangeKernel p x) y
        = ∑ y, f y ^ 2 * Dist.mass (blStationaryDist p) y := by
      apply Finset.sum_congr rfl
      intro y _
      congr 1
      have h1 : ∑ x, Dist.mass (blStationaryDist p) x
          * Dist.mass (blExchangeKernel p x) y
          = ∑ x, Dist.mass (blStationaryDist p) y
            * Dist.mass (blExchangeKernel p y) x := by
        apply Finset.sum_congr rfl
        intro x _
        exact blDetailedBalance p x y
      have h2 : ∑ x, Dist.mass (blStationaryDist p) y
          * Dist.mass (blExchangeKernel p y) x
          = Dist.mass (blStationaryDist p) y
            * ∑ x, Dist.mass (blExchangeKernel p y) x := by
        rw [← Finset.mul_sum]
      have h3 : Dist.mass (blStationaryDist p) y
          * ∑ x, Dist.mass (blExchangeKernel p y) x
          = Dist.mass (blStationaryDist p) y * 1 := by
        rw [Dist.sum_mass]
      have h4 : Dist.mass (blStationaryDist p) y * 1
          = Dist.mass (blStationaryDist p) y := mul_one _
      rw [h1, h2, h3, h4]
    -- Step 5: recognize the stationary-weighted square norm.
    have e5 : ∑ y, f y ^ 2 * Dist.mass (blStationaryDist p) y
        = weightedInner (blStationaryDist p) f f := by
      simp only [weightedInner]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [e1, ← e5, ← e4, ← e3]
    exact e2
  -- `<λ f, λ f>_π = λ^2 <f, f>_π` by bilinearity.
  have hstep2 : weightedInner (blStationaryDist p) (fun x => lam * f x)
      (fun x => lam * f x)
      = lam ^ 2 * weightedInner (blStationaryDist p) f f := by
    simp only [weightedInner]
    have hre : ∑ x, Dist.mass (blStationaryDist p) x
        * (lam * f x) * (lam * f x)
        = ∑ x, lam ^ 2
          * (Dist.mass (blStationaryDist p) x * f x * f x) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hre, ← Finset.mul_sum]
  -- Cancellation: `λ^2 <f,f> <= <f,f>` with `<f,f> > 0` gives `λ^2 <= 1`.
  have hlam2 : lam ^ 2 ≤ 1 := by
    have hle : lam ^ 2 * weightedInner (blStationaryDist p) f f
        ≤ weightedInner (blStationaryDist p) f f := by
      rw [← hstep2]
      exact hstep1
    by_contra h
    push Not at h
    have : weightedInner (blStationaryDist p) f f
        < lam ^ 2 * weightedInner (blStationaryDist p) f f := by
      have := mul_lt_mul_of_pos_right h hpos
      rwa [one_mul] at this
    exact lt_irrefl _ (lt_of_lt_of_le this hle)
  -- `λ^2 <= 1` gives `|λ| <= 1`.
  have h1 : lam ≤ 1 := le_of_sq_le_sq (by simpa using hlam2) zero_le_one
  have h2 : -1 ≤ lam := by
    have hsq : (-lam) ^ 2 ≤ (1 : Rat) ^ 2 := by
      rw [neg_sq]
      simpa using hlam2
    have := le_of_sq_le_sq hsq zero_le_one
    linarith
  exact abs_le.mpr ⟨h2, h1⟩

/-- The mode range `1..d` sits inside the mode-existence range of the
projected modes. -/
theorem blEigenvalue_abs_le_one_of_mem (p : ExchangeAdmissible) (j : Nat)
    (hj : j ∈ Finset.Ico 1 (blModeDegree p + 1)) :
    |blEigenvalue p.N p.m p.k j| ≤ 1 := by
  have hjd : j ≤ blModeDegree p := by
    have := Finset.mem_Ico.mp hj
    omega
  have hjr : j ≤ p.r := by
    have h1 : blModeDegree p ≤ min p.r (p.N - p.r) := Nat.min_le_right _ _
    have h2 : min p.r (p.N - p.r) ≤ p.r := Nat.min_le_left _ _
    omega
  have hjN : p.r + j ≤ p.N := by
    have h1 : blModeDegree p ≤ min p.r (p.N - p.r) := Nat.min_le_right _ _
    have h2 : min p.r (p.N - p.r) ≤ p.N - p.r := Nat.min_le_right _ _
    have hrN : p.r ≤ p.N := p.hrN
    omega
  exact blEigenvalue_abs_le_one p j hjr hjN hjd

/-! ### Bounds and attainment of `rho` -/

/-- `0 <= rho`: the fold starts at `0` and `max` only grows. -/
theorem blSpectralRadius_nonneg (p : ExchangeAdmissible) :
    0 ≤ blSpectralRadius p := by
  rw [blSpectralRadius, Finset.le_fold_max]
  exact Or.inl (le_refl 0)

/-- `rho <= 1`: every nonconstant-mode absolute eigenvalue is at most `1`
(L2 Jensen contraction), and the fold maximum inherits the bound. -/
theorem blSpectralRadius_le_one (p : ExchangeAdmissible) :
    blSpectralRadius p ≤ 1 := by
  rw [blSpectralRadius, Finset.fold_max_le]
  constructor
  · exact zero_le_one
  · intro j hj
    exact blEigenvalue_abs_le_one_of_mem p j hj

/-- **Attainment** (guide §2.3): when `d >= 1`, some nonconstant mode
achieves `rho`.  Every fold term is `<= rho` (`le_fold_max`), and either
`rho <= 0` — forcing `rho = 0` and every term to vanish — or some term is
`>= rho`, giving equality. -/
theorem blSpectralRadius_attained (p : ExchangeAdmissible)
    (hd : 1 ≤ blModeDegree p) :
    ∃ j ∈ Finset.Ico 1 (blModeDegree p + 1),
      |blEigenvalue p.N p.m p.k j| = blSpectralRadius p := by
  rw [blSpectralRadius]
  set s := Finset.Ico 1 (blModeDegree p + 1)
  set F := Finset.fold max 0 (fun j => |blEigenvalue p.N p.m p.k j|) s
    with hFdef
  have hne : s.Nonempty :=
    ⟨1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  -- Every fold term is at most the fold itself.
  have hle : ∀ x ∈ s, |blEigenvalue p.N p.m p.k x| ≤ F := by
    intro x hx
    rw [hFdef, Finset.le_fold_max]
    exact Or.inr ⟨x, hx, le_refl _⟩
  -- Either the fold is at most `0`, or some term is at least the fold.
  have hchoice : F ≤ 0 ∨ ∃ x ∈ s, F ≤ |blEigenvalue p.N p.m p.k x| :=
    (Finset.le_fold_max F).mp (le_refl F)
  rcases hchoice with hle0 | ⟨x, hx, hgx⟩
  · -- The fold is nonnegative, so `F = 0` and every term vanishes.
    obtain ⟨y, hy⟩ := hne
    have hge : 0 ≤ F := by
      rw [hFdef, Finset.le_fold_max]
      exact Or.inl (le_refl 0)
    refine ⟨y, hy, le_antisymm (hle y hy) ?_⟩
    rw [le_antisymm hle0 hge]
    exact abs_nonneg _
  · exact ⟨x, hx, le_antisymm (hle x hx) hgx⟩

/-- **Per-mode fold bound** (guide §2.3): every nonconstant ladder entry is at
most the spectral radius — the single-term form of `Finset.le_fold_max` on
the defining fold, exported for reuse in the TV bounds. -/
theorem blEigenvalue_abs_le_spectralRadius (p : ExchangeAdmissible) (j : Nat)
    (hj : 1 ≤ j) (hjd : j ≤ blModeDegree p) :
    |blEigenvalue p.N p.m p.k j| ≤ blSpectralRadius p := by
  rw [blSpectralRadius, Finset.le_fold_max]
  exact Or.inr ⟨j, Finset.mem_Ico.mpr ⟨hj, by omega⟩, le_rfl⟩

/-! ### Exact pins against the independent oracle -/

section Pins

/-- The `N = 8, m = r = 4, k = 2` spectral radius (guide §2.3): the ladder is
`1, 0, -1/6, 0, 1/6`, so `rho = 1/6` — attained at `j = 4` despite
`lambda_1 = 0` (the guide's degenerate-ladder example).  Cross-checked
against `dev/tauceti-integration/check_spectrum.py`. -/
theorem blSpectralRadius_eight_pin : blSpectralRadius
    (ExchangeAdmissible.mk 8 4 4 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) = 1 / 6 := by
  have hd : blModeDegree (ExchangeAdmissible.mk 8 4 4 2 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) = 4 := by
    decide
  rw [blSpectralRadius, hd]
  apply le_antisymm
  · rw [Finset.fold_max_le]
    constructor
    · norm_num
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      interval_cases j
      all_goals
        simp only [blEigenvalue, blEigenvalueSummand, Finset.sum_range_succ,
          Finset.sum_range_zero, Nat.zero_add, Nat.choose]; norm_num
  · rw [Finset.le_fold_max]
    right
    exact ⟨4, by decide, by
      simp only [blEigenvalue, blEigenvalueSummand, Finset.sum_range_succ,
        Finset.sum_range_zero, Nat.zero_add, Nat.choose]; norm_num⟩

/- The Commander specialization `N = 99, m = r = 50, k = 25` spectral radius
(guide §2.3): the finite exact 49-mode maximum is `rho = 1/98`, attained at
`j = 1` (and `j = 2`).  Verified through the closed rational Johnson
eigenvalue computation only — no permutation-space evaluation and no
`native_decide`: every mode `j = 1..49` is evaluated by
`Nat.choose_eq_factorial_div_factorial` plus `Nat.choose_eq_zero_of_lt` for
the vanishing binomial factors, discharged by the `norm_num` factorial
plugin.  Cross-checked against the independent oracle
`dev/tauceti-integration/check_spectrum.py`. -/
set_option maxHeartbeats 8000000 in
theorem blSpectralRadius_commander_pin : blSpectralRadius
    (ExchangeAdmissible.mk 99 50 50 25 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) = 1 / 98 := by
  have hd : blModeDegree (ExchangeAdmissible.mk 99 50 50 25 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) = 49 := by
    decide
  rw [blSpectralRadius, hd]
  apply le_antisymm
  · rw [Finset.fold_max_le]
    constructor
    · norm_num
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      interval_cases j
      all_goals
        norm_num [blEigenvalue, blEigenvalueSummand, Finset.sum_range_succ,
          Finset.sum_range_zero, Nat.zero_add, Nat.choose_eq_factorial_div_factorial,
          Nat.choose_eq_zero_of_lt]
  · rw [Finset.le_fold_max]
    right
    exact ⟨1, by decide, by
      norm_num [blEigenvalue, blEigenvalueSummand, Finset.sum_range_succ,
        Finset.sum_range_zero, Nat.zero_add, Nat.choose_eq_factorial_div_factorial,
        Nat.choose_eq_zero_of_lt]⟩

end Pins

end FiniteDeck
end Shufflemath