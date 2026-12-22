module
public import Shufflemath.TotalVariation

/-!
# Plancherel Trace Certificate

Formal foundation for the Plancherel routing certificate's χ² component.
This module defines chi-square divergence and proves the Cauchy–Schwarz bound
that converts χ² bounds into total variation bounds.

The bound `2·TV ≤ sqrt(χ²)` is the final step in the certificate:
  1. Bound `χ²(δ_xP^R, U) ≤ Σ_{k≤K} C(N,k)h_k^R + tail` (future work)
  2. Convert to TV: `TV ≤ sqrt(χ²)/2 ≤ sqrt(bound)/2`

The Cauchy–Schwarz argument:
- Write `2·TV = Σ_x |p_x − u_x| = Σ_x (|p_x − u_x|/√u_x) · √u_x`
- Apply C-S: `(Σ a_x b_x)² ≤ (Σ a_x²)(Σ b_x²)` with `a_x = |p_x − u_x|/√u_x`, `b_x = √u_x`
- Get `(2·TV)² ≤ (Σ (p_x−u_x)²/u_x) · (Σ u_x) = χ² · 1` since U sums to 1

## Status

This module provides the χ² definition and the TV-from-χ² bound. The
operator-norm bounds `χ²(δ_xP^R, U) ≤ Σ C(N,k)h_k^R + tail` that make this
useful require representation theory and are future work.

**Goal status:** NOT COMPLETE. This is infrastructure for the Lean formalization
of the trace certificate (review step 5). The full certificate needs:
- The operator-norm bound (requires W_k decomposition, hook-length estimates)
- The two-pile theorem (A4 riffle-convention bridge)
- Integration with PileTelescope's flat residual bound
-/

@[expose] public section

namespace Shufflemath

/-- Chi-square divergence of distribution μ from distribution ν on a finite type.
    `chi2(μ, ν) = Σ_x (μ(x) − ν(x))² / ν(x)`.
    Requires ν to have full support for the division to be well-defined. -/
noncomputable def chi2 {α : Type*} [Fintype α] [DecidableEq α]
    (μ ν : Dist α) : Rat :=
  ∑ x : α, (Dist.mass μ x - Dist.mass ν x) ^ 2 / Dist.mass ν x

/-- Chi-square divergence is nonnegative. -/
theorem chi2_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (μ ν : Dist α) (hpos : ∀ x, 0 < Dist.mass ν x) :
    0 ≤ chi2 μ ν := by
  unfold chi2
  apply Finset.sum_nonneg
  intro x _
  exact div_nonneg (sq_nonneg _) (hpos x).le

/-- Chi-square divergence is zero iff the distributions are equal. -/
theorem chi2_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α]
    (μ ν : Dist α) (hpos : ∀ x, 0 < Dist.mass ν x) :
    chi2 μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    -- If χ² = 0, all summands are zero, so μ(x) = ν(x) for all x
    have hsum : ∀ x : α, (Dist.mass μ x - Dist.mass ν x) ^ 2 / Dist.mass ν x = 0 := by
      intro x
      have hx : (Dist.mass μ x - Dist.mass ν x) ^ 2 / Dist.mass ν x ≤ chi2 μ ν :=
        Finset.single_le_sum (fun i _ => div_nonneg (sq_nonneg _) (hpos i).le) (Finset.mem_univ x)
      rw [h] at hx
      exact le_antisymm hx (div_nonneg (sq_nonneg _) (hpos x).le)
    -- Each squared difference is zero, so μ(x) = ν(x)
    have hdiff : ∀ x, Dist.mass μ x = Dist.mass ν x := by
      intro x
      have hx := hsum x
      have hnum : (Dist.mass μ x - Dist.mass ν x) ^ 2 = 0 := by
        rw [div_eq_zero_iff] at hx
        cases hx with
        | inl h => exact h
        | inr h => exact absurd h (hpos x).ne'
      have : Dist.mass μ x - Dist.mass ν x = 0 := sq_eq_zero_iff.mp hnum
      linarith
    -- Distributions are equal if their masses agree everywhere
    ext x
    exact hdiff x
  · intro h
    -- If μ = ν, then χ² = 0 trivially
    rw [h]
    unfold chi2
    simp

/-- Cauchy–Schwarz bound: total variation is bounded by sqrt(χ²)/2.
    More precisely: `(2·TV)² ≤ χ²`, equivalently `TV ≤ sqrt(χ²)/2`.

    This is the final conversion step in the Plancherel certificate: once we
    bound χ² of the R-step distribution from uniform, we get a TV bound. -/
theorem two_tv_sq_le_chi2 {α : Type*} [Fintype α] [DecidableEq α]
    (μ ν : Dist α) (hpos : ∀ x, 0 < Dist.mass ν x) :
    (2 * Dist.tv μ ν) ^ 2 ≤ chi2 μ ν := by
  -- Unfold definitions: TV = ½ Σ |μ(x) − ν(x)|, so 2·TV = Σ |μ(x) − ν(x)|
  -- Apply Cauchy–Schwarz in Engel form: (Σ f)² / Σ g ≤ Σ f²/g
  -- with f(x) = |μ(x) − ν(x)| and g(x) = ν(x)
  have h1 : 2 * Dist.tv μ ν = ∑ x : α, |Dist.mass μ x - Dist.mass ν x| := by
    simp only [Dist.tv, vectorTV]
    ring
  rw [h1]
  -- Use Dist.sum_mass: Σ ν(x) = 1, then Engel form of Cauchy–Schwarz
  have hsum : ∑ x : α, Dist.mass ν x = 1 := Dist.sum_mass ν
  have hEngel : (∑ x : α, |Dist.mass μ x - Dist.mass ν x|) ^ 2 /
        ∑ x : α, Dist.mass ν x ≤
      ∑ x : α, (|Dist.mass μ x - Dist.mass ν x|) ^ 2 / Dist.mass ν x :=
    Finset.sq_sum_div_le_sum_sq_div Finset.univ
      (fun x => |Dist.mass μ x - Dist.mass ν x|) (fun x _ => hpos x)
  calc (∑ x : α, |Dist.mass μ x - Dist.mass ν x|) ^ 2
      = (∑ x : α, |Dist.mass μ x - Dist.mass ν x|) ^ 2 /
          ∑ x : α, Dist.mass ν x := by rw [hsum, div_one]
    _ ≤ ∑ x : α, (|Dist.mass μ x - Dist.mass ν x|) ^ 2 / Dist.mass ν x := hEngel
    _ = ∑ x : α, (Dist.mass μ x - Dist.mass ν x) ^ 2 / Dist.mass ν x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [sq_abs]
    _ = chi2 μ ν := by rfl

/-- An alternative form of the C-S bound using sqrt explicitly.
    This is how the certificate will actually be used: bound χ², then
    take sqrt and divide by 2 to get a TV bound. -/
theorem tv_le_sqrt_chi2_div_two {α : Type*} [Fintype α] [DecidableEq α]
    (μ ν : Dist α) (hpos : ∀ x, 0 < Dist.mass ν x) :
    Dist.tv μ ν ≤ Real.sqrt (chi2 μ ν) / 2 := by
  have h := two_tv_sq_le_chi2 μ ν hpos
  -- From (2·TV)² ≤ χ², we get 2·TV ≤ √χ² (since both sides are nonneg)
  have h₁ : 0 ≤ Real.sqrt (chi2 μ ν) := Real.sqrt_nonneg _
  have h₂ : 0 ≤ 2 * Dist.tv μ ν := by
    -- 2 * tv is nonneg since tv is nonneg
    have : 0 ≤ Dist.tv μ ν := Dist.tv_nonneg μ ν
    linarith
  -- Use Real.le_sqrt_of_sq_le to convert squared inequality to linear
  have h₃ : (2 * Dist.tv μ ν : ℝ) ^ 2 ≤ (Real.sqrt (chi2 μ ν)) ^ 2 := by
    rw [Real.sq_sqrt (by exact_mod_cast chi2_nonneg μ ν hpos)]
    exact_mod_cast h
  -- From h₃ and nonnegativity of both sides, conclude 2·TV ≤ √χ²
  have h₄ : 2 * Dist.tv μ ν ≤ Real.sqrt (chi2 μ ν) := by
    nlinarith
  -- Divide by 2
  linarith

end Shufflemath

end