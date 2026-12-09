/- Uncompiled source-targeted hints against 9181298. Adapt elaboration only;
   compile small lemmas in isolation, then port to canonical modules. No new
   imports upstream, axioms, or changes to operator fixtures are intended. -/
import Shufflemath.FiniteDeck.BLRadius
import Shufflemath.TotalVariation
import Mathlib.Tactic

open Shufflemath Shufflemath.FiniteDeck Shufflemath.BernoulliLaplaceGeneral

namespace QwenSpectralDraft

-- The existing attainment proof contains this fact locally. Export it.
theorem abs_le_radius (p : ExchangeAdmissible) (j : Nat)
    (hj : 1 ≤ j) (hjd : j ≤ blModeDegree p) :
    |blEigenvalue p.N p.m p.k j| ≤ blSpectralRadius p := by
  rw [blSpectralRadius, Finset.le_fold_max]
  exact Or.inr ⟨j, Finset.mem_Ico.mpr ⟨hj, by omega⟩, le_rfl⟩

section Finite
variable {X : Type*} [Fintype X] [DecidableEq X]

def centeredDensity (pi mu : Dist X) (x : X) : Rat :=
  (Dist.mass mu x - Dist.mass pi x) / Dist.mass pi x

theorem mass_mul_density (pi mu : Dist X) (hpi : ∀ x, 0 < Dist.mass pi x) (x : X) :
    Dist.mass pi x * centeredDensity pi mu x = Dist.mass mu x - Dist.mass pi x := by
  unfold centeredDensity
  field_simp [ne_of_gt (hpi x)] <;> ring

theorem density_centered (pi mu : Dist X) (hpi : ∀ x, 0 < Dist.mass pi x) :
    weightedInner pi (fun _ => 1) (centeredDensity pi mu) = 0 := by
  unfold weightedInner
  simp only [mul_one]
  rw [Finset.sum_congr rfl (fun x _ => mass_mul_density pi mu hpi x),
    Finset.sum_sub_distrib, Dist.sum_mass, Dist.sum_mass, sub_self]

-- Single-step density evolution under detailed balance. No spectral machinery.
theorem density_step (pi mu : Dist X) (K : FiniteKernel X X)
    (hpi : ∀ x, 0 < Dist.mass pi x) (hdb : DetailedBalance pi K) :
    centeredDensity pi (FiniteKernel.apply mu K) = applyFn K (centeredDensity pi mu) := by
  funext y
  apply (mul_left_cancel₀ (ne_of_gt (hpi y)))
  rw [mass_mul_density pi (FiniteKernel.apply mu K) hpi y]
  calc
    Dist.mass (FiniteKernel.apply mu K) y - Dist.mass pi y =
        ∑ x, (Dist.mass mu x - Dist.mass pi x) * Dist.mass (K x) y := by
      rw [← detailedBalance_implies_stationary pi K hdb y,
        FiniteKernel.apply_mass, FiniteKernel.apply_mass, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    _ = ∑ x, Dist.mass pi y * (Dist.mass (K y) x * centeredDensity pi mu x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← mass_mul_density pi mu hpi x]
      calc
        Dist.mass pi x * centeredDensity pi mu x * Dist.mass (K x) y =
            (Dist.mass pi x * Dist.mass (K x) y) * centeredDensity pi mu x := by ring
        _ = _ := by rw [hdb x y]; ring
    _ = Dist.mass pi y * applyFn K (centeredDensity pi mu) y := by
      rw [applyFn, Finset.mul_sum]

-- Squared TV from weighted L2 via the elementary nonnegative variance
-- expansion. Factor out row-Jensen from BLRadius if helpful.
theorem weighted_abs_sq_le (pi : Dist X) (g : X → Rat) :
    (∑ x, Dist.mass pi x * |g x|) ^ 2 ≤ weightedInner pi g g := by
  let c := ∑ x, Dist.mass pi x * |g x|
  have hnonneg : 0 ≤ ∑ x, Dist.mass pi x * (|g x| - c)^2 :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (Dist.mass_nonneg pi x) (sq_nonneg _))
  have hexpand : (∑ x, Dist.mass pi x * (|g x| - c)^2) = weightedInner pi g g - c^2 := by
    calc
      _ = ∑ x, (Dist.mass pi x * (g x * g x) -
           (2*c)*(Dist.mass pi x*|g x|) + c^2 * Dist.mass pi x) := by
        apply Finset.sum_congr rfl
        intro x _
        have hsq : |g x|^2 = g x * g x := by rw [sq_abs, pow_two]
        calc
          Dist.mass pi x * (|g x| - c)^2 =
              Dist.mass pi x * (|g x|^2 - 2 * |g x| * c + c^2) := by ring
          _ = _ := by rw [hsq]; ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, Dist.sum_mass]
        have hw : (∑ x, Dist.mass pi x * (g x*g x)) = weightedInner pi g g := by
          unfold weightedInner
          exact Finset.sum_congr rfl (fun x _ => by ring)
        rw [hw]
        change weightedInner pi g g - 2*c*c + c^2*1 = _
        ring
  rw [hexpand] at hnonneg
  change c^2 ≤ weightedInner pi g g
  linarith

end Finite
end QwenSpectralDraft
