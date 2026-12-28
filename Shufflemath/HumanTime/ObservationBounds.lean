module

public import Shufflemath.HumanTime.Slices

@[expose] public section

/-!
# Lower bounds from several observations of one outcome

The observation maps can overlap arbitrarily. A table on each marginal
only needs lower masses. For a quadratic score use pair marginals,
charging the missing mass separately for each ordered pair.
-/

namespace Shufflemath.HumanTime

open Finset FiniteDeck

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

lemma ex_fintype_sum (p : Dist α) (f : ι → α → ℝ) :
    ex p (fun x => ∑ i, f i x) = ∑ i, ex p (f i) := by
  simp only [ex, mul_sum]
  rw [sum_comm]

/-- A lower mass estimate controls a signed expectation if we charge all
missing probability at a common upper bound. -/
theorem ex_le_of_lower_mass (p : Dist α) (r g : α → ℝ) (M : ℝ)
    (hr : ∀ x, r x ≤ Dist.mass p x) (hg : ∀ x, g x ≤ M) :
    ex p g ≤ (∑ x, r x * g x) + (1 - ∑ x, r x) * M := by
  have h : ∑ x, ((Dist.mass p x : ℝ) - r x) * g x ≤
      ∑ x, ((Dist.mass p x : ℝ) - r x) * M :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg x) (sub_nonneg.mpr (hr x))
  rw [← sum_mul, sum_sub_distrib, sum_mass] at h
  simp only [sub_mul, sum_sub_distrib] at h
  unfold ex
  linarith

variable [Nonempty α]

/-- Jointly test any family of marginals. Only the range of the sum
matters, even when several terms depend on the same cards. -/
theorem overlapping_tests (p : Dist α) (observe : ι → α → β) (r g : ι → β → ℝ)
    (hr : ∀ i y, r i y ≤ Dist.mass (p.map (observe i)) y)
    (hg : ∀ i y, 0 ≤ g i y) {w : ℝ}
    (hw : Within w fun x => ∑ i, g i (observe i x)) :
    (∑ i, ∑ y, r i y * g i y) - (∑ i, avg fun x => g i (observe i x)) ≤
      w * (Dist.tv p (GSR.uniformDist _) : ℚ) := by
  have h := (le_abs_self _).trans (abs_ex_sub_avg_le p hw)
  rw [ex_fintype_sum, avg_fintype_sum] at h
  refine le_trans (sub_le_sub ?_ le_rfl) h
  refine sum_le_sum fun i _ => ?_
  rw [← ex_map p (observe i) (g i)]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hr i y) (hg i y)

/-- Clip the loss under uniformity. Removing the cap under the
candidate law permits an upper estimate from moments alone. -/
theorem clipped_loss (p : Dist α) (loss : α → ℝ) (hl : ∀ x, 0 ≤ loss x)
    {w : ℝ} (hw : 0 ≤ w) :
    avg (fun x => min w (loss x)) - ex p loss ≤
      w * (Dist.tv p (GSR.uniformDist _) : ℚ) := by
  have h : Within w (fun x => min w (loss x)) :=
    ⟨0, fun x => ⟨le_min hw (hl x), by simp⟩⟩
  exact sub_le_comm.mp ((ex_ge_avg p h).trans (ex_mono p fun x => min_le_right _ _))


/-- A quadratic score uses only pair marginals, including the diagonal.
The per-position weights may already include a centering constant. -/
theorem pair_score (p : Dist α) (observe : ι → α → β) (g : ι → β → ℝ)
    (r : ι → ι → β × β → ℝ) (M : ι → ℝ)
    (hr : ∀ i j y, r i j y ≤ Dist.mass (p.map fun x => (observe i x, observe j x)) y)
    (hg : ∀ i y, |g i y| ≤ M i) (d : ℝ) :
    avg (fun x => min (d^2) ((∑ i, g i (observe i x))^2)) -
      (∑ i, ∑ j, ((∑ y, r i j y * (g i y.1 * g j y.2)) +
        (1 - ∑ y, r i j y) * (M i * M j))) ≤
      d^2 * (Dist.tv p (GSR.uniformDist _) : ℚ) := by
  refine le_trans (sub_le_sub le_rfl ?_)
    (clipped_loss p (fun x => (∑ i, g i (observe i x))^2) (fun x => sq_nonneg _) (sq_nonneg d))
  simp only [pow_two, sum_mul]
  simp only [mul_sum, ex_fintype_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have e := ex_le_of_lower_mass (p.map fun x => (observe i x, observe j x)) (r i j)
    (fun y => g i y.1 * g j y.2) (M i * M j) (hr i j) (fun y => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hg i y.1) (hg j y.2) (abs_nonneg _) ((abs_nonneg _).trans (hg i y.1)))
  rw [ex_map] at e
  exact e

end Shufflemath.HumanTime
