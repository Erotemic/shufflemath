module

public import Shufflemath.HumanTime.Colours

@[expose] public section

/-!
# What a perfectly shuffled pile leaves behind

`σ c` is the place of card `c`, and `R` is a set of places that rest while the others are shuffled.  A statistic that such shuffles do not
change depends only on which card is at each place of `R` (`settled_eq`).  So it is a sum of statistics of `#R` cards, and orthogonal to
every clean statistic of more cards (`settled_orth`): averaging over the shuffles sends those to 0 (`settle_clean`).

This is the first half of the certificate by degree, without representation theory.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ} {R S : Finset (Fin N)} {f g : Perm (Fin N) → ℝ}

/-- Shuffles that leave the places `R` alone do not change `f`. -/
def Settled (R : Finset (Fin N)) (f : Perm (Fin N) → ℝ) : Prop :=
  ∀ q : Perm (Fin N), (∀ x ∈ R, q x = x) → ∀ σ, f (q * σ) = f σ

/-- A settled statistic sees only the cards at the places `R`. -/
theorem settled_eq (hf : Settled R f) {σ τ : Perm (Fin N)} (h : ∀ x ∈ R, σ.symm x = τ.symm x) : f σ = f τ := by
  rw [← hf (σ * τ⁻¹) (fun x hx => ?_) τ, inv_mul_cancel_right]
  change σ (τ.symm x) = x
  rw [← h x hx, apply_symm_apply]

/-- The part of a statistic where the cards `T` are the ones at rest. -/
def restPart (R T : Finset (Fin N)) (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) : ℝ :=
  if T.map σ.toEmbedding = R then f σ else 0

/-- It sees only the places of the cards `T`. -/
lemma restPart_local (hf : Settled R f) (T : Finset (Fin N)) : restPart R T f ∈ locals T := by
  intro a ha b hb σ
  have same : T.map (σ * swap a b).toEmbedding = T.map σ.toEmbedding := by
    ext x
    simp only [mem_map, coe_toEmbedding, Perm.mul_apply]
    refine exists_congr fun c => and_congr_right fun hc => ?_
    rw [swap_apply_of_ne_of_ne (by rintro rfl; exact ha hc) (by rintro rfl; exact hb hc)]
  unfold restPart
  rw [same]
  split_ifs with h
  · have out : ∀ c ∉ T, σ c ∉ R := fun c hc m => by
      rw [← h] at m
      exact hc (by simpa using m)
    rw [Equiv.mul_swap_eq_swap_mul]
    exact hf _ (fun x hx => swap_apply_of_ne_of_ne (by rintro rfl; exact out a ha hx) (by rintro rfl; exact out b hb hx)) σ
  · rfl

lemma sum_restPart (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) : ∑ T ∈ powersetCard #R univ, restPart R T f σ = f σ := by
  have key : ∀ T : Finset (Fin N), T.map σ.toEmbedding = R ↔ T = R.map σ.symm.toEmbedding := fun T => by
    constructor <;> rintro rfl <;> ext x <;> simp
  simp only [restPart, key]
  rw [sum_ite_eq', ite_eq_left (by simp [mem_powersetCard])]

/-- **A settled statistic has degree at most the number of places at rest.** -/
theorem settled_orth (hf : Settled R f) (hg : g ∈ cleans S) (more : #R < #S) : ∑ σ, g σ * f σ = 0 := by
  simp only [← sum_restPart (R := R) f, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun T hT => clean_orth hg (restPart_local hf T) (by rwa [(mem_powersetCard.mp hT).2])

/-- Sum over the shuffles that leave the places `R` alone. -/
def settle (R : Finset (Fin N)) (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) : ℝ :=
  ∑ q : Perm (Fin N) with ∀ x ∈ R, q x = x, f (q * σ)

lemma settle_settled (R : Finset (Fin N)) (f : Perm (Fin N) → ℝ) : Settled R (settle R f) := by
  intro p hp σ
  refine sum_equiv (Equiv.mulRight p) (fun q => ?_) fun q _ => by simp [mul_assoc]
  simp only [mem_filter, mem_univ, true_and, coe_mulRight, Perm.mul_apply]
  exact forall₂_congr fun x hx => by rw [hp x hx]

/-- **A perfect shuffle of the pile kills every clean statistic of more cards than rest.** -/
theorem settle_clean (hg : g ∈ cleans S) (more : #R < #S) : settle R g = 0 := by
  have still := settle_settled R g
  have zero : ∑ σ, settle R g σ * settle R g σ = 0 := by
    calc _ = ∑ q : Perm (Fin N) with ∀ x ∈ R, q x = x, ∑ σ, g (q * σ) * settle R g (q * σ) := by
          rw [sum_comm]
          refine sum_congr rfl fun σ _ => ?_
          conv_lhs => lhs; rw [settle]
          rw [sum_mul]
          exact sum_congr rfl fun q hq => by rw [still q (mem_filter.mp hq).2]
      _ = 0 := sum_eq_zero fun q _ => by
          rw [← settled_orth still hg more]
          exact Equiv.sum_comp (Equiv.mulLeft q) fun σ => g σ * settle R g σ
  funext σ
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp zero σ (mem_univ σ))

end Shufflemath.HumanTime
