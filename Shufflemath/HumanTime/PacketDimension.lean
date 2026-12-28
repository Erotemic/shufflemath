module

public import Shufflemath.HumanTime.BigSpaces

@[expose] public section

/-!
# Dimension away from constants and permutation sign

A nonzero space of statistics closed under renaming on at least 17 cards,
with neither constant nor sign direction, has dimension at least n−1.
The one-card case uses the same correlation estimate as higher degrees.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ} {V : Submodule ℝ (Perm (Fin N) → ℝ)}

private lemma central_four (f : ℕ) (hf : 5 ≤ f) :
    f * f * (f+1) ≤ (f+f).choose f := by
  have mid := Nat.choose_le_middle 4 (f+f)
  rw [show (f+f)/2 = f by omega] at mid
  refine le_trans ?_ mid
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos 4)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hf
  norm_num [Nat.factorial, Nat.descFactorial, show 5+x+(5+x) = (x+x)+10 by omega]
  nlinarith [Nat.zero_le (x^4), Nat.zero_le (x^3), Nat.zero_le (x^2)]

private lemma outer_three (f q : ℕ) (hf : 5 ≤ f) (hq : 2 ≤ q) (le : q ≤ f) :
    (f+q-1)*(q+1) ≤ (f+q).choose q := by
  by_cases two : q = 2
  · subst q
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [Nat.two_mul_choose_two]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ f+2)]
  have h := Nat.choose_le_choose f (by omega : f+3 ≤ f+q)
  rw [Nat.choose_symm_add, Nat.choose_symm_add (a := f) (b := q)] at h
  refine (Nat.mul_le_mul (by omega : f+q-1 ≤ f+f-1) (by omega : q+1 ≤ f+1)).trans
    (le_trans ?_ h)
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos 3)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hf
  norm_num [Nat.factorial, Nat.descFactorial, show 5+x+(5+x) = (x+x)+10 by omega]
  nlinarith [Nat.zero_le (x^3), Nat.zero_le (x^2)]

lemma roomy_linear (hN : 17 ≤ N) :
    Roomy N (Nat.sqrt (N-1)) (↑(N-1 : ℕ)) := by
  intro f big small
  have f5 : 5 ≤ f := by
    have h : 4 ≤ Nat.sqrt (N-1) := Nat.le_sqrt.mpr (by omega)
    omega
  refine (mul_le_mul_of_nonneg_left (overlap_le (min_le_left _ _)) (Nat.cast_nonneg _)).trans ?_
  suffices (N-1)*(min f (N-f)+1) ≤ (f + min f (N-f)).choose (min f (N-f)) by
    exact_mod_cast this
  by_cases h : f ≤ N-f
  · rw [min_eq_left h]
    exact (Nat.mul_le_mul_right _ (Nat.sqrt_lt.mp big).le).trans (central_four f f5)
  · rw [min_eq_right (by omega : N-f ≤ f)]
    have h := outer_three f (N-f) f5 (by omega) (by omega)
    rw [show f + (N-f) = N by omega] at h ⊢
    exact h

private lemma room_of_card (hN : 2 ≤ N) (hV : Renames V) {S : Finset (Fin N)}
    (one : #S = 1) (ne : V ⊓ cleans S ≠ ⊥) :
    N-1 ≤ Module.finrank ℝ V := by
  have copies := copies_space (V := V) (subset_univ S) (V₀ := V ⊓ cleans S) inf_le_right
    fun f hf π _ => hV f hf.1 π
  rw [card_univ, Fintype.card_fin, one, Nat.choose_one_right] at copies
  have low : (1 : ℝ) ≤ Module.finrank ℝ (V ⊓ cleans S : Submodule ℝ _) := by
    exact_mod_cast Submodule.one_le_finrank_iff.mpr ne
  have ov : overlap N N 1 = 1 + 1 / (↑(N-1 : ℕ) : ℝ) := by
    have pos : 0 < (↑(N-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N-1)
    rw [overlap, min_eq_left (by omega : 1 ≤ N-1)]
    simp [sum_range_succ]
    field_simp
  rw [ov] at copies
  have bound := (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg N : (0 : ℝ) ≤ N)).trans copies
  have pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, mul_one] at bound
  field_simp at bound
  have : (N : ℝ) - 1 ≤ Module.finrank ℝ V := by
    apply le_of_mul_le_mul_left _ (by linarith : (0 : ℝ) < N)
    linarith
  exact_mod_cast (show (↑(N-1 : ℕ) : ℝ) ≤ Module.finrank ℝ V by
    rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one])

/-- Any nonzero space invariant under renaming and containing neither
constants nor the sign has at least as many dimensions as the centered
statistics of one card. -/
theorem packet_dimension (hN : 17 ≤ N) (hV : Renames V) (ne : V ≠ ⊥)
    (zero : V ⊓ cleans ∅ = ⊥) (parity : signs V ⊓ cleans ∅ = ⊥) :
    N-1 ≤ Module.finrank ℝ V := by
  by_contra! small
  have none : ∀ {W : Submodule ℝ (Perm (Fin N) → ℝ)}, Renames W →
      W ⊓ cleans ∅ = ⊥ → Module.finrank ℝ W < N-1 →
      ∀ S : Finset (Fin N), #S ≤ 1 → W ⊓ cleans S = ⊥ := by
    intro W hW empty few S le
    by_cases e : S = ∅
    · rwa [e]
    have := card_pos.mpr (ne_empty_iff_nonempty.mp e)
    by_contra no
    exact few.not_ge (room_of_card (by omega) hW (by omega) no)
  have many := Nat.sqrt_mul_sqrt_lt_succ (N-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at many
  have big := dim_big (roomy_linear hN) many hV ne (none hV zero small)
    (none (signs_renames hV) parity (by rwa [finrank_signs]))
  exact small.not_ge (by exact_mod_cast big)

end Shufflemath.HumanTime
