module

public import Shufflemath.HumanTime.PileNorms
public import Shufflemath.HumanTime.OneCard

@[expose] public section

/-!
# Riffles in front of an exchange

After a phase of riffles a pile is cut into its first `t` cards and the rest.  A later perfect mix forgets the order inside both parts.
Averaged over it, the first-order error of the riffles telescopes: only the first and the last card of the pile count, and only if they
end in different parts (`ahead_eq`).  `ahead_sq` bounds what is left, in mean square.
-/

namespace Shufflemath.HumanTime

open Finset Equiv FiniteDeck

variable {s t : ℕ}

/-- 1 for the first `t` places. -/
noncomputable def early (t : ℕ) (x : Fin s) : ℝ := if (x : ℕ) < t then 1 else 0

/-- One pair of neighbours, averaged over the orders inside the parts. -/
lemma avg_sg_ahead [Fintype (slices s t)] (p : Perm (Fin s)) {i j : Fin s} (ne : i ≠ j) :
    (avg fun x : slices s t => sg ((x : Perm (Fin s))⁻¹ * p) i j) = early t (p i) - early t (p j) := by
  have pne := p.injective.ne ne
  have inv : ∀ (x : slices s t) y, (((x : Perm (Fin s))⁻¹ y : ℕ) < t ↔ (y : ℕ) < t) := fun x => (inv_mem x.2 : (x : Perm (Fin s))⁻¹ ∈ slices s t)
  by_cases same : (p i : ℕ) < t ↔ (p j : ℕ) < t
  · let w : slices s t := ⟨swap (p i) (p j), swap_mem_slices same⟩
    have turn : ∀ x : slices s t, sg (((w * x : slices s t) : Perm (Fin s))⁻¹ * p) i j = -sg ((x : Perm (Fin s))⁻¹ * p) i j := fun x => by
      rw [← sg_swap _ ne]
      simp [sg, w, Perm.mul_apply, mul_inv_rev]; congr
    have := avg_equiv (Equiv.mulLeft w) fun x : slices s t => sg ((x : Perm (Fin s))⁻¹ * p) i j
    simp only [Equiv.coe_mulLeft, turn, avg_neg] at this
    have e : early t (p i) = early t (p j) := by simp only [early, same]
    rw [e, sub_self]; linarith
  · have each : ∀ x : slices s t, sg ((x : Perm (Fin s))⁻¹ * p) i j = early t (p i) - early t (p j) := fun x => by
      have a := inv x (p i); have b := inv x (p j)
      simp only [sg, early, Perm.mul_apply, Fin.lt_def]
      by_cases h : (p i : ℕ) < t
      · have h' : ¬(p j : ℕ) < t := fun h' => same (iff_of_true h h')
        rw [ite_eq_left h, ite_eq_right h', ite_eq_left (by have := a.mpr h; have := b.not.mpr h'; omega)]; ring
      · have h' : (p j : ℕ) < t := by_contra fun h' => same (iff_of_false h h')
        rw [ite_eq_right h, ite_eq_left h', ite_eq_right (by have := a.not.mpr h; have := b.mpr h'; omega)]; ring
    simp only [each, avg_same]

/-- **The sum over all neighbours telescopes.** -/
lemma ahead_eq [Fintype (slices s t)] (hs : 0 < s) (p : Perm (Fin s)) :
    (avg fun x : slices s t => kept ((x : Perm (Fin s))⁻¹ * p)) = early t (p ⟨0, hs⟩) - early t (p ⟨s - 1, by omega⟩) := by
  unfold kept
  rw [avg_fintype_sum]
  let F : ℕ → ℝ := fun i => if h : i < s then early t (p ⟨i, h⟩) else 0
  have each : ∀ i : Fin (s - 1), (avg fun x : slices s t => sg ((x : Perm (Fin s))⁻¹ * p) ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = F i - F (i + 1) := fun i => by
    rw [avg_sg_ahead p (by simp [Fin.ext_iff])]
    simp only [F]
    rw [dite_eq_left (by omega : (i : ℕ) < s), dite_eq_left (by omega : (i : ℕ) + 1 < s)]
  rw [sum_congr rfl fun i _ => each i, ← sum_range fun i => F i - F (i + 1), sum_range_sub']
  simp only [F]
  rw [dite_eq_left hs, dite_eq_left (by omega : s - 1 < s)]

lemma ends_sq (h2 : 2 ≤ s) (ht : t ≤ s) : (avg fun p : Perm (Fin s) => (early t (p ⟨0, by omega⟩) - early t (p ⟨s - 1, by omega⟩)) ^ 2) =
    2 * t * (s - t) / (s * (s - 1)) := by
  rw [avg_pair (by simp [Fin.ext_iff]; omega) fun a b => (early t a - early t b) ^ 2]
  congr 1
  have e : ∀ a b : Fin s, (if a = b then 0 else (early t a - early t b) ^ 2) = early t a + early t b - 2 * (early t a * early t b) := fun a b => by
    split_ifs with h
    · subst h; unfold early; split_ifs <;> norm_num
    · unfold early; split_ifs <;> norm_num
  have one : ∑ a : Fin s, early t a = t := by unfold early; rw [sum_boole, card_low ht]
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul]
  ring

/-- **What is left of the density of `r` riffles**, averaged over the orders inside the parts. -/
theorem ahead_sq (h2 : 2 ≤ s) (ht : t ≤ s) (r : ℕ) {v z : ℚ} (v0 : 0 ≤ v) (z0 : 0 ≤ z) (hv : (2 * t * (s - t) / (s * (s - 1)) : ℚ) ≤ v ^ 2)
    (hz : meanSq s (2 ^ r) (secondOrder s (2 ^ r)) ≤ z ^ 2) :
    (avg fun p => folded (slices s t) (dens s r) p ^ 2) ≤ ((1 + (s * v / (2 * 2 ^ r) + z) ^ 2 : ℚ) : ℝ) := by
  let := Fintype.ofFinite (slices s t)
  have hs : 0 < s := by omega
  have split : ∀ q, folded (slices s t) (dens s r) q⁻¹ - 1 = s / (2 * 2 ^ r) * (early t (q ⟨0, hs⟩) - early t (q ⟨s - 1, by omega⟩)) +
      avg fun x : slices s t => rest s r ((x : Perm (Fin s))⁻¹ * q) := fun q => by
    have e : folded (slices s t) (dens s r) q⁻¹ - 1 = avg fun x : slices s t => dens s r (q⁻¹ * (x : Perm (Fin s))) - 1 := by
      rw [avg_sub, avg_same]; rfl
    rw [e]
    simp only [dens_sub hs, mul_inv_rev, inv_inv]
    rw [avg_add, avg_mul, ahead_eq hs]
  have mean : avg (folded (slices s t) (dens s r)) = 1 := by
    unfold folded
    rw [avg_comm]
    simp only [avg_mul_right _ (dens s r), dens_one, avg_same]
  have near : (avg fun p => (folded (slices s t) (dens s r) p - 1) ^ 2) ≤ ((s * v / (2 * 2 ^ r) + z : ℚ) : ℝ) ^ 2 := by
    rw [← avg_equiv (Equiv.inv (Perm (Fin s)))]
    simp only [Equiv.inv_apply, split]
    push_cast
    refine avg_add_sq (by positivity) (by exact_mod_cast z0) ?_ ?_
    · simp only [mul_pow]
      rw [avg_mul, ends_sq h2 ht, show (s * v / (2 * 2 ^ r) : ℝ) = s / (2 * 2 ^ r) * v by ring, mul_pow]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv) (sq_nonneg _)
    · refine (avg_le_avg fun q => sq_avg_le _).trans ?_
      rw [avg_comm]
      simp only [avg_mul_left _ fun p => rest s r p ^ 2, avg_same]
      have := avg_descents hs (2 ^ r) (secondOrder s (2 ^ r))
      push_cast at this
      exact (le_of_eq this).trans (by exact_mod_cast hz)
  have e : ∀ p, folded (slices s t) (dens s r) p ^ 2 = (folded (slices s t) (dens s r) p - 1) ^ 2 + (2 * folded (slices s t) (dens s r) p + -1) := fun p => by ring
  simp only [e]
  rw [avg_add, avg_add, avg_mul, mean, avg_same]
  push_cast at near ⊢
  linarith

end Shufflemath.HumanTime
