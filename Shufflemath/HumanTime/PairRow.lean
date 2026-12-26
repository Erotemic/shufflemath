module

public import Shufflemath.HumanTime.FiftyNorm

@[expose] public section

/-!
# Where one riffle takes two places

A riffle is a coin for every card: `0` for the top packet, `1` for the rest.  A top card goes to the number of top cards before it, any
other card `x` to `x` plus the number of top cards behind it (`rank_coins`).  So the generating function of the new places of two cards
is a product over the coins (`two_row`), and one of `one_row` for a single card.
-/

namespace Shufflemath.HumanTime

open Finset Equiv FiniteDeck

variable {s : ℕ}

/-- The new place of `x` under the coins `ℓ`. -/
lemma rank_coins (hs : 0 < s) (ℓ : Fin s → Fin 2) (x : Fin s) : (rankEquiv s 2 hs ℓ x : ℕ) =
    if ℓ x = 0 then #{i | ℓ i = 0 ∧ i < x} else x + #{i | ℓ i = 0 ∧ x < i} := by
  have mem : ∀ j, j ∈ keyBelow s 2 ℓ x ↔ (ℓ j : ℕ) * s + j < ℓ x * s + x := fun j => by
    unfold keyBelow; rw [mem_filter]; simp only [mem_univ, true_and]; rfl
  have two : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  change #(keyBelow s 2 ℓ x) = _
  split_ifs with h
  · congr 1; ext j
    rw [mem, h, mem_filter]
    have := j.isLt; have := x.isLt
    simp only [mem_univ, true_and, Fin.lt_def]
    rcases two (ℓ j) with e | e <;> simp only [e, Fin.val_zero, Fin.val_one, true_and, one_ne_zero, false_and, iff_false] <;> omega
  · have h1 := (two (ℓ x)).resolve_left h
    have split : keyBelow s 2 ℓ x = univ.filter (fun i => i < x) ∪ univ.filter fun i => ℓ i = 0 ∧ x < i := by
      ext j
      rw [mem, h1, mem_union, mem_filter, mem_filter]
      have := j.isLt; have := x.isLt
      have ne : ℓ j = 0 → (j : ℕ) ≠ x := fun e e' => h (by rw [← Fin.ext e', e])
      simp only [mem_univ, true_and, Fin.lt_def]
      rcases two (ℓ j) with e | e <;> simp only [e, Fin.val_zero, Fin.val_one, true_and, one_ne_zero, false_and, or_false, forall_true_left] at ne ⊢ <;> omega
    rw [split, card_union_of_disjoint]
    · congr 1; rw [show univ.filter (fun i : Fin s => i < x) = Iio x by ext; simp, Fin.card_Iio]
    · rw [disjoint_left]; intro i hi hi'; simp only [mem_filter, mem_univ, true_and] at hi hi'; exact absurd hi (not_lt.mpr hi'.2.le)

/-- One coin's share in where `x` goes, if the coin of `x` is `c`. -/
def coinPow (A : ℕ) (x : ℕ) (c : Bool) (i : ℕ) : ℕ := if c then if i < x then A else 1 else if x < i then A else 1

lemma pow_rank (hs : 0 < s) (A : ℕ) (ℓ : Fin s → Fin 2) (x : Fin s) : A ^ (rankEquiv s 2 hs ℓ x : ℕ) =
    (if decide (ℓ x = 0) then 1 else A ^ (x : ℕ)) * ∏ i, if ℓ i = 0 then coinPow A x (decide (ℓ x = 0)) i else 1 := by
  rw [rank_coins, prod_ite, prod_const_one, mul_one]
  split_ifs with h h' h' <;> simp_all only [decide_true, decide_false, coinPow, ite_true, one_mul, not_true, Bool.false_eq_true, ite_false, pow_add]
  · rw [← prod_filter, prod_const, filter_filter]; rfl
  · congr 1; rw [← prod_filter, prod_const, filter_filter]; rfl

/-- Sums over coins of products are products. -/
lemma sum_coins (f : Fin s → Fin 2 → ℕ) : ∑ ℓ : Fin s → Fin 2, ∏ i, f i (ℓ i) = ∏ i, (f i 0 + f i 1) := by
  have := prod_univ_sum (fun _ : Fin s => (univ : Finset (Fin 2))) f
  rw [Fintype.piFinset_univ] at this
  rw [← this]; simp [Fin.sum_univ_two]

/-- The product over the coins, cut at two places. -/
lemma prod_cut {x y : ℕ} (h : x < y) (hy : y < s) (F : ℕ → ℕ) : ∏ i : Fin s, F i =
    (∏ i ∈ range x, F i) * F x * (∏ i ∈ range (y - x - 1), F (x + 1 + i)) * F y * ∏ i ∈ range (s - 1 - y), F (y + 1 + i) := by
  rw [Fin.prod_univ_eq_prod_range, show s = (x + 1 + (y - x - 1)) + 1 + (s - 1 - y) by omega, prod_range_add, prod_range_succ, prod_range_add,
    prod_range_succ]
  simp only [show x + 1 + (y - x - 1) = y by omega, show y + 1 + (s - 1 - y) - 1 - y = s - 1 - y by omega]

/-- One coin's share, if `x` and `y` have the coins `c` and `d` (`true` for the top packet). -/
def coinTerm (A B : ℕ) (x y : Fin s) (c d : Bool) (i : Fin s) (b : Fin 2) : ℕ :=
  if (i = x → decide (b = 0) = c) ∧ (i = y → decide (b = 0) = d) then if b = 0 then coinPow A x c i * coinPow B y d i else 1 else 0

/-- The new places of two cards, `x` before `y`. -/
def twoRow (s A B x y : ℕ) : ℕ :=
  (1 + A * B) ^ x * (1 + B) ^ (y - x - 1) * B * 2 ^ (s - 1 - y) +
  (1 + A) ^ x * 2 ^ (y - x - 1) * B ^ y * (1 + B) ^ (s - 1 - y) +
  (1 + B) ^ x * A ^ (x + 1) * (1 + A * B) ^ (y - x - 1) * (1 + A) ^ (s - 1 - y) +
  A ^ x * 2 ^ x * B ^ y * (1 + A) ^ (y - x - 1) * (1 + A * B) ^ (s - 1 - y)

theorem two_row (hs : 0 < s) (A B : ℕ) {x y : Fin s} (h : x < y) :
    ∑ ℓ : Fin s → Fin 2, A ^ (rankEquiv s 2 hs ℓ x : ℕ) * B ^ (rankEquiv s 2 hs ℓ y : ℕ) = twoRow s A B x y := by
  -- the coins of `x` and `y` first
  have each : ∀ ℓ : Fin s → Fin 2, A ^ (rankEquiv s 2 hs ℓ x : ℕ) * B ^ (rankEquiv s 2 hs ℓ y : ℕ) =
      ∑ c : Bool, ∑ d : Bool, (if c then 1 else A ^ (x : ℕ)) * (if d then 1 else B ^ (y : ℕ)) *
        ∏ i, coinTerm A B x y c d i (ℓ i) := fun ℓ => by
    rw [sum_eq_single (decide (ℓ x = 0)), sum_eq_single (decide (ℓ y = 0)), pow_rank, pow_rank, mul_mul_mul_comm, ← prod_mul_distrib]
    · congr 1
      refine prod_congr rfl fun i _ => ?_
      have ok : (i = x → decide (ℓ i = 0) = decide (ℓ x = 0)) ∧ (i = y → decide (ℓ i = 0) = decide (ℓ y = 0)) :=
        ⟨fun e => by rw [e], fun e => by rw [e]⟩
      rw [coinTerm, ite_eq_left ok]
      split_ifs <;> simp
    · intro d _ hd
      rw [prod_eq_zero (mem_univ y), mul_zero]
      rw [coinTerm, ite_eq_right fun e => hd (e.2 rfl).symm]
    · simp
    · intro c _ hc
      refine sum_eq_zero fun d _ => ?_
      rw [prod_eq_zero (mem_univ x), mul_zero]
      rw [coinTerm, ite_eq_right fun e => hc (e.1 rfl).symm]
    · simp
  have swap : ∑ ℓ : Fin s → Fin 2, A ^ (rankEquiv s 2 hs ℓ x : ℕ) * B ^ (rankEquiv s 2 hs ℓ y : ℕ) =
      ∑ c : Bool, ∑ d : Bool, (if c then 1 else A ^ (x : ℕ)) * (if d then 1 else B ^ (y : ℕ)) *
        ∏ i, (coinTerm A B x y c d i 0 + coinTerm A B x y c d i 1) := by
    rw [sum_congr rfl fun ℓ _ => each ℓ, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun d _ => by rw [← mul_sum, sum_coins]
  rw [swap]
  have xy : (x : ℕ) < y := h
  obtain ⟨F, hF⟩ : ∃ F : Bool → Bool → ℕ → ℕ, ∀ c d i, F c d i = if i = (x : ℕ) then if c then coinPow B y d i else 1 else
      if i = (y : ℕ) then if d then coinPow A x c i else 1 else 1 + coinPow A x c i * coinPow B y d i := ⟨_, fun _ _ _ => rfl⟩
  have val : ∀ c d : Bool, ∏ i : Fin s, (coinTerm A B x y c d i 0 + coinTerm A B x y c d i 1) = ∏ i : Fin s, F c d i := fun c d => by
    refine prod_congr rfl fun i _ => ?_
    have ne : x ≠ y := h.ne
    rw [hF]
    by_cases ix : i = x
    · subst ix; cases c <;> simp [coinTerm, ne, coinPow]
    · by_cases iy : i = y
      · subst iy; cases d <;> simp [coinTerm, ix, coinPow, Fin.ext_iff.not.mp ix]
      · simp [coinTerm, ix, iy, Fin.ext_iff.not.mp ix, Fin.ext_iff.not.mp iy, add_comm]
  have before : ∀ c d : Bool, ∏ i ∈ range (x : ℕ), F c d i = (1 + (if c then A else 1) * if d then B else 1) ^ (x : ℕ) := fun c d => by
    rw [prod_congr rfl (g := fun _ => 1 + (if c then A else 1) * if d then B else 1), prod_const, card_range]
    intro i hi; rw [mem_range] at hi
    rw [hF, ite_eq_right (by omega), ite_eq_right (by omega), coinPow, coinPow]
    simp only [hi, hi.trans xy, hi.not_gt, (hi.trans xy).not_gt, ite_true, ite_false]
  have between : ∀ c d : Bool, ∏ i ∈ range ((y : ℕ) - x - 1), F c d (x + 1 + i) =
      (1 + (if c then 1 else A) * if d then B else 1) ^ ((y : ℕ) - x - 1) := fun c d => by
    rw [prod_congr rfl (g := fun _ => 1 + (if c then 1 else A) * if d then B else 1), prod_const, card_range]
    intro i hi; rw [mem_range] at hi
    rw [hF, ite_eq_right (by omega), ite_eq_right (by omega), coinPow, coinPow]
    simp only [show ¬((x : ℕ) + 1 + i < x) by omega, show (x : ℕ) < x + 1 + i by omega, show (x : ℕ) + 1 + i < y by omega,
      show ¬((y : ℕ) < x + 1 + i) by omega, ite_true, ite_false]
  have after : ∀ c d : Bool, ∏ i ∈ range (s - 1 - (y : ℕ)), F c d (y + 1 + i) =
      (1 + (if c then 1 else A) * if d then 1 else B) ^ (s - 1 - (y : ℕ)) := fun c d => by
    rw [prod_congr rfl (g := fun _ => 1 + (if c then 1 else A) * if d then 1 else B), prod_const, card_range]
    intro i hi; rw [mem_range] at hi
    rw [hF, ite_eq_right (by omega), ite_eq_right (by omega), coinPow, coinPow]
    simp only [show ¬((y : ℕ) + 1 + i < x) by omega, show (x : ℕ) < y + 1 + i by omega, show ¬((y : ℕ) + 1 + i < y) by omega,
      show (y : ℕ) < y + 1 + i by omega, ite_true, ite_false]
  have atx : ∀ c d : Bool, F c d x = if c then if d then B else 1 else 1 := fun c d => by
    rw [hF, ite_eq_left rfl, coinPow]; simp only [xy, xy.not_gt, ite_true, ite_false]
  have aty : ∀ c d : Bool, F c d y = if d then if c then 1 else A else 1 := fun c d => by
    rw [hF, ite_eq_right xy.ne', ite_eq_left rfl, coinPow]; simp only [xy, xy.not_gt, ite_true, ite_false]
  simp only [val, prod_cut xy y.isLt, before, between, after, atx, aty]
  simp only [Fintype.sum_bool, twoRow, ite_true, ite_false, Bool.false_eq_true, one_mul, mul_one]
  ring

/-- A second card that is not watched. -/
theorem one_row (h2 : 2 ≤ s) (hs : 0 < s) (A : ℕ) (x : Fin s) : ∑ ℓ : Fin s → Fin 2, A ^ (rankEquiv s 2 hs ℓ x : ℕ) = numRow s A x := by
  have hx := x.isLt
  by_cases last : (x : ℕ) + 1 < s
  · have := two_row hs A 1 (x := x) (y := ⟨x + 1, last⟩) (by simp [Fin.lt_def])
    simp only [one_pow, mul_one] at this
    rw [this, twoRow, numRow, show s - 1 - (x : ℕ) = s - 1 - (x + 1) + 1 by omega]
    simp only [show (x : ℕ) + 1 - x - 1 = 0 by omega, pow_succ]; ring
  · have := two_row hs 1 A (x := ⟨0, hs⟩) (y := x) (by simp only [Fin.lt_def]; omega)
    simp only [one_pow, one_mul] at this
    obtain ⟨k, hk⟩ : ∃ k, (x : ℕ) = k + 1 := ⟨x - 1, by omega⟩
    rw [this, twoRow, numRow, hk, show s - 1 - (k + 1) = 0 by omega]
    simp only [show k + 1 - 0 - 1 = k by omega, pow_succ]; ring

end Shufflemath.HumanTime
