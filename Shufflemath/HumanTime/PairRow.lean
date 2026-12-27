module

public import Shufflemath.HumanTime.PackedChain
public import Shufflemath.RiffleLaw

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

/-- Ways, out of `2 ^ s`, for a card to go from place `x` to place `y` in one riffle. -/
def num (s x y : ℕ) : ℕ := x.choose y * 2 ^ (s - 1 - x) + (s - 1 - x).choose (s - 1 - y) * 2 ^ x

/-- The packed row. -/
def numRow (s W x : ℕ) : ℕ := (1 + W) ^ x * 2 ^ (s - 1 - x) + W ^ x * (1 + W) ^ (s - 1 - x) * 2 ^ x

lemma pack_num (W : ℕ) {x : ℕ} (hx : x < s) : pack W (num s x) s = numRow s W x := by
  simp only [pack, num, numRow, add_mul, sum_add_distrib]
  congr 1
  · rw [add_comm 1 W, add_pow, sum_mul]
    symm
    refine sum_subset_zero_on_sdiff (range_subset_range.mpr (by omega)) (fun y hy => ?_) fun y _ => by simp; ring
    simp only [mem_sdiff, mem_range] at hy
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [add_comm 1 W, add_pow, mul_sum, sum_mul]
    symm
    refine sum_bij_ne_zero (fun k _ _ => x + k) (fun k hk _ => ?_) (fun _ _ _ _ _ _ h => by omega) (fun y hy nz => ?_) fun k hk _ => ?_
    · simp only [mem_range] at hk ⊢; omega
    · have le : x ≤ y := by
        by_contra h
        exact nz (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)
      simp only [mem_range] at hy
      have e : s - 1 - y = s - 1 - x - (y - x) := by omega
      refine ⟨y - x, by rw [mem_range]; omega, ?_, by omega⟩
      rw [e, Nat.choose_symm (by omega)] at nz
      intro z; apply nz
      have : W ^ y = W ^ x * W ^ (y - x) := by rw [← pow_add]; congr 1; omega
      rw [this, ← z]; simp; ring
    · simp only [mem_range] at hk
      have e : s - 1 - (x + k) = s - 1 - x - k := by omega
      rw [e, Nat.choose_symm (by omega), pow_add]; simp; ring

/-- The new place of `x` under the coins `ℓ`. -/
lemma rank_coins (ℓ : Fin s → Fin 2) (x : Fin s) : (Tuple.standardize ℓ x : ℕ) =
    if ℓ x = 0 then #{i | ℓ i = 0 ∧ i < x} else x + #{i | ℓ i = 0 ∧ x < i} := by
  have two : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  rw [standardize_val]
  split_ifs with h
  · congr 1; ext j
    simp only [mem_filter, mem_univ, true_and, h, Fin.not_lt_zero, false_or]
  · have h1 := (two (ℓ x)).resolve_left h
    have split : (univ.filter fun j => ℓ j < ℓ x ∨ ℓ j = ℓ x ∧ j < x) = univ.filter (fun i => i < x) ∪ univ.filter fun i => ℓ i = 0 ∧ x < i := by
      ext j
      have ne : ℓ j = 0 → j ≠ x := fun e e' => h (by rw [← e', e])
      simp only [mem_union, mem_filter, mem_univ, true_and, h1]
      rcases two (ℓ j) with e | e
      · simp only [e, Fin.zero_lt_one, true_or, true_and, true_iff]; exact lt_or_gt_of_ne (ne e)
      · simp [e]
    rw [split, card_union_of_disjoint]
    · congr 1; rw [show univ.filter (fun i : Fin s => i < x) = Iio x by ext; simp, Fin.card_Iio]
    · rw [disjoint_left]; intro i hi hi'; simp only [mem_filter, mem_univ, true_and] at hi hi'; exact absurd hi (not_lt.mpr hi'.2.le)

/-- One coin's share in where `x` goes, if the coin of `x` is `c`. -/
def coinPow (A : ℕ) (x : ℕ) (c : Bool) (i : ℕ) : ℕ := if c then if i < x then A else 1 else if x < i then A else 1

lemma pow_rank (A : ℕ) (ℓ : Fin s → Fin 2) (x : Fin s) : A ^ (Tuple.standardize ℓ x : ℕ) =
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
    ∑ ℓ : Fin s → Fin 2, A ^ (Tuple.standardize ℓ x : ℕ) * B ^ (Tuple.standardize ℓ y : ℕ) = twoRow s A B x y := by
  -- the coins of `x` and `y` first
  have each : ∀ ℓ : Fin s → Fin 2, A ^ (Tuple.standardize ℓ x : ℕ) * B ^ (Tuple.standardize ℓ y : ℕ) =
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
  have swap : ∑ ℓ : Fin s → Fin 2, A ^ (Tuple.standardize ℓ x : ℕ) * B ^ (Tuple.standardize ℓ y : ℕ) =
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
theorem one_row (h2 : 2 ≤ s) (A : ℕ) (x : Fin s) : ∑ ℓ : Fin s → Fin 2, A ^ (Tuple.standardize ℓ x : ℕ) = numRow s A x := by
  have hx := x.isLt
  have hs : 0 < s := by omega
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

lemma num_le (x y : ℕ) (hx : x < s) : num s x y ≤ 2 ^ s := by
  have h1 := Nat.mul_le_mul_right (2 ^ (s - 1 - x)) (Nat.choose_le_two_pow x y)
  have h2 := Nat.mul_le_mul_right (2 ^ x) (Nat.choose_le_two_pow (s - 1 - x) (s - 1 - y))
  rw [← pow_add, show x + (s - 1 - x) = s - 1 by omega] at h1
  rw [← pow_add, show s - 1 - x + x = s - 1 by omega] at h2
  have : 2 ^ s = 2 ^ (s - 1) + 2 ^ (s - 1) := by rw [← two_mul, ← pow_succ']; congr 1; omega
  rw [num]; omega

/-- **One riffle, one card**: the ways to come from place `x` to `y` are the digits of `numRow`. -/
lemma num_eq (x y : Fin s) : posMatrix (singleRiffleLaw s) x y = (num s x y : ℚ) / 2 ^ s := by
  have hx := x.isLt
  have hs : 0 < s := by omega
  let c : ℕ → ℕ := fun z => #{ℓ : Fin s → Fin 2 | (Tuple.standardize ℓ x : ℕ) = z}
  have mass : posMatrix (singleRiffleLaw s) x y = (c y : ℚ) / 2 ^ s := by
    rw [singleRiffleLaw_eq, posMatrix, shuffle, Convexity.StdSimplex.map_map, uniform_map]
    simp [c, Fin.ext_iff]
  rw [mass]
  congr 2
  by_cases h2 : 2 ≤ s
  · let W := 2 ^ s + 1
    have small : ∀ z, c z < W := fun z => Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))
    have packs : pack W c s = pack W (num s x) s := by
      rw [pack_num W hx, ← one_row h2 W x, pack, ← sum_fiberwise_of_maps_to (g := fun ℓ : Fin s → Fin 2 => (Tuple.standardize ℓ x : ℕ)) (t := range s)
        fun ℓ _ => mem_range.mpr (Tuple.standardize ℓ x).isLt]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_congr rfl fun ℓ hℓ => by rw [(mem_filter.mp hℓ).2], sum_const, smul_eq_mul]
    rw [← pack_digit c small s y y.isLt, packs, pack_digit _ (fun z => Nat.lt_succ_of_le (num_le _ _ hx)) s y y.isLt]
  · obtain rfl : s = 1 := by omega
    have all : c y = 2 := by
      change #_ = 2
      rw [filter_true_of_mem fun ℓ _ => congrArg Fin.val (Subsingleton.elim _ _)]; simp
    rw [all, Subsingleton.elim x 0, Subsingleton.elim y 0]; rfl

end Shufflemath.HumanTime
