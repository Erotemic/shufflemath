module

public import Shufflemath.HumanTime.HandChecks
public import Shufflemath.HumanTime.HandChecksTwo
public import Shufflemath.HumanTime.HandChecksThree

@[expose] public section

/-!
# A hand of 50 cards: every deck from 51 to 750 cards

`hand_of_fifty`: for each of these decks, every threshold from 1/1024 to 1/128, and all constant prices at which carrying a packet
costs no more than a cut and a stack, one script is within a factor `most N` of the fastest legal one.  Only checks of numbers here.
-/

namespace Shufflemath.HumanTime.HandOfFifty

open BlockTable

variable {F N : ℕ}

/-! ### Dimensions -/

/-- The kernel computes the table for 750 cards in 15 piles once. -/
lemma table_ok : run 750 15 (fun c A => Nat.ble (dims.getD (2 * c) 0) (look A (2 * c)) &&
    Nat.ble (dims.getD (2 * c + 1) 0) (look A (2 * c + 1))) 375 0 (none 750) = true := by decide +kernel

lemma dims_ok (h : N ≤ 750) : (2 : ℝ) ^ dims.getD N 0 ≤ dim 750 15 N (N / 2) ^ 4 := by
  have := run_all table_ok (N / 2) (by omega)
  rw [Bool.and_eq_true] at this
  have le : dims.getD N 0 ≤ look (col 750 15 (N / 2)) N := by
    rcases Nat.mod_two_eq_zero_or_one N with e | e
    · have := Nat.le_of_ble_eq_true this.1; rwa [show 2 * (N / 2) = N by omega] at this
    · have := Nat.le_of_ble_eq_true this.2; rwa [show 2 * (N / 2) + 1 = N by omega] at this
  rw [dim, ← pow_mul, mul_comm, pow_mul, root_pow]
  exact pow_le_pow_right₀ (by norm_num) le

lemma Good.within : ∀ {x}, Good F N x → 51 ≤ N → N ≤ 750 → Fast F N
  | (_, _, _, _, _, _, _, _, _, _, _), ⟨p2, p15, q2, two, cap, s0, few, le, rated⟩, hN, hN' =>
    (hands_factor p2 (by omega) cap q2 two (by norm_num)
      ((grows (cap := 375) (by norm_num) (by norm_num)).mono hN' p15 (by omega)) (dims_ok hN')
      (pow_nonneg (zero_le_one.trans root_ge) _) rated s0 few).mono (by omega) le_rfl le_rfl (by exact_mod_cast le)

/-! ### Every deck -/

lemma two : ∀ i < 50, twoFactor (51 + i) 50 10 ≤ 94 := by decide +kernel
lemma check101 : ∀ i < 50, Good 57 (101 + i) (from101.getD i default) := by decide +kernel
lemma check151 : ∀ i < 50, Good 57 (151 + i) (from151.getD i default) := by decide +kernel
lemma check201 : ∀ i < 50, Good 57 (201 + i) (from201.getD i default) := by decide +kernel
lemma check251 : ∀ i < 50, Good 117 (251 + i) (from251.getD i default) := by decide +kernel
lemma check301 : ∀ i < 25, Good 117 (301 + i) (from301.getD i default) := by decide +kernel
lemma check326 : ∀ i < 25, Good 117 (326 + i) (from301.getD (25 + i) default) := by decide +kernel

lemma within_two (h : 51 ≤ N) (h' : N ≤ 100) : Fast 94 N := by
  have small : 1 / (N : ℝ) + 1 / 2 ^ 7 < 1 := by
    have : 1 / (N : ℝ) ≤ 1 / 51 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    norm_num at this ⊢; linarith
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (two_hands_factor (by omega) (by omega) (by omega) small).mono (by omega) le_rfl le_rfl (by exact_mod_cast two i (by omega))

/-- The factor that is proved for `N` cards. -/
def most (N : ℕ) : ℕ := if N ≤ 100 then 94 else if N ≤ 250 then 57 else if N ≤ 400 then 117 else if N ≤ 500 then 204 else 313

lemma within_most (h : 51 ≤ N) (h' : N ≤ 750) : Fast (most N) N := by
  rcases Nat.lt_or_ge 100 N with a | a
  swap
  · rw [most, ite_eq_left a]; exact within_two h a
  have pick : ∀ {a n F : ℕ} {x : ℕ → Row}, (∀ i < n, Good F (a + i) (x i)) → a ≤ N → N < a + n → (h : most N = F := by unfold most; split_ifs <;> omega) →
      Fast (most N) N := fun g h1 h2 e => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [e]; exact (g i (by omega)).within h h'
  rcases Nat.lt_or_ge N 151 with b | b
  · exact pick check101 (by omega) b
  rcases Nat.lt_or_ge N 201 with b | b
  · exact pick check151 (by omega) b
  rcases Nat.lt_or_ge N 251 with b | b
  · exact pick check201 (by omega) b
  rcases Nat.lt_or_ge N 301 with b | b
  · exact pick check251 (by omega) b
  rcases Nat.lt_or_ge N 326 with b | b
  · exact pick check301 (by omega) b
  rcases Nat.lt_or_ge N 351 with b | b
  · exact pick check326 (by omega) b
  rcases Nat.lt_or_ge N 376 with b | b
  · exact pick check351 (by omega) b
  rcases Nat.lt_or_ge N 401 with b | b
  · exact pick check376 (by omega) b
  rcases Nat.lt_or_ge N 426 with b | b
  · exact pick check401 (by omega) b
  rcases Nat.lt_or_ge N 451 with b | b
  · exact pick check426 (by omega) b
  rcases Nat.lt_or_ge N 476 with b | b
  · exact pick check451 (by omega) b
  rcases Nat.lt_or_ge N 501 with b | b
  · exact pick check476 (by omega) b
  rcases Nat.lt_or_ge N 526 with b | b
  · exact pick check501 (by omega) b
  rcases Nat.lt_or_ge N 551 with b | b
  · exact pick check526 (by omega) b
  rcases Nat.lt_or_ge N 576 with b | b
  · exact pick check551 (by omega) b
  rcases Nat.lt_or_ge N 601 with b | b
  · exact pick check576 (by omega) b
  rcases Nat.lt_or_ge N 626 with b | b
  · exact pick check601 (by omega) b
  rcases Nat.lt_or_ge N 651 with b | b
  · exact pick check626 (by omega) b
  rcases Nat.lt_or_ge N 676 with b | b
  · exact pick check651 (by omega) b
  rcases Nat.lt_or_ge N 701 with b | b
  · exact pick check676 (by omega) b
  rcases Nat.lt_or_ge N 726 with b | b
  · exact pick check701 (by omega) b
  exact pick check726 (by omega) (by omega)

/-- **A hand of 50, every deck from 51 to 750 cards.**  For every threshold between 1/1024 and 1/128 one script is, at all constant
prices at which carrying a packet costs no more than a cut and a stack, within a factor `most N` of the fastest legal script: 94 up to
100 cards, 57 up to 250, 117 up to 400, 204 up to 500 and 313 up to 750. -/
theorem hand_of_fifty (h : 51 ≤ N) (h' : N ≤ 750) {ε : ℝ} (lo : 1 / 1024 ≤ ε) (hi : ε ≤ 1 / 128) : WithinFactor 50 N ε ε (most N) :=
  (within_most h h').mono (by omega) (by norm_num at lo ⊢; exact lo) (by norm_num at hi ⊢; exact hi) le_rfl

/-- Full hands: 150, 200, ..., 500 cards. -/
theorem full_hands : Fast 25 150 ∧ Fast 27 200 ∧ Fast 31 250 ∧ Fast 44 300 ∧ Fast 50 350 ∧ Fast 66 400 ∧ Fast 95 450 ∧ Fast 91 500 := by
  refine ⟨Good.within (x := from101.getD 49 default) ?_ ?_ ?_, Good.within (x := from151.getD 49 default) ?_ ?_ ?_,
    Good.within (x := from201.getD 49 default) ?_ ?_ ?_, Good.within (x := from251.getD 49 default) ?_ ?_ ?_,
    Good.within (x := from301.getD 49 default) ?_ ?_ ?_, Good.within (x := from351.getD 49 default) ?_ ?_ ?_,
    Good.within (x := from401.getD 49 default) ?_ ?_ ?_, Good.within (x := from451.getD 49 default) ?_ ?_ ?_⟩ <;> decide +kernel

end Shufflemath.HumanTime.HandOfFifty
