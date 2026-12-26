module

public import Shufflemath.HumanTime.ManyHandsFactor
public import Shufflemath.HumanTime.TwoHandsFactor

@[expose] public section

/-!
# A hand of 50 cards: every deck from 51 to 250 cards

`hand_of_fifty`: for each of these decks, every threshold from 1/1024 to 1/128, and all constant prices at which carrying a packet
costs no more than a cut and a stack, one script is within a factor 141 of the fastest legal one; up to 200 cards within 94.  Only
numbers here, from `dev/human_shuffle_planner/hands_numbers.py`; the argument is in `EvenRate.lean` and `ManyHandsFactor.lean`.
-/

namespace Shufflemath.HumanTime.HandOfFifty

/-- Hands that `N` cards need. -/
def hands (N : ℕ) : ℕ := (N - 1) / 50 + 1

/-- For 101, 102, ... cards: block, few cards, routes less one, hundredfold error of the table, `c` as `a / 10 ^ e`, cuts. -/
def numbers : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (10, 3, 6, 400, 327, 5, 4), (10, 3, 6, 400, 404, 5, 4), (10, 3, 7, 471, 477, 5, 4), (10, 3, 7, 500, 569, 5, 4),
  (11, 3, 5, 200, 140, 5, 4), (11, 3, 5, 269, 151, 5, 4), (11, 3, 5, 300, 174, 5, 4), (11, 3, 5, 300, 191, 5, 4),
  (11, 3, 6, 370, 214, 5, 4), (11, 3, 6, 400, 258, 5, 4), (11, 3, 6, 400, 295, 5, 4), (11, 3, 6, 471, 366, 5, 4),
  (11, 3, 6, 500, 431, 5, 4), (12, 3, 4, 200, 111, 5, 4), (12, 3, 5, 269, 126, 5, 5), (12, 3, 5, 300, 136, 5, 5),
  (12, 3, 5, 300, 157, 5, 5), (12, 3, 5, 370, 175, 5, 5), (12, 3, 6, 400, 197, 5, 5), (12, 3, 6, 400, 236, 5, 5),
  (12, 3, 6, 470, 273, 5, 5), (12, 3, 6, 500, 336, 5, 5), (13, 3, 4, 200, 949, 6, 5), (13, 3, 5, 269, 102, 5, 5),
  (13, 3, 5, 300, 115, 5, 5), (13, 3, 5, 300, 125, 5, 5), (13, 3, 5, 370, 145, 5, 5), (13, 3, 5, 400, 162, 5, 5),
  (13, 3, 5, 400, 183, 5, 6), (13, 3, 6, 470, 221, 5, 6), (13, 3, 6, 500, 255, 5, 6), (14, 3, 4, 200, 821, 6, 6),
  (14, 3, 5, 269, 872, 6, 6), (14, 3, 5, 300, 933, 6, 6), (14, 3, 5, 300, 106, 5, 6), (14, 3, 5, 369, 117, 5, 6),
  (14, 3, 5, 400, 136, 5, 6), (14, 3, 5, 400, 152, 5, 6), (14, 3, 6, 470, 173, 5, 6), (14, 3, 6, 500, 208, 5, 6),
  (15, 3, 4, 200, 685, 6, 6), (15, 3, 5, 269, 759, 6, 7), (15, 3, 5, 300, 809, 6, 7), (15, 3, 5, 300, 869, 6, 7),
  (15, 3, 5, 369, 997, 6, 7), (15, 3, 5, 400, 110, 5, 7), (15, 3, 5, 400, 128, 5, 7), (15, 3, 5, 470, 145, 5, 7),
  (15, 3, 6, 500, 165, 5, 7), (16, 3, 4, 200, 605, 6, 7), (8, 7, 8, 622, 173, 5, 7), (9, 6, 5, 200, 312, 6, 7),
  (9, 6, 5, 277, 377, 6, 7), (9, 6, 5, 300, 424, 6, 8), (9, 5, 6, 324, 656, 5, 8), (9, 6, 5, 300, 591, 6, 8),
  (9, 6, 6, 377, 699, 6, 8), (9, 6, 6, 400, 897, 6, 8), (9, 6, 6, 424, 108, 5, 8), (9, 6, 6, 400, 140, 5, 8),
  (9, 6, 6, 478, 175, 5, 8), (9, 6, 6, 500, 219, 5, 8), (9, 6, 7, 523, 297, 5, 8), (9, 6, 6, 500, 378, 5, 8),
  (9, 6, 7, 579, 529, 5, 8), (9, 6, 7, 600, 696, 5, 8), (9, 7, 7, 622, 770, 6, 9), (10, 6, 5, 200, 237, 6, 9),
  (10, 6, 5, 277, 263, 6, 9), (10, 6, 5, 300, 314, 6, 9), (10, 6, 5, 324, 352, 6, 9), (10, 6, 5, 300, 397, 6, 9),
  (10, 6, 6, 377, 497, 6, 9), (10, 6, 6, 400, 584, 6, 9), (10, 6, 6, 424, 739, 6, 9), (10, 6, 6, 400, 879, 6, 9),
  (10, 6, 6, 478, 108, 5, 9), (10, 6, 6, 500, 143, 5, 10), (10, 6, 6, 523, 177, 5, 10), (10, 6, 6, 500, 236, 5, 10),
  (10, 6, 7, 578, 302, 5, 10), (10, 6, 7, 600, 390, 5, 10), (10, 6, 7, 623, 539, 5, 10), (11, 6, 4, 200, 173, 6, 10),
  (11, 6, 5, 277, 203, 6, 10), (11, 6, 5, 300, 225, 6, 10), (11, 6, 5, 324, 250, 6, 10), (11, 6, 5, 300, 298, 6, 10),
  (11, 6, 5, 377, 344, 6, 10), (11, 6, 5, 400, 426, 6, 11), (11, 6, 6, 424, 498, 6, 11), (11, 6, 5, 400, 585, 6, 11),
  (11, 6, 6, 478, 752, 6, 11), (11, 6, 6, 500, 915, 6, 11), (11, 6, 6, 523, 119, 5, 11), (11, 6, 6, 500, 147, 5, 11),
  (11, 6, 6, 578, 185, 5, 11), (11, 6, 6, 600, 249, 5, 11), (11, 6, 7, 623, 317, 5, 11), (12, 6, 4, 200, 139, 6, 11),
  (7, 11, 9, 583, 774, 6, 12), (7, 11, 9, 600, 115, 5, 12), (7, 11, 9, 618, 170, 5, 12), (7, 11, 9, 635, 254, 5, 12),
  (7, 11, 9, 600, 380, 5, 12), (7, 11, 10, 683, 588, 5, 12), (7, 11, 11, 700, 915, 5, 12), (7, 11, 12, 718, 143, 4, 12),
  (7, 11, 13, 735, 225, 4, 12), (8, 9, 6, 200, 111, 5, 12), (8, 10, 6, 281, 102, 6, 12), (8, 10, 6, 300, 123, 6, 12),
  (8, 10, 6, 320, 148, 6, 13), (8, 10, 6, 339, 180, 6, 13), (8, 10, 6, 300, 219, 6, 13), (8, 10, 7, 382, 280, 6, 13),
  (8, 10, 7, 400, 359, 6, 13), (8, 10, 7, 419, 463, 6, 13), (8, 10, 7, 438, 599, 6, 13), (8, 11, 6, 400, 446, 7, 13),
  (8, 10, 7, 482, 106, 5, 13), (8, 10, 7, 500, 144, 5, 13), (8, 11, 7, 519, 111, 6, 13), (8, 11, 7, 537, 152, 6, 14),
  (8, 11, 7, 500, 208, 6, 14), (8, 11, 7, 583, 296, 6, 14), (8, 11, 7, 600, 423, 6, 14), (8, 11, 8, 618, 608, 6, 14),
  (8, 11, 8, 636, 876, 6, 14), (8, 11, 8, 600, 127, 5, 14), (8, 11, 8, 683, 190, 5, 14), (8, 11, 9, 700, 285, 5, 14),
  (8, 11, 9, 718, 429, 5, 14), (8, 11, 10, 735, 650, 5, 15), (9, 10, 5, 200, 597, 7, 15), (9, 10, 5, 281, 703, 7, 15),
  (9, 10, 6, 300, 831, 7, 15), (9, 10, 6, 320, 986, 7, 15), (9, 10, 6, 339, 118, 6, 15), (9, 10, 5, 300, 141, 6, 15),
  (9, 10, 6, 382, 177, 6, 15), (9, 10, 6, 400, 222, 6, 15), (9, 10, 6, 419, 280, 6, 15), (9, 10, 6, 438, 354, 6, 15),
  (9, 10, 6, 400, 451, 6, 16), (9, 10, 6, 482, 595, 6, 16), (9, 11, 6, 500, 400, 7, 16), (9, 11, 6, 519, 531, 7, 16),
  (9, 11, 6, 537, 708, 7, 16), (9, 11, 6, 500, 947, 7, 16)]

/-- One row does for `N` cards, with a factor of at most `F`. -/
def Good (F N : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Prop
  | (q, K, R, g, a, e, s) => 0 < q ∧ hands N * q + 2 ≤ N / hands N ∧ N ≤ hands N * 50 ∧ 0 < s ∧ FewerCuts N 50 7 s ∧
      handsFactor N 50 (hands N) 10 R s ≤ F ∧
      Rated N (hands N) q (beyond N (hands N) q) (N / hands N) K R (g / 100) (a / 10 ^ e) (1 / 2 ^ 11)

instance (F N : ℕ) : ∀ x, Decidable (Good F N x)
  | (_, _, _, _, _, _, _) => inferInstanceAs (Decidable (_ ∧ _))

/-- One script within a factor `F` of the fastest. -/
def Within (F N : ℕ) : Prop :=
  ∃ (t : ℕ) (as : Script (Fin (t + 1))), as.Plays 50 N 0 0 ∧ as.tv N 0 0 ≤ 1 / 2 ^ 10 ∧
    ∀ ρ x y c : ℚ, 0 ≤ ρ → 0 ≤ c → c ≤ x + y →
      ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays 50 N r r' → bs.tv N r r' ≤ 1 / 2 ^ 7 →
        as.time (constant ρ x y c) N 0 ≤ F * bs.time (constant ρ x y c) N r

variable {F N : ℕ}

lemma time_nonneg {ι : Type} [LinearOrder ι] [Fintype ι] {bs : Script ι} {r r' : ι} (play : bs.Plays 50 N r r') (hN : 0 < N)
    {ρ x y c : ℚ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (hcx : c ≤ x + y) : 0 ≤ bs.time (constant ρ x y c) N r :=
  play.time_constant_ge hN hc (add_nonneg (mul_nonneg hρ (Nat.cast_nonneg _)) (mul_nonneg (hc.trans hcx) (Nat.cast_nonneg _)))

lemma Good.within : ∀ {x}, Good F N x → 51 ≤ N → Within F N
  | (q, K, R, g, a, e, s), ⟨q0, two, cap, s0, few, le, rated⟩, hN => by
    obtain ⟨t, as, h1, h2, h3⟩ := hands_factor (l := 7) (by unfold hands; omega) (by omega) cap q0 two (by norm_num) rated s0 few
    refine ⟨t, as, h1, h2, fun ρ x y c hρ hc hcx ι _ _ bs r r' play hε => (h3 ρ x y c hρ hc hcx ι bs r r' play hε).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (time_nonneg play (by omega) hρ hc hcx)

/-! ### The checks -/

lemma three : ∀ i < 50, Good 94 (101 + i) (numbers.getD i default) := by decide +kernel
lemma four : ∀ i < 50, Good 94 (151 + i) (numbers.getD (50 + i) default) := by decide +kernel
lemma five : ∀ i < 25, Good 141 (201 + i) (numbers.getD (100 + i) default) := by decide +kernel
lemma five' : ∀ i < 25, Good 141 (226 + i) (numbers.getD (125 + i) default) := by decide +kernel
lemma two : ∀ i < 50, twoFactor (51 + i) 50 10 ≤ 94 := by decide +kernel

lemma within_two (h : 51 ≤ N) (h' : N ≤ 100) : Within 94 N := by
  have small : 1 / (N : ℝ) + 1 / 2 ^ 7 < 1 := by
    have : 1 / (N : ℝ) ≤ 1 / 51 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    norm_num at this ⊢; linarith
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨t, as, h1, h2, h3⟩ := two_hands_factor (k := 10) (N := 51 + i) (cap := 50) (by omega) (by omega) (by omega) small
  refine ⟨t, as, h1, h2, fun ρ x y c hρ hc hcx ι _ _ bs r r' play hε => (h3 ρ x y c hρ hc hcx ι bs r r' play hε).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast two i (by omega)) (time_nonneg play (by omega) hρ hc hcx)

lemma within_200 (h : 51 ≤ N) (h' : N ≤ 200) : Within 94 N := by
  rcases Nat.lt_or_ge 100 N with a | a
  · rcases Nat.lt_or_ge 150 N with b | b
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le b; exact (four i (by omega)).within h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le a; exact (three i (by omega)).within h
  · exact within_two h a

lemma within_250 (h : 200 < N) (h' : N ≤ 250) : Within 141 N := by
  rcases Nat.lt_or_ge 225 N with b | b
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le b; exact (five' i (by omega)).within (by omega)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h; exact (five i (by omega)).within (by omega)

/-- **A hand of 50, every deck from 51 to 250 cards.**  For every threshold between 1/1024 and 1/128 one script is, at all constant
prices at which carrying a packet costs no more than a cut and a stack, within a factor 141 of the fastest legal script, and within
94 up to 200 cards. -/
theorem hand_of_fifty (h : 51 ≤ N) (h' : N ≤ 250) {ε : ℝ} (lo : 1 / 1024 ≤ ε) (hi : ε ≤ 1 / 128) :
    ∃ (t : ℕ) (as : Script (Fin (t + 1))), as.Plays 50 N 0 0 ∧ as.tv N 0 0 ≤ ε ∧
      ∀ ρ x y c : ℚ, 0 ≤ ρ → 0 ≤ c → c ≤ x + y →
        ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays 50 N r r' → bs.tv N r r' ≤ ε →
          as.time (constant ρ x y c) N 0 ≤ (if N ≤ 200 then 94 else 141 : ℕ) * bs.time (constant ρ x y c) N r := by
  have all : Within (if N ≤ 200 then 94 else 141) N := by
    split_ifs with a
    · exact within_200 h a
    · exact within_250 (by omega) h'
  obtain ⟨t, as, h1, h2, h3⟩ := all
  exact ⟨t, as, h1, h2.trans (by norm_num at lo ⊢; exact lo), fun ρ x y c hρ hc hcx ι _ _ bs r r' play hε =>
    h3 ρ x y c hρ hc hcx ι bs r r' play (hε.trans (by norm_num at hi ⊢; exact hi))⟩

/-- Six hands: 300 cards within 70. -/
theorem three_hundred : Within 70 300 := Good.within (x := (8, 14, 7, 200, 608, 7, 21)) (by decide +kernel) (by norm_num)

/-- Four and five full hands: 200 cards within 34, 250 cards within 54. -/
theorem full_hands : Within 34 200 ∧ Within 54 250 :=
  ⟨Good.within (x := (12, 6, 4, 200, 139, 6, 11)) (by decide +kernel) (by norm_num), Good.within (x := (9, 11, 6, 500, 947, 7, 16)) (by decide +kernel) (by norm_num)⟩

end Shufflemath.HumanTime.HandOfFifty
