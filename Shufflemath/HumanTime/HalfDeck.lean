module

public import Shufflemath.HumanTime.SharpSwaps
public import Shufflemath.HumanTime.UpperBound

@[expose] public section

/-!
# Half a deck at a time, 51 to 100 cards

Split the deck in halves (the top one takes the odd card).  Riffle each half 7 times, swap half of each, riffle each 11 times, swap again, riffle
each 7 times, and put them together: the deck is within 1/10 of uniform (`half_deck_tenth`).  With 7, 9 and 6 riffles it is within 1/3
(`half_deck_third`).
-/

namespace Shufflemath.HumanTime

open FiniteDeck

/-- Riffle both halves `a` times, swap half of each, `b` times, swap, `c` times. -/
def halfDeck (N a b c : ℕ) : Script (Fin 4) := twoPiles ((N + 1) / 2) ((N + 1) / 2 / 2) (a, a) [(b, b), (c, c)]

/-- The routine is legal, and takes these passes, cuts, stacks and carries. -/
def Fine (a b c : ℕ) (t : ℕ × ℕ × ℕ × ℕ) (N : ℕ) : Prop :=
  (halfDeck N a b c).Plays 50 N 0 0 ∧ (halfDeck N a b c).total Action.tally (newView N 0) = t

lemma fine_tenth : ∀ N ≤ 100, 51 ≤ N → Fine 7 11 7 (50, 5, 5, 2) N := by
  have h : ∀ N ≤ 100, 51 ≤ N → (halfDeck N 7 11 7).Legal 50 (newView N 0) ∧
      (∀ i ≠ 0, (halfDeck N 7 11 7).view (newView N 0) i = []) ∧ (halfDeck N 7 11 7).total Action.tally (newView N 0) = (50, 5, 5, 2) := by
    decide +kernel
  exact fun N h1 h2 => ⟨⟨(h N h1 h2).1, (h N h1 h2).2.1⟩, (h N h1 h2).2.2⟩

lemma fine_third : ∀ N ≤ 100, 51 ≤ N → Fine 7 9 6 (44, 5, 5, 2) N := by
  have h : ∀ N ≤ 100, 51 ≤ N → (halfDeck N 7 9 6).Legal 50 (newView N 0) ∧
      (∀ i ≠ 0, (halfDeck N 7 9 6).view (newView N 0) i = []) ∧ (halfDeck N 7 9 6).total Action.tally (newView N 0) = (44, 5, 5, 2) := by
    decide +kernel
  exact fun N h1 h2 => ⟨⟨(h N h1 h2).1, (h N h1 h2).2.1⟩, (h N h1 h2).2.2⟩

/-- `z` bounds the second-order part of `a` riffles of `lo` to `hi` cards. -/
def SecondBelow (a lo hi : ℕ) (z : ℚ) : Prop := ∀ s ≤ hi, lo ≤ s → meanSq s (2 ^ a) (secondOrder s (2 ^ a)) ≤ z ^ 2

instance (a lo hi : ℕ) (z : ℚ) : Decidable (SecondBelow a lo hi z) := inferInstanceAs (Decidable (∀ _ ≤ _, _))

/-- What decks of `lo` to `hi` cards need if they begin with `a` riffles and end with `c`: `z` for the first ones, `l` for the exchange, `y` for both ends. -/
def Range (a lo hi c : ℕ) (z l y : ℚ) : Prop := 4 ≤ lo ∧ ∀ N ≤ hi, lo ≤ N →
  EndNumbers N ((N + 1) / 2) ((N + 1) / 2 / 2) a c (7212 / 10000) z l y ∧
  (∀ t ∈ [((N + 1) / 2, (N + 1) / 2 - (N + 1) / 2 / 2), (N - (N + 1) / 2, (N + 1) / 2 / 2)],
    2 ≤ t.1 ∧ t.2 ≤ t.1 ∧ (2 * t.2 * (t.1 - t.2) / (t.1 * (t.1 - 1)) : ℚ) ≤ (7212 / 10000) ^ 2)

instance (a lo hi c : ℕ) (z l y : ℚ) : Decidable (Range a lo hi c z l y) := inferInstanceAs (Decidable (_ ∧ ∀ _ ≤ _, _))

theorem halfDeck_near {a lo hi N b c : ℕ} {z l y t ε : ℚ} (hN : lo ≤ N ∧ N ≤ hi) (second : SecondBelow a (lo / 2) ((hi + 1) / 2) z) (range : Range a lo hi c z l y)
    (mid : rifflePassTV ((hi + 1) / 2) b ≤ t) (sum : 2 * t + y ≤ ε) (h : (halfDeck N a b c).Plays 50 N 0 0) : (halfDeck N a b c).tv N 0 0 ≤ ε := by
  obtain ⟨h4, range⟩ := range
  obtain ⟨ends, cuts⟩ := range N hN.2 hN.1
  have p₀ := cuts _ (.head _)
  have p₁ := cuts _ (.tail _ (.head _))
  have m₀ := (rifflePassTV_mono (by omega : 0 < (N + 1) / 2) (by omega : (N + 1) / 2 ≤ (hi + 1) / 2) b).trans mid
  have m₁ := (rifflePassTV_mono (by omega : 0 < N - (N + 1) / 2) (by omega : N - (N + 1) / 2 ≤ (hi + 1) / 2) b).trans mid
  refine (two_swaps_near (b := (b, b)) ends ⟨p₀.1, p₀.2.1, p₀.2.2, second _ (by omega) (by omega)⟩ ⟨p₁.1, p₁.2.1, p₁.2.2, second _ (by omega) (by omega)⟩
    (add_le_add m₀ m₁) h).trans (Rat.cast_le.mpr ?_)
  linarith

macro "riffle_numbers" : tactic => `(tactic| (
  simp only [SecondBelow, meanSq, secondOrder, rifflePassTV, localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel))

lemma second_32 : SecondBelow 7 25 32 (1194 / 10000) := by riffle_numbers
lemma second_40 : SecondBelow 7 32 40 (2393 / 10000) := by riffle_numbers
lemma second_46 : SecondBelow 7 40 46 (3742 / 10000) := by riffle_numbers
lemma second_48 : SecondBelow 7 46 48 (4299 / 10000) := by riffle_numbers
lemma second_50 : SecondBelow 7 48 50 (4919 / 10000) := by riffle_numbers

lemma range_64 : Range 7 51 64 7 (1194 / 10000) (20376 / 10 ^ 7) (565 / 10000) := by decide +kernel
lemma range_80 : Range 7 65 80 7 (2393 / 10000) (11792 / 10 ^ 7) (5452 / 100000) := by decide +kernel
lemma range_92 : Range 7 81 92 7 (3742 / 10000) (72663 / 10 ^ 8) (5602 / 100000) := by decide +kernel
lemma range_96 : Range 7 93 96 7 (4299 / 10000) (5387 / 10 ^ 7) (5595 / 100000) := by decide +kernel
lemma range_100 : Range 7 97 100 7 (4919 / 10000) (49205 / 10 ^ 8) (5924 / 100000) := by decide +kernel

/-- The loose threshold needs less care. -/
lemma second_loose : SecondBelow 7 25 50 (4919 / 10000) := fun s h1 h2 => by
  have grow : ∀ {z : ℚ}, 0 ≤ z → z ≤ 4919 / 10000 → z ^ 2 ≤ (4919 / 10000) ^ 2 := fun a b => pow_le_pow_left₀ a b 2
  rcases (by omega : s ≤ 32 ∨ 32 ≤ s ∧ s ≤ 40 ∨ 40 ≤ s ∧ s ≤ 46 ∨ 46 ≤ s ∧ s ≤ 48 ∨ 48 ≤ s) with c | c | c | c | c
  · exact (second_32 s c h2).trans (grow (by norm_num) (by norm_num))
  · exact (second_40 s c.2 c.1).trans (grow (by norm_num) (by norm_num))
  · exact (second_46 s c.2 c.1).trans (grow (by norm_num) (by norm_num))
  · exact (second_48 s c.2 c.1).trans (grow (by norm_num) (by norm_num))
  · exact second_50 s h1 c

lemma loose_80 : Range 7 51 80 6 (2393 / 10000) (20376 / 10 ^ 7) (1277 / 10000) := by decide +kernel
lemma loose_100 : Range 7 81 100 6 (4919 / 10000) (72663 / 10 ^ 8) (1621 / 10000) := by decide +kernel

lemma middle_11 : rifflePassTV 46 11 ≤ 17940 / 10 ^ 6 ∧ rifflePassTV 48 11 ≤ 19104 / 10 ^ 6 ∧ rifflePassTV 50 11 ≤ 20292 / 10 ^ 6 := by riffle_numbers
lemma middle_9 : rifflePassTV 50 9 ≤ 8068 / 10 ^ 5 := by riffle_numbers

/-- **7, 11 and 7 riffles of each half, with two swaps: within 1/10, for every deck of 51 to 100 cards.** -/
theorem half_deck_tenth {N : ℕ} (hN : 51 ≤ N ∧ N ≤ 100) : (halfDeck N 7 11 7).Reaches 50 N (1 / 10) (50, 5, 5, 2) := by
  obtain ⟨h, t⟩ := fine_tenth N hN.2 hN.1
  have small : ∀ s ≤ 46, 0 < s → rifflePassTV s 11 ≤ 17940 / 10 ^ 6 := fun s hs s0 => (rifflePassTV_mono s0 hs 11).trans middle_11.1
  refine ⟨h, ?_, t⟩
  rcases (by omega : N ≤ 64 ∨ 65 ≤ N ∧ N ≤ 80 ∨ 81 ≤ N ∧ N ≤ 92 ∨ 93 ≤ N ∧ N ≤ 96 ∨ 97 ≤ N) with c | c | c | c | c
  · exact halfDeck_near ⟨hN.1, c⟩ second_32 range_64 (small _ (by norm_num) (by norm_num)) (by norm_num) h
  · exact halfDeck_near c second_40 range_80 (small _ (by norm_num) (by norm_num)) (by norm_num) h
  · exact halfDeck_near c second_46 range_92 (small _ (by norm_num) (by norm_num)) (by norm_num) h
  · exact halfDeck_near c second_48 range_96 middle_11.2.1 (by norm_num) h
  · exact halfDeck_near ⟨c, hN.2⟩ second_50 range_100 middle_11.2.2 (by norm_num) h

/-- **7, 9 and 6 riffles of each half, with two swaps: within 1/3, for every deck of 51 to 100 cards.** -/
theorem half_deck_third {N : ℕ} (hN : 51 ≤ N ∧ N ≤ 100) : (halfDeck N 7 9 6).Reaches 50 N (1 / 3) (44, 5, 5, 2) := by
  obtain ⟨h, t⟩ := fine_third N hN.2 hN.1
  have small : ∀ s ≤ 50, 0 < s → rifflePassTV s 9 ≤ 8068 / 10 ^ 5 := fun s hs s0 => (rifflePassTV_mono s0 hs 9).trans middle_9
  refine ⟨h, ?_, t⟩
  rcases le_or_gt N 80 with c | c
  · refine halfDeck_near (z := 2393 / 10000) ⟨hN.1, c⟩ (fun s h1 h2 => ?_) loose_80 (small _ (by norm_num) (by norm_num)) (by norm_num) h
    rcases le_total s 32 with d | d
    · exact (second_32 s d h2).trans (by norm_num)
    · exact second_40 s h1 d
  · exact halfDeck_near ⟨c, hN.2⟩ (fun s h1 h2 => second_loose s h1 (by omega)) loose_100 (small _ (by norm_num) (by norm_num)) (by norm_num) h

/-! ### 99 and 100 cards, with what every shuffle needs -/

/-- **99 cards within 1/3.** -/
theorem ninety_nine_third : Between 99 (1 / 3) 53 149 2 :=
  Reaches.between ⟨_, _, staggered_third (N := 99) (by norm_num)⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_third_99 hc h hε

/-- **99 cards within 1/10.** -/
theorem ninety_nine_tenth : Between 99 (1 / 10) 53 167 2 :=
  Reaches.between ⟨_, _, staggered_tenth (N := 99) (by norm_num)⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_third_99 hc h (hε.trans (Rat.cast_le.mpr (by norm_num)))

/-- **100 cards within 1/3.** -/
theorem hundred_third : Between 100 (1 / 3) 53 149 2 :=
  Reaches.between ⟨_, _, staggered_third (N := 100) (by norm_num)⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_third_100 hc h hε

/-- **100 cards within 1/10.** -/
theorem hundred_tenth : Between 100 (1 / 10) 53 167 2 :=
  Reaches.between ⟨_, _, staggered_tenth (N := 100) (by norm_num)⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_third_100 hc h (hε.trans (Rat.cast_le.mpr (by norm_num)))

end Shufflemath.HumanTime
