module

public import Shufflemath.HumanTime.HalfDeck

@[expose] public section

/-!
# Smaller decks, half at a time: the first round can be shorter

With the cuts of `halfDeck`, 6 riffles instead of 7 are enough in the first round for up to 66 cards at 1/10 and up to 72 cards at 1/3.
So 7, 11, 7 and 7, 9, 6 are not the shortest routines of their kind for these decks.
-/

namespace Shufflemath.HumanTime

open FiniteDeck

lemma six_30 : SecondBelow 6 25 30 (4142 / 10000) := by riffle_numbers
lemma six_32 : SecondBelow 6 30 32 (5122 / 10000) := by riffle_numbers
lemma six_33 : SecondBelow 6 32 33 (5675 / 10000) := by riffle_numbers
lemma six_36 : SecondBelow 6 33 36 (7639 / 10000) := by riffle_numbers

lemma short_60 : Range 6 51 60 7 (4142 / 10000) (20376 / 10 ^ 7) (740 / 10000) := by decide +kernel
lemma short_63 : Range 6 61 63 7 (5122 / 10000) (13588 / 10 ^ 7) (730 / 10000) := by decide +kernel
lemma short_66 : Range 6 64 66 7 (5675 / 10000) (11792 / 10 ^ 7) (759 / 10000) := by decide +kernel
lemma hurry_66 : Range 6 51 66 6 (5675 / 10000) (20376 / 10 ^ 7) (1900 / 10000) := by decide +kernel
lemma hurry_72 : Range 6 67 72 6 (7639 / 10000) (11792 / 10 ^ 7) (2230 / 10000) := by decide +kernel

lemma middle_33 : rifflePassTV 33 11 ≤ 1056 / 10 ^ 5 := by riffle_numbers
lemma middle_36 : rifflePassTV 36 9 ≤ 5078 / 10 ^ 5 := by riffle_numbers

lemma fine_short : ∀ N ≤ 66, 51 ≤ N → (halfDeck N 6 11 7).Legal 50 (newView N 0) ∧
    (∀ i ≠ 0, (halfDeck N 6 11 7).view (newView N 0) i = []) ∧ (halfDeck N 6 11 7).total Action.tally (newView N 0) = (48, 5, 5, 2) := by decide +kernel

lemma fine_hurry : ∀ N ≤ 72, 51 ≤ N → (halfDeck N 6 9 6).Legal 50 (newView N 0) ∧
    (∀ i ≠ 0, (halfDeck N 6 9 6).view (newView N 0) i = []) ∧ (halfDeck N 6 9 6).total Action.tally (newView N 0) = (42, 5, 5, 2) := by decide +kernel

/-- **6, 11 and 7 riffles of each half, with two swaps: within 1/10, for every deck of 51 to 66 cards.** -/
theorem short_tenth {N : ℕ} (hN : 51 ≤ N ∧ N ≤ 66) : (halfDeck N 6 11 7).Reaches 50 N (1 / 10) (48, 5, 5, 2) := by
  obtain ⟨legal, one, t⟩ := fine_short N hN.2 hN.1
  have small : ∀ s ≤ 33, 0 < s → rifflePassTV s 11 ≤ 1056 / 10 ^ 5 := fun s hs s0 => (rifflePassTV_mono s0 hs 11).trans middle_33
  refine ⟨⟨legal, one⟩, ?_, t⟩
  rcases (by omega : N ≤ 60 ∨ 61 ≤ N ∧ N ≤ 63 ∨ 64 ≤ N) with c | c | c
  · exact halfDeck_near ⟨hN.1, c⟩ six_30 short_60 (small _ (by norm_num) (by norm_num)) (by norm_num) ⟨legal, one⟩
  · exact halfDeck_near c six_32 short_63 (small _ (by norm_num) (by norm_num)) (by norm_num) ⟨legal, one⟩
  · exact halfDeck_near ⟨c, hN.2⟩ six_33 short_66 (small _ (by norm_num) (by norm_num)) (by norm_num) ⟨legal, one⟩

/-- **6, 9 and 6 riffles: within 1/3, for every deck of 51 to 72 cards.** -/
theorem short_third {N : ℕ} (hN : 51 ≤ N ∧ N ≤ 72) : (halfDeck N 6 9 6).Reaches 50 N (1 / 3) (42, 5, 5, 2) := by
  obtain ⟨legal, one, t⟩ := fine_hurry N hN.2 hN.1
  have small : ∀ s ≤ 36, 0 < s → rifflePassTV s 9 ≤ 5078 / 10 ^ 5 := fun s hs s0 => (rifflePassTV_mono s0 hs 9).trans middle_36
  refine ⟨⟨legal, one⟩, ?_, t⟩
  rcases le_or_gt N 66 with c | c
  · refine halfDeck_near (z := 5675 / 10000) ⟨hN.1, c⟩ (fun s h1 h2 => ?_) hurry_66 (small _ (by norm_num) (by norm_num)) (by norm_num) ⟨legal, one⟩
    rcases (by omega : s ≤ 30 ∨ 30 ≤ s ∧ s ≤ 32 ∨ 32 ≤ s) with d | d | d
    · exact (six_30 s d h2).trans (by norm_num)
    · exact (six_32 s d.2 d.1).trans (by norm_num)
    · exact six_33 s h1 d
  · exact halfDeck_near ⟨c, hN.2⟩ six_36 hurry_72 (small _ (by norm_num) (by norm_num)) (by norm_num) ⟨legal, one⟩

end Shufflemath.HumanTime
