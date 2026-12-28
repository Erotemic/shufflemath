module

public import Shufflemath.HumanTime.AllPrices
public import Shufflemath.HumanTime.Catalogue

@[expose] public section

/-!
# The headline decks at all prices

The factors of the catalogue at the reference prices are smaller, but these hold at every constant price at which carrying a packet
costs no more than a cut and a stack, zero included.
-/

namespace Shufflemath.HumanTime.AllPrices

/-- 52 cards at 1 / 3. -/
theorem fifty_two_third : WithinFactor 50 52 (1 / 3 : ℚ) (1 / 3 : ℚ) (16 / 5) :=
  Reaches.within_counts ⟨_, _, by_degree_third_reached⟩ (by norm_num) (fun _ _ _ _ _ _ h hε => needs_52 h hε)
    (by norm_num) (by norm_num) (by norm_num)

/-- 52 cards at 1 / 10. -/
theorem fifty_two_tenth : WithinFactor 50 52 (1 / 10 : ℚ) (1 / 10 : ℚ) (4) :=
  Reaches.within_counts ⟨_, _, by_degree_tenth_reached⟩ (by norm_num) (fun _ _ _ _ _ _ h hε => needs_52 h (hε.trans (Rat.cast_le.mpr (by norm_num))))
    (by norm_num) (by norm_num) (by norm_num)

/-- 99 cards at 1 / 3. -/
theorem ninety_nine_third : WithinFactor 50 99 (1 / 3 : ℚ) (1 / 3 : ℚ) (43 / 11) :=
  Reaches.within_counts ⟨_, _, (staggered_third (N := 99) (by norm_num))⟩ (by norm_num) (fun _ _ _ _ _ _ h hε => needs_99 h hε)
    (by norm_num) (by norm_num) (by norm_num)

/-- 99 cards at 1 / 10. -/
theorem ninety_nine_tenth : WithinFactor 50 99 (1 / 10 : ℚ) (1 / 10 : ℚ) (49 / 11) :=
  Reaches.within_counts ⟨_, _, (staggered_tenth (N := 99) (by norm_num))⟩ (by norm_num) (fun _ _ _ _ _ _ h hε => needs_99 h (hε.trans (Rat.cast_le.mpr (by norm_num))))
    (by norm_num) (by norm_num) (by norm_num)

/-- 100 cards at 1 / 3. -/
theorem hundred_third : WithinFactor 50 100 (1 / 3 : ℚ) (1 / 3 : ℚ) (43 / 11) :=
  Reaches.within_counts ⟨_, _, (staggered_third (N := 100) (by norm_num))⟩ (by norm_num) (fun _ _ _ _ _ _ h hε => needs_100 h hε)
    (by norm_num) (by norm_num) (by norm_num)

/-- 100 cards at 1 / 10. -/
theorem hundred_tenth : WithinFactor 50 100 (1 / 10 : ℚ) (1 / 10 : ℚ) (49 / 11) :=
  Reaches.within_counts ⟨_, _, (staggered_tenth (N := 100) (by norm_num))⟩ (by norm_num) (fun _ _ _ _ _ _ h hε => needs_100 h (hε.trans (Rat.cast_le.mpr (by norm_num))))
    (by norm_num) (by norm_num) (by norm_num)

/-- 200 cards at 1 / 3. -/
theorem two_hundred_third : WithinFactor 50 200 (1 / 3 : ℚ) (1 / 3 : ℚ) (108 / 25) :=
  Reaches.within_counts ⟨_, _, FourPiles.third_reached⟩ (by norm_num) (fun _ _ _ _ _ _ h hε => needs_third_200 h hε)
    (by norm_num) (by norm_num) (by norm_num)

/-- 200 cards at 1 / 10. -/
theorem two_hundred_tenth : WithinFactor 50 200 (1 / 10 : ℚ) (1 / 10 : ℚ) (127 / 25) :=
  Reaches.within_counts ⟨_, _, FourPiles.tenth_reached⟩ (by norm_num) (fun _ _ _ _ _ _ h hε => needs_tenth_200 h hε)
    (by norm_num) (by norm_num) (by norm_num)

/-- 500 cards at 1 / 3. -/
theorem five_hundred_third : WithinFactor 50 500 (1 / 3 : ℚ) (1 / 3 : ℚ) (367 / 44) :=
  Reaches.within_counts ⟨_, _, FiveHundred.third_reached⟩ (by norm_num) (fun _ _ _ _ _ _ h hε => needs_third_500 h hε)
    (by norm_num) (by norm_num) (by norm_num)

/-- 500 cards at 1 / 10. -/
theorem five_hundred_tenth : WithinFactor 50 500 (1 / 10 : ℚ) (1 / 10 : ℚ) (367 / 44) :=
  Reaches.within_counts ⟨_, _, FiveHundred.tenth_reached⟩ (by norm_num) (fun _ _ _ _ _ _ h hε => needs_tenth_500 h hε)
    (by norm_num) (by norm_num) (by norm_num)

/-- 1000 cards at 1 / 3. -/
theorem thousand_third : WithinFactor 50 1000 (1 / 3 : ℚ) (1 / 3 : ℚ) (1414 / 171) :=
  Reaches.within_counts ⟨_, _, Thousand.third_reached⟩ (by norm_num) (fun _ _ _ _ _ _ h hε => needs_third_1000 h hε)
    (by norm_num) (by norm_num) (by norm_num)

/-- 1000 cards at 1 / 10. -/
theorem thousand_tenth : WithinFactor 50 1000 (1 / 10 : ℚ) (1 / 10 : ℚ) (1580 / 171) :=
  Reaches.within_counts ⟨_, _, Thousand.tenth_reached⟩ (by norm_num) (fun _ _ _ _ _ _ h hε => needs_tenth_1000 h hε)
    (by norm_num) (by norm_num) (by norm_num)

/-- 52 cards at 1 / 100. -/
theorem fifty_two : WithinFactor 50 52 (1 / 100 : ℚ) (1 / 100 : ℚ) (11 / 2) :=
  Reaches.within ⟨_, _, by_degree_hundredth_reached⟩ (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ _ _ h hε => (counts_52 h hε).1)
    (by norm_num) (by decide +kernel) (by norm_num)

/-- 52 cards at 1 / 1000. -/
theorem fifty_two' : WithinFactor 50 52 (1 / 1000 : ℚ) (1 / 1000 : ℚ) (67 / 10) :=
  Reaches.within ⟨_, _, by_degree_thousandth_reached⟩ (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ _ _ h hε => (counts_52 h (hε.trans (Rat.cast_le.mpr (by norm_num)))).1)
    (by norm_num) (by decide +kernel) (by norm_num)

/-- 99 cards at 1 / 100. -/
theorem ninety_nine : WithinFactor 50 99 (1 / 100 : ℚ) (1 / 100 : ℚ) (15 / 2) :=
  Reaches.within ⟨_, _, ninety_nine_hundredth_reached⟩ (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ _ _ h hε => (counts_99' h hε).1)
    (by norm_num) (by decide +kernel) (by norm_num)

/-- 100 cards at 1 / 100. -/
theorem hundred : WithinFactor 50 100 (1 / 100 : ℚ) (1 / 100 : ℚ) (15 / 2) :=
  Reaches.within ⟨_, _, hundred_hundredth_reached⟩ (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ _ _ h hε => (counts_100' h hε).1)
    (by norm_num) (by decide +kernel) (by norm_num)

/-- 200 cards at 1 / 100. -/
theorem two_hundred : WithinFactor 50 200 (1 / 100 : ℚ) (1 / 100 : ℚ) (15 / 2) :=
  Reaches.within ⟨_, _, FourPiles.hundredth_reached⟩ (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ _ _ h hε => (counts_200' h hε).1)
    (by norm_num) (by decide +kernel) (by norm_num)

/-- 500 cards at 1 / 100. -/
theorem five_hundred : WithinFactor 50 500 (1 / 100 : ℚ) (1 / 100 : ℚ) (13) :=
  Reaches.within ⟨_, _, FiveHundred.hundredth_reached⟩ (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ _ _ h hε => (counts_500' h hε).1)
    (by norm_num) (by decide +kernel) (by norm_num)

/-- 1000 cards at 1 / 100. -/
theorem thousand : WithinFactor 50 1000 (1 / 100 : ℚ) (1 / 100 : ℚ) (12) :=
  Reaches.within ⟨_, _, Thousand.hundredth_reached⟩ (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ _ _ h hε => (needs_1000' h hε).2)
    (by norm_num) (by decide +kernel) (by norm_num)

/-- 99 cards at 1 / 1000. -/
theorem ninety_nine' : WithinFactor 50 99 (1 / 1000 : ℚ) (1 / 1000 : ℚ) (10) :=
  Reaches.within ⟨_, _, ninety_nine_thousandth_reached⟩ (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ _ _ h hε => (counts_99 h hε).1)
    (by norm_num) (by decide +kernel) (by norm_num)

/-- 100 cards at 1 / 1000. -/
theorem hundred' : WithinFactor 50 100 (1 / 1000 : ℚ) (1 / 1000 : ℚ) (10) :=
  Reaches.within ⟨_, _, hundred_thousandth_reached⟩ (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ _ _ h hε => (counts_100 h hε).1)
    (by norm_num) (by decide +kernel) (by norm_num)

/-- 200 cards at 1 / 1000. -/
theorem two_hundred' : WithinFactor 50 200 (1 / 1000 : ℚ) (1 / 1000 : ℚ) (53 / 5) :=
  Reaches.within ⟨_, _, FourPiles.thousandth_reached⟩ (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ _ _ h hε => (counts_200 h hε).1)
    (by norm_num) (by decide +kernel) (by norm_num)

/-- 500 cards at 1 / 1000. -/
theorem five_hundred' : WithinFactor 50 500 (1 / 1000 : ℚ) (1 / 1000 : ℚ) (17) :=
  Reaches.within ⟨_, _, FiveHundred.thousandth_reached⟩ (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ _ _ h hε => (counts_500 h hε).1)
    (by norm_num) (by decide +kernel) (by norm_num)

/-- 1000 cards at 1 / 1000. -/
theorem thousand' : WithinFactor 50 1000 (1 / 1000 : ℚ) (1 / 1000 : ℚ) (16) :=
  Reaches.within ⟨_, _, Thousand.thousandth_reached⟩ (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ _ _ h hε => (counts_1000 h hε).1)
    (by norm_num) (by decide +kernel) (by norm_num)

end Shufflemath.HumanTime.AllPrices
