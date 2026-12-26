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
