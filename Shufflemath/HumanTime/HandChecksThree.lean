module

public import Shufflemath.HumanTime.HandNumbers

@[expose] public section

/-!
# Checks for `HandOfFifty.lean`: 626 to 750 cards

In files of their own, so that they are built at the same time as the table of dimensions.
-/

namespace Shufflemath.HumanTime.HandOfFifty

lemma check626 : ∀ i < 25, Good 313 (626 + i) (from601.getD (25 + i) default) := by decide +kernel
lemma check651 : ∀ i < 25, Good 313 (651 + i) (from651.getD i default) := by decide +kernel
lemma check676 : ∀ i < 25, Good 313 (676 + i) (from651.getD (25 + i) default) := by decide +kernel
lemma check701 : ∀ i < 25, Good 313 (701 + i) (from701.getD i default) := by decide +kernel
lemma check726 : ∀ i < 25, Good 313 (726 + i) (from701.getD (25 + i) default) := by decide +kernel

end Shufflemath.HumanTime.HandOfFifty
