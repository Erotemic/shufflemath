module

public import Shufflemath.HumanTime.HandNumbers

@[expose] public section

/-!
# Checks for `HandOfFifty.lean`: 501 to 625 cards

In files of their own, so that they are built at the same time as the table of dimensions.
-/

namespace Shufflemath.HumanTime.HandOfFifty

lemma check501 : ∀ i < 25, Good 313 (501 + i) (from501.getD i default) := by decide +kernel
lemma check526 : ∀ i < 25, Good 313 (526 + i) (from501.getD (25 + i) default) := by decide +kernel
lemma check551 : ∀ i < 25, Good 313 (551 + i) (from551.getD i default) := by decide +kernel
lemma check576 : ∀ i < 25, Good 313 (576 + i) (from551.getD (25 + i) default) := by decide +kernel
lemma check601 : ∀ i < 25, Good 313 (601 + i) (from601.getD i default) := by decide +kernel

end Shufflemath.HumanTime.HandOfFifty
