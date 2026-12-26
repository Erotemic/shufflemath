module

public import Shufflemath.HumanTime.HandNumbers

@[expose] public section

/-!
# Checks for `HandOfFifty.lean`: 876 to 1000 cards

In files of their own, so that they are built at the same time as the table of dimensions.
-/

namespace Shufflemath.HumanTime.HandOfFifty

lemma check876 : ∀ i < 25, Good 420 (876 + i) (from851.getD (25 + i) default) := by decide +kernel
lemma check901 : ∀ i < 25, Good 420 (901 + i) (from901.getD i default) := by decide +kernel
lemma check926 : ∀ i < 25, Good 420 (926 + i) (from901.getD (25 + i) default) := by decide +kernel
lemma check951 : ∀ i < 25, Good 420 (951 + i) (from951.getD i default) := by decide +kernel
lemma check976 : ∀ i < 25, Good 420 (976 + i) (from951.getD (25 + i) default) := by decide +kernel

end Shufflemath.HumanTime.HandOfFifty
