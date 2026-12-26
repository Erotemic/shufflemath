module

public import Shufflemath.HumanTime.HandNumbers

@[expose] public section

/-!
# Checks for `HandOfFifty.lean`: 751 to 875 cards

In files of their own, so that they are built at the same time as the table of dimensions.
-/

namespace Shufflemath.HumanTime.HandOfFifty

lemma check751 : ∀ i < 25, Good 218 (751 + i) (from751.getD i default) := by decide +kernel
lemma check776 : ∀ i < 25, Good 218 (776 + i) (from751.getD (25 + i) default) := by decide +kernel
lemma check801 : ∀ i < 25, Good 420 (801 + i) (from801.getD i default) := by decide +kernel
lemma check826 : ∀ i < 25, Good 420 (826 + i) (from801.getD (25 + i) default) := by decide +kernel
lemma check851 : ∀ i < 25, Good 420 (851 + i) (from851.getD i default) := by decide +kernel

end Shufflemath.HumanTime.HandOfFifty
