module

public import Shufflemath.HumanTime.HandNumbers

@[expose] public section

/-!
# The slower half of the checks for `HandOfFifty.lean`

In a file of their own, so that they are built at the same time as the table of dimensions.
-/

namespace Shufflemath.HumanTime.HandOfFifty

lemma check351 : ∀ i < 25, Good 117 (351 + i) (from351.getD i default) := by decide +kernel
lemma check376 : ∀ i < 25, Good 117 (376 + i) (from351.getD (25 + i) default) := by decide +kernel
lemma check401 : ∀ i < 25, Good 271 (401 + i) (from401.getD i default) := by decide +kernel
lemma check426 : ∀ i < 25, Good 271 (426 + i) (from401.getD (25 + i) default) := by decide +kernel
lemma check451 : ∀ i < 25, Good 271 (451 + i) (from451.getD i default) := by decide +kernel
lemma check476 : ∀ i < 25, Good 271 (476 + i) (from451.getD (25 + i) default) := by decide +kernel

end Shufflemath.HumanTime.HandOfFifty
