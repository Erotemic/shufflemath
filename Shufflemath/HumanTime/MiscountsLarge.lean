module

public import Shufflemath.HumanTime.Miscounts

@[expose] public section

/-! # Miscounts, in numbers: decks of 78 to 100 cards -/

namespace Shufflemath.HumanTime

open Finset FiniteDeck

lemma off_84 : AllOk 2 78 84 (2700 / 10000) := by decide +kernel
lemma off_92 : AllOk 2 85 92 (2700 / 10000) := by decide +kernel
lemma off_100 : AllOk 2 93 100 (2700 / 10000) := by decide +kernel

end Shufflemath.HumanTime
