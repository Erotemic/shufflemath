module

public import Shufflemath.HumanTime.Miscounts

@[expose] public section

/-! # Miscounts, in numbers: decks of 51 to 77 cards -/

namespace Shufflemath.HumanTime

open Finset FiniteDeck

lemma off_56 : AllOk 2 51 56 (3111 / 10000) := by decide +kernel
lemma off_63 : AllOk 2 57 63 (2883 / 10000) := by decide +kernel
lemma off_70 : AllOk 2 64 70 (2883 / 10000) := by decide +kernel
lemma off_77 : AllOk 2 71 77 (2700 / 10000) := by decide +kernel
lemma one_off_62 : AllOk 1 51 62 (1380 / 10000) := by decide +kernel
lemma one_off_100 : AllOk 1 63 100 (1225 / 10000) := by decide +kernel

end Shufflemath.HumanTime
