module

public import Shufflemath.HumanTime.AnswerOnePile
public import Shufflemath.HumanTime.HalfDeck

@[expose] public section

/-!
# One routine for every deck of 51 to 100 cards

For players who can riffle the whole deck: 9 riffles are within 1/3 of uniform, 11 within 1/10 (`whole_deck`).
For players who riffle half a deck at a time: `half_deck_third` and `half_deck_tenth` in `HalfDeck.lean`.
-/

namespace Shufflemath.HumanTime

open FiniteDeck

lemma whole_deck_law : rifflePassTV 100 9 ≤ 1 / 3 ∧ rifflePassTV 100 11 ≤ 1 / 10 := by
  simp only [rifflePassTV, localTVNum, eulerianCounts_eq, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- **9 riffles of the whole deck are within 1/3 and 11 within 1/10, for every deck of at most 100 cards**, at any prices. -/
theorem whole_deck {N cap : ℕ} (hN : 2 ≤ N ∧ N ≤ 100) (hcap : N ≤ cap) (P : Profile) :
    Steps.Works [.riffle 0 9] cap N (1 / 3) P (9 * P.riffle N) ∧ Steps.Works [.riffle 0 11] cap N (1 / 10) P (11 * P.riffle N) :=
  ⟨one_pile_works (by omega) hcap ((rifflePassTV_mono (by omega) hN.2 9).trans whole_deck_law.1) (by norm_num),
    one_pile_works (by omega) hcap ((rifflePassTV_mono (by omega) hN.2 11).trans whole_deck_law.2) (by norm_num)⟩

end Shufflemath.HumanTime
