module

public import Shufflemath.HumanTime.InputRates
public import Shufflemath.HumanTime.InputFifty
public import Shufflemath.HumanTime.InputJoinFifty

@[expose] public section

/-! # Final-pile multipliers for both Commander sizes -/

namespace Shufflemath.HumanTime.InputPacket

open FiniteDeck

set_option maxRecDepth 8000 in
private lemma chi : batchChiSq 50 7 < 888/1000 ∧ batchChiSq 49 7 < 820/1000 := by
  simp only [batchChiSq,meanSq,allOrders,labelFiberNum,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Seven passes after a cut at 25. The first 25 names are in the
inner packet, so its dimension applies to the interaction. -/
theorem factors_seven {s : ℕ} (h : s = 49 ∨ s = 50) :
    Factors s 25 7 (104/100) (16/1000) := by
  rcases h with rfl | rfl
  · refine ⟨join_forty_nine.le,?_,?_,?_⟩
    · norm_num
      linarith only [twenty_four_named.2]
    · norm_num
      linarith only [twenty_five_named.2]
    · norm_num
      linarith only [chi.2,twenty_four_named.1,twenty_five_named.1]
  · refine ⟨join_fifty.le,?_,?_,?_⟩
    · norm_num
      linarith only [fifty.2]
    · norm_num
      linarith only [fifty.2]
    · norm_num
      linarith only [chi.1,fifty.1]

end Shufflemath.HumanTime.InputPacket
