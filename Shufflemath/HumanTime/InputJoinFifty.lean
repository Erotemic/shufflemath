module

public import Shufflemath.HumanTime.InputJoin

@[expose] public section

/-! # Bounds on the join of the two incoming packets after seven passes -/

namespace Shufflemath.HumanTime.InputPacket

open FiniteDeck

set_option maxRecDepth 8000 in
theorem join_fifty : joinBound 50 25 7 < 104/100 := by
  simp only [joinBound,endpoint,labelFiberNum,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

set_option maxRecDepth 8000 in
theorem join_forty_nine : joinBound 49 25 7 < 104/100 := by
  simp only [joinBound,endpoint,labelFiberNum,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

end Shufflemath.HumanTime.InputPacket
