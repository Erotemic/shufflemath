module

public import Shufflemath.HumanTime.OrderedPacketTable

@[expose] public section

/-! # Ordered middle outputs on 49 and 50 cards

The same polynomial gives both pass counts. At 49 cards, the other
destination receives a suffix of length 24.
-/

namespace Shufflemath.HumanTime.PacketMoment

open FiniteDeck

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8000 in
theorem ordered_fifty : computeOrdered (2^432) 50 25 6 ≤ 3546/1000 ∧
    computeOrdered (2^432) 50 25 7 ≤ 139/100 := by
  simp only [computeOrdered,sharedPolynomial,readMoment,entry,labelFiberNum,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8000 in
theorem ordered_forty_nine : computeOrdered (2^432) 49 25 6 ≤ 3546/1000 ∧
    computeOrdered (2^432) 49 25 7 ≤ 139/100 := by
  simp only [computeOrdered,sharedPolynomial,readMoment,entry,labelFiberNum,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8000 in
theorem ordered_short : computeOrdered (2^432) 49 24 6 ≤ 3546/1000 ∧
    computeOrdered (2^432) 49 24 7 ≤ 139/100 := by
  simp only [computeOrdered,sharedPolynomial,readMoment,entry,labelFiberNum,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

end Shufflemath.HumanTime.PacketMoment
