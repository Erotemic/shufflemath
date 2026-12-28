module

public import Shufflemath.HumanTime.PacketTable

@[expose] public section

/-!
# The first five passes on a Commander half

Kernel evaluations are isolated here so downstream certificates use
only small rational inequalities. A count fits in 432 bits at either size.
-/

namespace Shufflemath.HumanTime.PacketMoment

open FiniteDeck

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem fifty : moment 50 25 5 < 1608/1000 := by
  rw [← compute_eq (by decide) (W := 2^432) (by decide +kernel)]
  simp only [compute,polynomial,readMoment,entry,labelFiberNum,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem forty_nine : moment 49 25 5 < 1564/1000 := by
  rw [← compute_eq (by decide) (W := 2^432) (by decide +kernel)]
  simp only [compute,polynomial,readMoment,entry,labelFiberNum,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

end Shufflemath.HumanTime.PacketMoment
