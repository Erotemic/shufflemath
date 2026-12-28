module

public import Shufflemath.HumanTime.PacketTable

@[expose] public section

/-! # Exact upper bounds for the packet sets after the middle passes

Check all three pass counts against a single evaluation of the paired
descent polynomial at each size.
-/

namespace Shufflemath.HumanTime.PacketMoment

open FiniteDeck

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8000 in
theorem sets_fifty : moment 50 25 6 ≤ 1095/1000 ∧
    moment 50 25 7 ≤ 1021/1000 ∧ moment 50 25 9 ≤ 100123/100000 := by
  rw [← compute_eq (by decide) (W := 2^432) (by decide +kernel) 6,
    ← compute_eq (by decide) (W := 2^432) (by decide +kernel) 7,
    ← compute_eq (by decide) (W := 2^432) (by decide +kernel) 9]
  simp only [compute,polynomial,readMoment,entry,labelFiberNum,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8000 in
theorem sets_forty_nine : moment 49 25 6 ≤ 1095/1000 ∧
    moment 49 25 7 ≤ 1021/1000 ∧ moment 49 25 9 ≤ 100123/100000 := by
  rw [← compute_eq (by decide) (W := 2^432) (by decide +kernel) 6,
    ← compute_eq (by decide) (W := 2^432) (by decide +kernel) 7,
    ← compute_eq (by decide) (W := 2^432) (by decide +kernel) 9]
  simp only [compute,polynomial,readMoment,entry,labelFiberNum,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem middle_fifty : moment 50 25 7 ≤ 1021/1000 ∧ moment 50 25 9 ≤ 100123/100000 :=
  sets_fifty.2

theorem middle_forty_nine : moment 49 25 7 ≤ 1021/1000 ∧ moment 49 25 9 ≤ 100123/100000 :=
  sets_forty_nine.2

end Shufflemath.HumanTime.PacketMoment
