module

public import Shufflemath.HumanTime.InputPacket

@[expose] public section

/-! # One input packet randomized before seven passes -/

namespace Shufflemath.HumanTime.InputPacket

open FiniteDeck

private lemma weights (s a : ℕ) :
    labelFiberNum s a = fun d => (a+s-1-d).descFactorial s / s.factorial := by
  funext d
  exact Nat.choose_eq_descFactorial_div_factorial _ _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem fifty : 1369/1000 < moment 50 25 7 ∧ moment 50 25 7 < 1370/1000 := by
  simp only [moment,squares,weights]
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem twenty_five_named : 1352/1000 < moment 49 25 7 ∧ moment 49 25 7 < 1353/1000 := by
  simp only [moment,squares,weights]
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem twenty_four_named : 1336/1000 < moment 49 24 7 ∧ moment 49 24 7 < 1337/1000 := by
  simp only [moment,squares,weights]
  decide +kernel

end Shufflemath.HumanTime.InputPacket
