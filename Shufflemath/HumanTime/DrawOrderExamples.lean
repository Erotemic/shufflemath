module

public import Shufflemath.HumanTime.DrawOrder

@[expose] public section

/-!
# The final arithmetic for two ordered piles from ten

The final ordering error comes from two independent batches of riffles.
The ideal, single and interaction estimates still rely on paper proofs
and exact Python. All four estimates round upwards to 10⁻⁹.
-/

namespace Shufflemath.HumanTime

open FiniteDeck

/-- Two 50-card outputs, each riffled eleven times. -/
theorem finish_50_11 :
    (1 + batchChiSq 50 11) * (1 + batchChiSq 50 11) - 1 ≤ 4 * 0.035632946 ^ 2 := by
  simp only [batchChiSq, meanSq, allOrders, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Two 50-card outputs, each riffled nine times. -/
theorem finish_50_9 :
    (1 + batchChiSq 50 9) * (1 + batchChiSq 50 9) - 1 ≤ 4 * 0.145191067 ^ 2 := by
  simp only [batchChiSq, meanSq, allOrders, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem orderBound_8_9_11 :
    orderBound 0.029419838 0.031611351 0.014217256 0.035632946 ≤ 0.091325 := by
  simpa using orderBound_le (I := 0.029419838) (L := 0.031611351)
    (H := 0.014217256) (F := 0.035632946) (t := 0.091325) (by decide +kernel) (by decide +kernel)

theorem orderBound_7_8_9 :
    orderBound 0.029419838 0.111948256 0.075486374 0.145191067 ≤ 0.291104 := by
  simpa using orderBound_le (I := 0.029419838) (L := 0.111948256)
    (H := 0.075486374) (F := 0.145191067) (t := 0.291104) (by decide +kernel) (by decide +kernel)

end Shufflemath.HumanTime
