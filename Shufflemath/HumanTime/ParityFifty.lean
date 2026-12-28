module

public import Shufflemath.HumanTime.InputRatesFifty
public import Shufflemath.HumanTime.PacketCurvature

@[expose] public section

/-! # Alternating projection after seven passes on either Commander pile -/

namespace Shufflemath.HumanTime.InputPacket

open FiniteDeck

set_option maxRecDepth 8000 in
theorem curvature_seven {s : ℕ} (h : s = 49 ∨ s = 50) : Curvature s 7 15 := by
  rcases h with rfl | rfl <;>
    simp only [Curvature,labelFiberNum,Nat.choose_eq_descFactorial_div_factorial] <;>
    decide +kernel

/-- Covers every packet of at least six names at either end. -/
theorem parity_seven {s t : ℕ} (h : s = 49 ∨ s = 50) (ht : 6 ≤ t) (hu : 6 ≤ s-t)
    (hs : ∑ i, caps s t i = s) (i : Fin 2) :
    size (reorder (pile hs i) parity (positions s 7))^2 ≤ 9/1000 := by
  have hq : batchChiSq s 7 < 888/1000 := by
    rcases h with rfl | rfl
    · linarith only [chi.2]
    · exact chi.1
  have hq' : (batchChiSq s 7 : ℝ) < 888/1000 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hq
  have e : (15:ℝ)^2 * size (reorder (pile hs i) parity (positions s 7))^2 ≤
      size (positions s 7)^2 := by
    fin_cases i
    · exact_mod_cast (curvature_seven h).first ht (by omega) hs
    · exact_mod_cast (curvature_seven h).last (by omega) hu hs
  rw [positions_sq (by omega)] at e
  linarith only [hq',e]

end Shufflemath.HumanTime.InputPacket
