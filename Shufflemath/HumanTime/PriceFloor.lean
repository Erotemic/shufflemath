module

public import Shufflemath.HumanTime.Answer

@[expose] public section

/-! # Use a cheaper profile to price any legal script

A lower bound at constant prices transfers whenever every legal
operation costs at least its assigned price. Only riffle prices on
the finite range from two cards through the hand limit matter.
-/

namespace Shufflemath.HumanTime

open Finset

theorem AtLeast.of_price_floor {n cap : ℕ} {ε L ρ x y : ℚ} {P : Profile}
    (low : AtLeast cap n ε (constant ρ x y 0) L)
    (riffle : ∀ s ∈ Icc 2 cap, ρ ≤ P.riffle s)
    (cut : ∀ s k, 0 < k → k < s → x ≤ P.cut s k)
    (stack : ∀ a b, 0 < a → 0 < b → y ≤ P.stack a b)
    (move : ∀ s, 0 ≤ P.move s) : AtLeast cap n ε P L := by
  intro ι _ _ bs r r' play tv
  refine (low ι bs r r' play tv).trans ?_
  rw [Script.time,time_constant,zero_mul,add_zero]
  refine time_ge_linear P Action.passCount ?_ ?_ cut stack move bs _ play.legal
  · intro a _ h
    cases a with
    | riffle i => exact (h i rfl).elim
    | _ => rfl
  · intro i D lo hi
    simpa only [Action.passCount,Nat.cast_one,mul_one] using
      riffle (D i).length (mem_Icc.mpr ⟨lo,hi⟩)

end Shufflemath.HumanTime
