module

public import Shufflemath.HumanTime.DrawCuts

@[expose] public section

/-! # Allocation bounds at the catalogue sizes -/

namespace Shufflemath.HumanTime

open Packets

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {as : Script ι} {r r' : ι}

theorem allocation_200 (h : as.Plays 50 200 r r') (tv : as.tv 200 r r' ≤ (1 / 3 : ℚ)) :
    12 ≤ as.total Action.cutCount (newView 200 r) :=
  h.allocation_cuts (by decide) tv (by norm_num) 3 9 (by decide)
    (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)

theorem allocation_500 (h : as.Plays 50 500 r r') (tv : as.tv 500 r r' ≤ (1 / 3 : ℚ)) :
    44 ≤ as.total Action.cutCount (newView 500 r) :=
  h.allocation_cuts (by decide) tv (by norm_num) 9 35 (by decide)
    (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)

theorem allocation_503 (h : as.Plays 47 503 r r') (tv : as.tv 503 r r' ≤ (1 / 3 : ℚ)) :
    49 ≤ as.total Action.cutCount (newView 503 r) :=
  h.allocation_cuts (by decide) tv (by norm_num) 10 39 (by decide)
    (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)

theorem allocation_1000 (h : as.Plays 50 1000 r r') (tv : as.tv 1000 r r' ≤ (1 / 3 : ℚ)) :
    110 ≤ as.total Action.cutCount (newView 1000 r) :=
  h.allocation_cuts (by decide) tv (by norm_num) 19 91 (by decide)
    (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)

variable {T : ((ι → List ℕ) → ℝ) → ℝ} {J : Fin 100 ↪ Fin 500}

/-- Even perfect in-hand shuffles need 17 cuts to supply 100 draws.
The threshold 41 retains precisely the top ten factors of each 50-card hand. -/
theorem cuts_draw_100 (h : as.Plays 50 500 r r') (H : Handled 500 r as T)
    (tv : DrawsWithin T r' J (1 / 3)) :
    17 ≤ as.total Action.cutCount (newView 500 r) := by
  apply h.allocation_cuts_by H (by decide) (by decide) tv (by norm_num) 9 8 41 (by decide) (by decide)
  · have bound := (Rat.cast_lt (K := ℝ)).mpr (show (↑((400 : ℕ).descFactorial 100) : ℚ) <
      (1-1/3)*(500 : ℕ).descFactorial 100 by decide +kernel)
    push_cast at bound
    exact bound
  · left
    have bound := (Rat.cast_lt (K := ℝ)).mpr (show (↑(branches 50 100 ^ 7 * orders 500 50 100 41) : ℚ) <
      (1-1/3)*(500 : ℕ).descFactorial 100 by
        unfold branches
        rw [Nat.choose_eq_descFactorial_div_factorial]
        decide +kernel)
    push_cast at bound ⊢
    exact bound

/-- At 1/100 a single place must see at least 495 names, forcing one
more join than at 1/10. -/
theorem cuts_draw_100_hundredth (h : as.Plays 50 500 r r') (H : Handled 500 r as T)
    (tv : DrawsWithin T r' J (1 / 100)) :
    18 ≤ as.total Action.cutCount (newView 500 r) := by
  apply h.allocation_cuts_by H (by decide) (by decide) tv (by norm_num) 9 9 41 (by decide) (by decide)
  · have bound := (Rat.cast_lt (K := ℝ)).mpr (show (↑((400 : ℕ).descFactorial 100) : ℚ) <
      (1-1/100)*(500 : ℕ).descFactorial 100 by decide +kernel)
    push_cast at bound
    exact bound
  · right; norm_num

end Shufflemath.HumanTime
