module

public import Shufflemath.HumanTime.HandNeeds
public import Shufflemath.HumanTime.EvenRate

@[expose] public section

/-!
# A hand of 50 cards: the table of dimensions for up to 1000 cards

In a file of its own, since the kernel needs minutes for it.
-/

namespace Shufflemath.HumanTime.HandOfFifty

open BlockTable

/-- The kernel computes the table for 1000 cards in 21 piles once. -/
lemma table_ok : run 1000 21 (fun c A => (needs.getD c []).all fun x => Nat.ble x.2 (look A x.1)) 500 0 (none 1000) = true := by
  decide +kernel

lemma needs_ok (N : ℕ) : Needs N 500 needed (dim 1000 21) := by
  intro c hc J _
  have r0 : 0 ≤ root := zero_le_one.trans root_ge
  refine ⟨pow_nonneg r0 _, ?_⟩
  rw [dim, ← pow_mul, mul_comm, pow_mul, root_pow]
  refine pow_le_pow_right₀ (by norm_num) ?_
  unfold needed
  cases e : (needs.getD c []).find? fun x => x.1 == J with
  | none => exact Nat.zero_le _
  | some x =>
    have := List.all_eq_true.mp (run_all table_ok c hc) x (List.mem_of_find?_eq_some e)
    have J' : x.1 = J := by simpa using List.find?_some e
    rw [← J']; exact Nat.le_of_ble_eq_true this

end Shufflemath.HumanTime.HandOfFifty
