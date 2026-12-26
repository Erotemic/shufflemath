module

public import Shufflemath.HumanTime.ThousandTable

@[expose] public section

/-!
# 1000 cards in twenty piles: the scripts do what the tables say
-/

namespace Shufflemath.HumanTime.Thousand

open FiniteDeck Finset Polynomial PilePlans

lemma turn (m : ℕ) : table m = table (m % 2) ∧ source m = source (m % 2) := by
  constructor <;> funext i
  · funext j; simp only [table, Nat.mod_mod]
  · simp only [source, Nat.mod_mod]

set_option maxHeartbeats 4000000 in -- all of it is arithmetic for the kernel
lemma fits (m : ℕ) : PilePlans.Fits 1000 20 (fun _ => 50) (· / 50) (table m) (source m) (284 / 1000) := by
  rw [(turn m).1, (turn m).2]
  have h := Nat.mod_lt m two_pos
  generalize m % 2 = b at h
  interval_cases b
  all_goals exact {
    size := by decide +kernel
    two := by decide +kernel
    place := by decide +kernel
    pl_lt := by decide +kernel
    holds := by decide +kernel
    still := by decide +kernel
    start_eq := by decide +kernel
    route_eq := by decide +kernel
    finish_eq := by decide +kernel
    lt := by decide +kernel
    twice := by decide +kernel
    pairs := by decide +kernel
    symm := by decide +kernel
    row := by decide +kernel
    v0 := by norm_num
    var := by decide +kernel }

lemma goes (m : ℕ) : Goes 1000 50 20 (fun _ => 50) (table m) Action.tallyOf
    (0, 19, 0, 0) (0, if m % 2 = 0 then (80, 80, 76) else (60, 60, 60)) (0, 0, 19, 0) := by
  rw [(turn m).1]
  have h := Nat.mod_lt m two_pos
  generalize m % 2 = b at h
  interval_cases b
  all_goals exact {
    small := by decide +kernel
    start_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
    route_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
    finish_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
    one := by decide +kernel }

end Shufflemath.HumanTime.Thousand
