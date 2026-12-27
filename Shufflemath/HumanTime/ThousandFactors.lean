module

public import Shufflemath.HumanTime.FullDeal
public import Shufflemath.HumanTime.RatedDeal
public import Shufflemath.HumanTime.HandOfFifty
public import Shufflemath.HumanTime.Thousand

@[expose] public section

/-!
# A cheaper implementation of the twenty-pile rate certificate

Use the very same row of `HandOfFifty` with the table deal in `FullDeal`.
For comparison, use the cheaper alternating routes of the 1000-card plan.
Both results cover an interval of thresholds and all constant prices
with a carry at most as expensive as a cut followed by a stack.
-/

namespace Shufflemath.HumanTime

open FiniteDeck PilePlans HandOfFifty BlockTable

/-- Combine an arbitrary 1000-card plan with the cut and support bounds
at the loose end of the threshold interval. -/
theorem HandOfFifty.fast_thousand {P C M F : ℕ}
    (plan : Reaches 50 1000 (1 / 2 ^ 10) (P, C, C, M))
    (passes : P * 50 ≤ F * orderBits 1000) (handling : C + M ≤ F * 105) : Fast F 1000 := by
  have h := plan.within (F := F) (δ := 1 / 2 ^ 7) (by norm_num) (by norm_num) (by norm_num)
    ((show FewerCuts 1000 50 7 105 by decide +kernel).needs (by norm_num) (by norm_num) (by norm_num))
    (by positivity) (by exact_mod_cast passes) (by exact_mod_cast handling)
  simpa [Fast] using h

namespace FullDeal

/-- The same nineteen phases, with one checked table deal between phases. -/
def plan : Script (Slot 20) :=
  script 20 (fun _ => 50) table (fun _ => 25) (List.replicate 18 fun _ => 25)

lemma rate {u : Fin 1000 → Fin 20} {κ : Equiv.Perm (Fin 1000)} (hκ : κ * κ = 1)
    (hn : ∀ i, room u i = 50)
    (ht : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = table i j) :
    powers (round_fair (u := u) hκ).symmetric (2 * 18) ≤ ((2 * (1 / 2 ^ 11)) ^ 2 : ℚ) := by
  have row := check976 24 (by omega)
  have rated := row.2.2.2.2.2.2.2
  have sizes : ∀ i : Fin 20, evenPiles 1000 20 i = 50 := by decide +kernel
  have same : ∀ i j : Fin 20, table i j = mixTable 2 10 (evenPiles 1000 20) i j := by decide +kernel
  exact rated.powers_le (grows (cap := 500) (N := 1000) (p := 21) (by norm_num) (by norm_num) |>.mono
    (by norm_num) (by norm_num) (by norm_num)) (needs_ok 1000) (by norm_num) hκ
    (fun i => (hn i).trans (sizes i).symm) (fun i j => (ht i j).trans (same i j))

lemma pass_tv : rifflePassTV 50 25 ≤ 124 / 10 ^ 8 := by
  simp only [rifflePassTV, localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

lemma phase_error {r : ℕ} (h : rifflePassTV 50 r ≤ 124 / 10 ^ 8) :
    1 / 2 ^ 11 + (((fun _ => r) :: List.replicate 18 (fun _ => r)).map
      (sweepTV (sizes 20 fun _ => 50))).sum ≤ 1 / 2 ^ 10 := by
  rw [← List.replicate_succ, List.map_replicate, List.sum_replicate]
  simp [sweepTV, sizes]
  linarith

theorem plan_reaches : plan.Reaches 50 1000 (1 / 2 ^ 10) (9500, 6859, 6859, 6822) := by
  refine reached (fits.reaches_of_powers goes (r := fun _ => 25)
    (rs := List.replicate 18 fun _ => 25) (by simp) (d := 1 / 2 ^ 11) (by norm_num)
    (fun hκ => rate hκ) ?_) (by decide +kernel)
  exact phase_error pass_tv

/-- At 1000 cards this reduces the factor from 392 to 131 without a
stronger dimension estimate. -/
theorem within : Fast 131 1000 :=
  fast_thousand ⟨_, _, plan_reaches⟩ (by decide +kernel) (by decide +kernel)

end FullDeal

namespace Thousand

/-- The alternating four-by-five grid with the same pass count in
every pile of each phase. -/
def grid_plan : Script (Slot 20) :=
  scriptBy 20 (fun _ => 50) table (fun _ => 15)
    [fun _ => 13, fun _ => 17, fun _ => 17, fun _ => 17, fun _ => 17, fun _ => 17, fun _ => 12, fun _ => 11]

theorem grid_reached : grid_plan.Reaches 50 1000 (1 / 1024) (2720, 579, 579, 544) :=
  reached (Fits.plan_by fits goes Script.tally_lens (rates.mixes_pair fits (fun m => by rw [(turn (m + 2)).2, (turn m).2, Nat.add_mod_right]) grid (fun _ _ => le_rfl) half)
    (c := 9 / 2) (by norm_num) pass_ok (r := fun _ => 15)
    (rs := [fun _ => 13, fun _ => 17, fun _ => 17, fun _ => 17, fun _ => 17, fun _ => 17, fun _ => 12, fun _ => 11])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- The simpler first phase costs eleven more passes than
`thousandth_plan`. It covers the entire threshold interval. -/
theorem grid_within : Fast 16 1000 :=
  fast_thousand ⟨_, _, grid_reached⟩ (by decide +kernel) (by decide +kernel)

end Thousand

end Shufflemath.HumanTime
