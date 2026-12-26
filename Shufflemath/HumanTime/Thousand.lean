module

public import Shufflemath.HumanTime.ThousandPiles
public import Shufflemath.HumanTime.ThousandTraces

@[expose] public section

/-!
# 1000 cards in twenty piles, both directions, with cheap routes

Routes take turns: one deals inside the four groups of five neighbours, ten cards of each pile to each pile, the next
one across the groups.  A card's first and last pile determine the one in between, and two such routes
together deal every pile to every pile.  Six routes come within 1.8e-3 of uniform, eight within 4.8e-5.
Only numbers here; `PilePlans.lean` has the argument.
-/

namespace Shufflemath.HumanTime.Thousand

open FiniteDeck Finset Polynomial PilePlans

/-- The mixing rate; the numbers are from `dev/human_shuffle_planner/pair_numbers.py`. -/
def far : ℕ → ℚ
  | 6 | 7 => 1735 / 10 ^ 6
  | 8 | 9 => 4752 / 10 ^ 8
  | _ => 1

set_option maxHeartbeats 4000000 in -- all of it is arithmetic for the kernel
lemma rates : Rates 1000 20 2 (traces.map (·.1)) (trOf traces) (evOf eigens) (evOf eigens)
    (viaOf 79 viaLow viaHigh) (wantOf traces) evHigh 79 280 far where
  piles := by norm_num
  room := by norm_num
  all := by decide +kernel
  via_ok := by decide +kernel
  few := by decide +kernel
  high0 := by norm_num [evHigh]
  mid := by decide +kernel
  want_ok := by decide +kernel
  cols := by decide +kernel
  top0 := by decide +kernel
  far_ok k := by
    have two : ∀ k ∈ [6, 7, 8, 9], 2 ≤ k ∧ 0 ≤ far k ∧ ∑ j ∈ Icc 1 79, (Nat.descFactorial 1000 j / j.factorial : ℚ) *
        (evOf eigens j ^ (k / 2 - 1) * evOf eigens j) + evHigh ^ (k / 2 - 1) * trOf traces 1000 ≤ (2 * far k) ^ 2 := by decide +kernel
    by_cases h : k ∈ [6, 7, 8, 9]
    · exact .inr (two k h)
    · refine .inl (le_of_eq ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      unfold far; split <;> first | rfl | omega

/-! ### The plans -/

/-- Root mean square errors of `r` passes over 50 cards, rounded up: in full, and behind a route. -/
def pass : ℕ × ℕ → ℚ × ℚ
  | (50, 9) => (203243026 / 10 ^ 9, 41950781 / 10 ^ 9)
  | (50, 10) => (100900434 / 10 ^ 9, 13923958 / 10 ^ 9)
  | (50, 11) => (50360675 / 10 ^ 9, 5212489 / 10 ^ 9)
  | (50, 12) => (25169163 / 10 ^ 9, 2169703 / 10 ^ 9)
  | (50, 13) => (12583186 / 10 ^ 9, 975768 / 10 ^ 9)
  | (50, 14) => (6291419 / 10 ^ 9, 460617 / 10 ^ 9)
  | (50, 15) => (3145688 / 10 ^ 9, 223492 / 10 ^ 9)
  | (50, 17) => (786421 / 10 ^ 9, 54595 / 10 ^ 9)
  | _ => (1, 1)

lemma pass_ok : ∀ x ∈ [(50, 9), (50, 10), (50, 11), (50, 12), (50, 13), (50, 14), (50, 15), (50, 17)],
    Deviates x.1 (284 / 1000) (pass x) x.2 := by
  simp only [Deviates, meanSq, allOrders, secondOrder, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Six routes. -/
def third_plan : Script (Slot 20) :=
  scriptBy 20 (fun _ => 50) table (fun _ => 11)
    [fun _ => 10, fun u => if u < 14 then 10 else 9, fun _ => 10, fun _ => 10, fun _ => 10, fun _ => 10]

theorem third_reached : third_plan.Reaches 50 1000 (1 / 3) (1414, 439, 439, 408) :=
  reached (Fits.plan_by fits goes Script.tally_lens (rates.mixes_pair fits (fun m => by rw [(turn (m + 2)).2, (turn m).2, Nat.add_mod_right]) grid (fun _ _ => le_rfl) half) (c := 9 / 2) (by norm_num) pass_ok
    (r := fun _ => 11) (rs := [fun _ => 10, fun u => if u < 14 then 10 else 9, fun _ => 10, fun _ => 10, fun _ => 10, fun _ => 10])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem third : Between 1000 (1 / 3) 713 5998 408 :=
  Reaches.between ⟨_, _, third_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_third_1000 hc h hε

/-- Six routes. -/
def tenth_plan : Script (Slot 20) :=
  scriptBy 20 (fun _ => 50) table (fun _ => 13)
    [fun _ => 11, fun _ => 11, fun _ => 11, fun _ => 11, fun _ => 11, fun _ => 11]

theorem tenth_reached : tenth_plan.Reaches 50 1000 (1 / 10) (1580, 439, 439, 408) :=
  reached (Fits.plan_by fits goes Script.tally_lens (rates.mixes_pair fits (fun m => by rw [(turn (m + 2)).2, (turn m).2, Nat.add_mod_right]) grid (fun _ _ => le_rfl) half) (c := 9 / 2) (by norm_num) pass_ok
    (r := fun _ => 13) (rs := [fun _ => 11, fun _ => 11, fun _ => 11, fun _ => 11, fun _ => 11, fun _ => 11])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem tenth : Between 1000 (1 / 10) 881 6496 408 :=
  Reaches.between ⟨_, _, tenth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_tenth_1000 hc h hε

/-- Six routes. -/
def hundredth_plan : Script (Slot 20) :=
  scriptBy 20 (fun _ => 50) table (fun _ => 17)
    [fun u => if u < 16 then 14 else 13, fun _ => 14, fun _ => 14, fun _ => 14, fun _ => 14, fun _ => 14]

theorem hundredth_reached : hundredth_plan.Reaches 50 1000 (1 / 100) (2016, 439, 439, 408) :=
  reached (Fits.plan_by fits goes Script.tally_lens (rates.mixes_pair fits (fun m => by rw [(turn (m + 2)).2, (turn m).2, Nat.add_mod_right]) grid (fun _ _ => le_rfl) half)
    (c := 9 / 2) (by norm_num) pass_ok (r := fun _ => 17)
    (rs := [fun u => if u < 16 then 14 else 13, fun _ => 14, fun _ => 14, fun _ => 14, fun _ => 14, fun _ => 14])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem hundredth : Between 1000 (1 / 100) 933 7804 408 :=
  Reaches.between ⟨_, _, hundredth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_1000' hc h hε

/-- Eight routes. -/
def thousandth_plan : Script (Slot 20) :=
  scriptBy 20 (fun _ => 50) table (fun u => if u < 9 then 15 else 14)
    [fun _ => 13, fun _ => 17, fun _ => 17, fun _ => 17, fun _ => 17, fun _ => 17, fun _ => 12, fun _ => 11]

theorem thousandth_reached : thousandth_plan.Reaches 50 1000 (1 / 1000) (2709, 579, 579, 544) :=
  reached (Fits.plan_by fits goes Script.tally_lens (rates.mixes_pair fits (fun m => by rw [(turn (m + 2)).2, (turn m).2, Nat.add_mod_right]) grid (fun _ _ => le_rfl) half)
    (c := 9 / 2) (by norm_num) pass_ok (r := fun u => if u < 9 then 15 else 14)
    (rs := [fun _ => 13, fun _ => 17, fun _ => 17, fun _ => 17, fun _ => 17, fun _ => 17, fun _ => 12, fun _ => 11])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem thousandth : Between 1000 (1 / 1000) 961 10443 544 :=
  Reaches.between ⟨_, _, thousandth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_1000 hc h hε

end Shufflemath.HumanTime.Thousand
