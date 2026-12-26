module

public import Shufflemath.HumanTime.FiftyTwoLaw88
public import Shufflemath.HumanTime.UpperBound

@[expose] public section

/-!
# 52 cards in 24 and 29 passes

Riffle 50 cards, exchange the last two with the two at rest, and repeat: 6, 11 and 7 passes come within 1/100 of uniform (`by_degree_hundredth`), 6, 8, 8
and 7 within 1/1000 (`by_degree_thousandth`).
-/

namespace Shufflemath.HumanTime

open Finset FiniteDeck

/-- Root mean squares of the densities, rounded up. -/
def chi52 : ℕ → ℚ
  | 6 => 3321243 / 10 ^ 6
  | 7 => 1373813 / 10 ^ 6
  | 8 => 1083975 / 10 ^ 6
  | 11 => 1001268 / 10 ^ 6
  | _ => 0

/-- Norms of the errors, rounded up. -/
def nu52 : ℕ → ℚ
  | 6 => 9244060 / 10 ^ 8
  | 7 => 2749468 / 10 ^ 8
  | 8 => 1221011 / 10 ^ 8
  | 11 => 146994 / 10 ^ 8
  | _ => 0

/-- The laws of the two places at rest. -/
def head52 : List ℕ → ℚ
  | [6] => 17648 / 10 ^ 7
  | [11, 6] => 7236 / 10 ^ 9
  | [8, 6] => 6249 / 10 ^ 8
  | [8, 8, 6] => 2683 / 10 ^ 10
  | _ => 1

lemma nu52_nonneg (r : ℕ) : 0 ≤ nu52 r := by unfold nu52; split <;> norm_num

lemma chi52_ok : ∀ r ∈ [6, 7, 8, 11], 0 ≤ chi52 r ∧ 1 + meanSq 50 (2 ^ r) (allOrders 50 (2 ^ r)) ≤ chi52 r ^ 2 := by
  simp only [meanSq, allOrders, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

lemma nu52_ok {r : ℕ} (h : r ∈ [6, 7, 8, 11]) (f : Equiv.Perm (Fin 50) → ℝ) :
    ∑ σ, push (fun p => dens 50 r p - 1) f σ ^ 2 ≤ ((nu52 r : ℚ) : ℝ) ^ 2 * ∑ σ, f σ ^ 2 := by
  have a : r ∈ Icc 6 12 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rw [mem_Icc]; omega
  have b : (normFifty r / 10 ^ 10 : ℚ) ≤ nu52 r ^ 2 := by revert h; revert r; decide +kernel
  refine (riffle_fifty a f).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  exact_mod_cast b

theorem cert_hundredth : ByDegree 50 50 [7, 11, 6] (51498 / 1000) (2106 / 10 ^ 7) (1 / 100) head52 chi52 nu52 118962261291678 where
  pos := ⟨by decide, by decide, by norm_num, by norm_num, nu52_nonneg, by norm_num⟩
  card := card_hundredth
  one := by norm_num
  pair := by
    simp only [tails, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ => ⟨_, _, _, pair_11_6, by norm_num [head52]⟩, fun _ => ⟨_, _, _, pair_6, by norm_num [head52]⟩, fun h => absurd rfl h⟩
  chi r hr := chi52_ok r (by revert hr; revert r; decide)
  norm r hr := nu52_ok (by revert hr; revert r; decide)
  small := by decide +kernel

theorem cert_thousandth : ByDegree 50 50 [7, 8, 8, 6] (51498 / 1000) (306 / 10 ^ 8) (1 / 1000) head52 chi52 nu52 14338556344471 where
  pos := ⟨by decide, by decide, by norm_num, by norm_num, nu52_nonneg, by norm_num⟩
  card := card_thousandth
  one := by norm_num
  pair := by
    simp only [tails, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ => ⟨_, _, _, pair_8_8_6, by norm_num [head52]⟩, fun _ => ⟨_, _, _, pair_8_6, by norm_num [head52]⟩,
      fun _ => ⟨_, _, _, pair_6, by norm_num [head52]⟩, fun h => absurd rfl h⟩
  chi r hr := chi52_ok r (by revert hr; revert r; decide)
  norm r hr := nu52_ok (by revert hr; revert r; decide)
  small := by decide +kernel

def by_degree_hundredth_plan : Script (Fin 3) := resting 52 50 6 [11, 7]

theorem by_degree_hundredth_reached : by_degree_hundredth_plan.Reaches 50 52 (1 / 100) (24, 3, 3, 2) :=
  have h : (resting 52 50 6 [11, 7]).Plays 50 52 0 0 := ⟨by decide +kernel, by decide +kernel⟩
  ⟨h, by have := resting_degree (s := 50) (by norm_num) cert_hundredth h; exact_mod_cast this, by decide +kernel⟩

def by_degree_thousandth_plan : Script (Fin 3) := resting 52 50 6 [8, 8, 7]

theorem by_degree_thousandth_reached : by_degree_thousandth_plan.Reaches 50 52 (1 / 1000) (29, 4, 4, 3) :=
  have h : (resting 52 50 6 [8, 8, 7]).Plays 50 52 0 0 := ⟨by decide +kernel, by decide +kernel⟩
  ⟨h, by have := resting_degree (s := 50) (by norm_num) cert_thousandth h; exact_mod_cast this, by decide +kernel⟩

/-- **52 cards within 1/100.** -/
theorem by_degree_hundredth : Between 52 (1 / 100) 30 84 2 :=
  Reaches.between ⟨_, _, by_degree_hundredth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_52 hc h hε

/-- **52 cards within 1/1000.** -/
theorem by_degree_thousandth : Between 52 (1 / 1000) 30 103 3 :=
  Reaches.between ⟨_, _, by_degree_thousandth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε =>
    time_ge_52 hc h (hε.trans (Rat.cast_le.mpr (by norm_num)))

end Shufflemath.HumanTime
