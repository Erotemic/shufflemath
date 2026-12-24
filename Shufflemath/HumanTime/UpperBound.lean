module

public import Shufflemath.HumanTime.Headline
public import Shufflemath.HumanTime.RestingPile

@[expose] public section

/-!
# 52, 99 and 100 cards, both directions

52 cards: riffle 50 and exchange the two resting cards.  99 and 100 cards: riffle two
piles and exchange 25 cards.  Two routes reach 1/100 and three reach 1/1000.  The kernel
evaluates every distance itself.
-/

namespace Shufflemath.HumanTime

open FiniteDeck

/-- Some legal script gets within `ε` of uniform in `U` seconds and none in less than `L`,
under the reference prices with piles of at most 50 cards. -/
def Between (n : ℕ) (ε L U : ℚ) : Prop :=
  (∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays 50 n 0 0 ∧ as.tv n 0 0 ≤ ε ∧
    as.time reference n 0 = U) ∧
  ∀ (ι : Type) [DecidableEq ι] [Fintype ι] (as : Script ι) (r r' : ι),
    as.Plays 50 n r r' → as.tv n r r' ≤ ε → L ≤ as.time reference n r

lemma passes_50 : rifflePassTV 50 14 ≤ 2540 / 1000000 ∧ rifflePassTV 50 15 ≤ 1269 / 1000000 ∧ rifflePassTV 50 16 ≤ 635 / 1000000 ∧
    rifflePassTV 50 17 ≤ 318 / 1000000 ∧ rifflePassTV 50 18 ≤ 159 / 1000000 ∧ rifflePassTV 50 19 ≤ 80 / 1000000 := by
  simp only [rifflePassTV, localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

lemma passes_49 : rifflePassTV 49 15 ≤ 1195 / 1000000 ∧ rifflePassTV 49 19 ≤ 75 / 1000000 := by
  simp only [rifflePassTV, localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

lemma chain_52 : exchangeChainTV 52 50 2 2 ≤ 3015 / 1000000 ∧
    exchangeChainTV 52 50 2 3 ≤ 121 / 1000000 := by decide +kernel

lemma chain_99 : exchangeChainTV 99 50 25 2 ≤ 2485 / 1000000 ∧
    exchangeChainTV 99 50 25 3 ≤ 26 / 1000000 := by decide +kernel

lemma chain_100 : exchangeChainTV 100 50 25 2 ≤ 2485 / 1000000 ∧
    exchangeChainTV 100 50 25 3 ≤ 26 / 1000000 := by decide +kernel

lemma two_piles_reach {N r s R : ℕ} {ε U : ℚ} (hm : 50 < N) (hk : 25 ≤ N - 50)
    (h : (twoPiles 50 25 r s (R + 1)).Plays 50 N 0 0)
    (tv : exchangeChainTV N 50 25 (R + 1) +
      (R + 2 : ℕ) * (rifflePassTV 50 r + rifflePassTV (N - 50) s) ≤ ε)
    (time : (twoPiles 50 25 r s (R + 1)).time reference N 0 = U) :
    ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays 50 N 0 0 ∧ as.tv N 0 0 ≤ ε ∧
      as.time reference N 0 = U :=
  ⟨_, _, h, (twoPiles_tv_le hm (by norm_num) (by norm_num) (by norm_num) hk h).trans
    (by exact_mod_cast tv), time⟩

lemma fifty_two_reach {r r' R : ℕ} {rs : List ℕ} {ε U q : ℚ} (hR : rs.length + 1 = R)
    (h : (resting 52 50 r (r' :: rs)).Plays 50 52 0 0)
    (chain : exchangeChainTV 52 50 2 R ≤ q)
    (tv : ∀ f, f = rifflePassTV 50 → q + ((r :: r' :: rs).map f).sum ≤ ε)
    (time : (resting 52 50 r (r' :: rs)).time reference 52 0 = U) :
    ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays 50 52 0 0 ∧ as.tv 52 0 0 ≤ ε ∧
      as.time reference 52 0 = U := by
  subst hR
  exact ⟨_, _, h, (resting_tv_le (by norm_num) (by norm_num) h).trans
    (Rat.cast_le.mpr ((add_le_add_left chain _).trans (tv _ rfl))), time⟩

theorem fifty_two_hundredth : Between 52 (1 / 100) 22 141 :=
  ⟨fifty_two_reach (r := 14) (r' := 14) (rs := [15]) rfl
    ⟨by decide +kernel, by decide +kernel⟩
    chain_52.1 (fun f hf => by
      obtain ⟨h14, h15, -⟩ := passes_50
      rw [← hf] at h14 h15
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith)
    (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_52 h hε⟩

theorem fifty_two_thousandth : Between 52 (1 / 1000) 22 229 :=
  ⟨fifty_two_reach (r := 17) (r' := 18) (rs := [18, 18]) rfl
    ⟨by decide +kernel, by decide +kernel⟩
    chain_52.2 (fun f hf => by
      obtain ⟨-, -, -, h17, h18, -⟩ := passes_50
      rw [← hf] at h17 h18
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith)
    (by decide +kernel), fun _ _ _ _ _ _ h hε =>
      time_ge_52 h (hε.trans (Rat.cast_le.mpr (by norm_num)))⟩

theorem ninety_nine_hundredth : Between 99 (1 / 100) 45 290 :=
  ⟨two_piles_reach (r := 15) (s := 15) (R := 1) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩
    (by have := passes_50; have := passes_49; have := chain_99; norm_num at *; linarith)
    (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_99' h hε⟩

theorem ninety_nine_thousandth : Between 99 (1 / 1000) 51 472 :=
  ⟨two_piles_reach (r := 18) (s := 19) (R := 2) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩
    (by have := passes_50; have := passes_49; have := chain_99; norm_num at *; linarith)
    (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_99 h hε⟩

theorem hundred_hundredth : Between 100 (1 / 100) 45 299 :=
  ⟨two_piles_reach (r := 15) (s := 16) (R := 1) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩
    (by have := passes_50; have := chain_100; norm_num at *; linarith)
    (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_100' h hε⟩

theorem hundred_thousandth : Between 100 (1 / 1000) 51 472 :=
  ⟨two_piles_reach (r := 18) (s := 19) (R := 2) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩
    (by have := passes_50; have := chain_100; norm_num at *; linarith)
    (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_100 h hε⟩

end Shufflemath.HumanTime
