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

lemma passes_50 :
    rifflePassTV 50 9 ≤ 806696 / 10000000 ∧
    rifflePassTV 50 10 ≤ 405324 / 10000000 ∧
    rifflePassTV 50 12 ≤ 101486 / 10000000 ∧
    rifflePassTV 50 14 ≤ 25374 / 10000000 ∧
    rifflePassTV 50 15 ≤ 12688 / 10000000 ∧
    rifflePassTV 50 16 ≤ 6344 / 10000000 ∧
    rifflePassTV 50 18 ≤ 1586 / 10000000 ∧
    rifflePassTV 50 19 ≤ 793 / 10000000 := by
  simp only [rifflePassTV, localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

lemma passes_49 :
    rifflePassTV 49 11 ≤ 192169 / 10000000 ∧
    rifflePassTV 49 15 ≤ 11949 / 10000000 ∧
    rifflePassTV 49 19 ≤ 747 / 10000000 := by
  simp only [rifflePassTV, localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Distances of the ideal chain after each number of exchanges, rounded up. -/
def far52 : ℕ → ℚ
  | 1 => 761690 / 10000000
  | 2 => 30148 / 10000000
  | 3 => 1207 / 10000000
  | _ => 1

/-- Distances of the ideal chain after each number of exchanges, rounded up. -/
def far99 : ℕ → ℚ
  | 2 => 24842 / 10000000
  | 3 => 258 / 10000000
  | _ => 1

lemma chain_52 : exchangeChainTV 52 50 2 1 ≤ far52 1 ∧ exchangeChainTV 52 50 2 2 ≤ far52 2 ∧
    exchangeChainTV 52 50 2 3 ≤ far52 3 := by decide +kernel

lemma chain_99 : exchangeChainTV 99 50 25 2 ≤ far99 2 ∧ exchangeChainTV 99 50 25 3 ≤ far99 3 := by
  decide +kernel

lemma chain_100 : exchangeChainTV 100 50 25 2 ≤ far99 2 ∧
    exchangeChainTV 100 50 25 3 ≤ far99 3 := by decide +kernel

lemma far52_ge : ∀ R, 0 ≤ far52 R ∧ (exchangeChainTV 52 50 2 R ≤ far52 R ∨ far52 R = 1)
  | 1 => ⟨by norm_num [far52], .inl chain_52.1⟩
  | 2 => ⟨by norm_num [far52], .inl chain_52.2.1⟩
  | 3 => ⟨by norm_num [far52], .inl chain_52.2.2⟩
  | 0 | _ + 4 => ⟨zero_le_one, .inr rfl⟩

lemma far99_ge {N : ℕ} (h : exchangeChainTV N 50 25 2 ≤ far99 2 ∧
    exchangeChainTV N 50 25 3 ≤ far99 3) :
    ∀ R, 0 ≤ far99 R ∧ (exchangeChainTV N 50 25 R ≤ far99 R ∨ far99 R = 1)
  | 2 => ⟨by norm_num [far99], .inl h.1⟩
  | 3 => ⟨by norm_num [far99], .inl h.2⟩
  | 0 | 1 | _ + 4 => ⟨zero_le_one, .inr rfl⟩

/-- Rounding up the inputs of `loss`. -/
lemma loss_le {q Q : ℕ → ℚ} (h : ∀ R, 0 ≤ Q R ∧ (q R ≤ Q R ∨ Q R = 1)) {es Es : List ℚ}
    (he : List.Forall₂ (fun e E => 0 ≤ e ∧ e ≤ E) es Es) : loss q es ≤ loss Q Es := by
  induction he with
  | nil => exact le_rfl
  | @cons e E es Es h1 hs ih =>
    have pos : 0 ≤ width Q Es.length := by
      unfold width; split
      · exact zero_le_one
      · exact le_min zero_le_one (mul_nonneg zero_le_two (h _).1)
    have wide : width q Es.length ≤ width Q Es.length := by
      unfold width; split
      · exact le_rfl
      · rcases (h (Es.length - 1)).2 with l | l
        · exact min_le_min_left _ (by linarith)
        · rw [l]; exact (min_le_left _ _).trans (by norm_num)
    rw [loss, loss, hs.length_eq]
    exact add_le_add (mul_le_mul wide h1.2 h1.1 pos) ih

lemma pass_nonneg {s : ℕ} (hs : 0 < s) (r : ℕ) : 0 ≤ rifflePassTV s r := by
  rw [rifflePassTV_eq_tv s hs r]; exact Dist.tv_nonneg _ _

lemma phase_le {N r s : ℕ} {x y : ℚ} (hN : 50 < N) (hx : rifflePassTV 50 r ≤ x)
    (hy : rifflePassTV (N - 50) s ≤ y) : 0 ≤ phaseTV N 50 (r, s) ∧ phaseTV N 50 (r, s) ≤ x + y :=
  ⟨add_nonneg (pass_nonneg (by norm_num) r) (pass_nonneg (by omega) s), add_le_add hx hy⟩

lemma rest_le {r : ℕ} {x : ℚ} (hx : rifflePassTV 50 r ≤ x) :
    0 ≤ rifflePassTV 50 r ∧ rifflePassTV 50 r ≤ x := ⟨pass_nonneg (by norm_num) r, hx⟩

lemma two_piles_reach {N R : ℕ} {r r' : ℕ × ℕ} {rs : List (ℕ × ℕ)} {Es : List ℚ} {ε U : ℚ}
    (hN : 50 < N) (hk : 25 ≤ N - 50) (h : (twoPiles 50 25 r (r' :: rs)).Plays 50 N 0 0)
    (hR : rs.length + 1 = R) (chain : exchangeChainTV N 50 25 2 ≤ far99 2 ∧
      exchangeChainTV N 50 25 3 ≤ far99 3) (far : exchangeChainTV N 50 25 R ≤ far99 R)
    (es : List.Forall₂ (fun e E => 0 ≤ e ∧ e ≤ E) ((r :: r' :: rs).map (phaseTV N 50)) Es)
    (tv : far99 R + loss far99 Es ≤ ε)
    (time : (twoPiles 50 25 r (r' :: rs)).time reference N 0 = U) :
    ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays 50 N 0 0 ∧ as.tv N 0 0 ≤ ε ∧
      as.time reference N 0 = U := by
  subst hR
  exact ⟨_, _, h, (twoPiles_tv_le hN (by norm_num) (by norm_num) (by norm_num) hk h).trans
    (Rat.cast_le.mpr ((add_le_add far (loss_le (far99_ge chain) es)).trans tv)), time⟩

lemma resting_reach {R r r' : ℕ} {rs : List ℕ} {Es : List ℚ} {ε U : ℚ}
    (h : (resting 52 50 r (r' :: rs)).Plays 50 52 0 0) (hR : rs.length + 1 = R)
    (far : exchangeChainTV 52 50 2 R ≤ far52 R)
    (es : List.Forall₂ (fun e E => 0 ≤ e ∧ e ≤ E) ((r :: r' :: rs).map (rifflePassTV 50)) Es)
    (tv : far52 R + loss far52 Es ≤ ε)
    (time : (resting 52 50 r (r' :: rs)).time reference 52 0 = U) :
    ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays 50 52 0 0 ∧ as.tv 52 0 0 ≤ ε ∧
      as.time reference 52 0 = U := by
  subst hR
  exact ⟨_, _, h, (resting_tv_le (by norm_num) (by norm_num) h).trans
    (Rat.cast_le.mpr ((add_le_add far (loss_le far52_ge es)).trans tv)), time⟩

theorem fifty_two_hundredth : Between 52 (1 / 100) 22 132 := by
  obtain ⟨_h9, _h10, h12, h14, _h15, _h16, _h18, _h19⟩ := passes_50
  exact ⟨resting_reach (r := 12) (r' := 14) (rs := [14])
    ⟨by decide +kernel, by decide +kernel⟩ rfl chain_52.2.1
    (.cons (rest_le h12) (.cons (rest_le h14) (.cons (rest_le h14) .nil)))
    (by decide +kernel) (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_52 h hε⟩

theorem fifty_two_thousandth : Between 52 (1 / 1000) 22 199 := by
  obtain ⟨_h9, h10, _h12, _h14, h15, _h16, h18, _h19⟩ := passes_50
  exact ⟨resting_reach (r := 10) (r' := 15) (rs := [18, 18])
    ⟨by decide +kernel, by decide +kernel⟩ rfl chain_52.2.2
    (.cons (rest_le h10) (.cons (rest_le h15) (.cons (rest_le h18) (.cons (rest_le h18) .nil))))
    (by decide +kernel) (by decide +kernel), fun _ _ _ _ _ _ h hε => 
      time_ge_52 h (hε.trans (Rat.cast_le.mpr (by norm_num)))⟩

theorem ninety_nine_hundredth : Between 99 (1 / 100) 45 290 := by
  obtain ⟨_h9, _h10, _h12, _h14, h15, _h16, _h18, _h19⟩ := passes_50
  obtain ⟨_k11, k15, _k19⟩ := passes_49
  exact ⟨two_piles_reach (r := (15, 15)) (r' := (15, 15)) (rs := [(15, 15)]) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ rfl chain_99 chain_99.1
    (.cons (phase_le (by norm_num) h15 k15) (.cons (phase_le (by norm_num) h15 k15) (.cons (phase_le (by norm_num) h15 k15) .nil)))
    (by decide +kernel) (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_99' h hε⟩

theorem ninety_nine_thousandth : Between 99 (1 / 1000) 51 430 := by
  obtain ⟨h9, _h10, _h12, _h14, _h15, _h16, _h18, h19⟩ := passes_50
  obtain ⟨k11, _k15, k19⟩ := passes_49
  exact ⟨two_piles_reach (r := (9, 11)) (r' := (19, 19)) (rs := [(19, 19), (19, 19)]) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ rfl chain_99 chain_99.2
    (.cons (phase_le (by norm_num) h9 k11) (.cons (phase_le (by norm_num) h19 k19) (.cons (phase_le (by norm_num) h19 k19) (.cons (phase_le (by norm_num) h19 k19) .nil))))
    (by decide +kernel) (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_99 h hε⟩

theorem hundred_hundredth : Between 100 (1 / 100) 45 296 := by
  obtain ⟨_h9, _h10, _h12, h14, h15, h16, _h18, _h19⟩ := passes_50
  exact ⟨two_piles_reach (r := (14, 15)) (r' := (15, 16)) (rs := [(16, 16)]) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ rfl chain_100 chain_100.1
    (.cons (phase_le (by norm_num) h14 h15) (.cons (phase_le (by norm_num) h15 h16) (.cons (phase_le (by norm_num) h16 h16) .nil)))
    (by decide +kernel) (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_100' h hε⟩

theorem hundred_thousandth : Between 100 (1 / 1000) 51 427 := by
  obtain ⟨_h9, h10, _h12, _h14, _h15, _h16, h18, h19⟩ := passes_50
  exact ⟨two_piles_reach (r := (10, 10)) (r' := (18, 19)) (rs := [(19, 19), (19, 19)]) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ rfl chain_100 chain_100.2
    (.cons (phase_le (by norm_num) h10 h10) (.cons (phase_le (by norm_num) h18 h19) (.cons (phase_le (by norm_num) h19 h19) (.cons (phase_le (by norm_num) h19 h19) .nil))))
    (by decide +kernel) (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_100 h hε⟩

end Shufflemath.HumanTime
