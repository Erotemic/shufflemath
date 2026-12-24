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
    rifflePassTV 50 12 ≤ 101486 / 10000000 ∧
    rifflePassTV 50 13 ≤ 50747 / 10000000 ∧
    rifflePassTV 50 14 ≤ 25374 / 10000000 ∧
    rifflePassTV 50 15 ≤ 12688 / 10000000 ∧
    rifflePassTV 50 16 ≤ 6344 / 10000000 ∧
    rifflePassTV 50 18 ≤ 1586 / 10000000 := by
  simp only [rifflePassTV, localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

lemma passes_49 :
    rifflePassTV 49 13 ≤ 47846 / 10000000 ∧
    rifflePassTV 49 15 ≤ 11949 / 10000000 ∧
    rifflePassTV 49 18 ≤ 1494 / 10000000 := by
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

/-- `Q` rounds `q` up, or says nothing. -/
def Above (q Q : ℕ → ℚ) : Prop := ∀ n, 0 ≤ Q n ∧ (q n ≤ Q n ∨ Q n = 1)

lemma far52_above : Above (far 52 50 2) far52
  | 1 => ⟨by norm_num [far52], .inl chain_52.1⟩
  | 2 => ⟨by norm_num [far52], .inl chain_52.2.1⟩
  | 3 => ⟨by norm_num [far52], .inl chain_52.2.2⟩
  | 0 | _ + 4 => ⟨zero_le_one, .inr rfl⟩

lemma far99_above {N : ℕ} (h : exchangeChainTV N 50 25 2 ≤ far99 2 ∧
    exchangeChainTV N 50 25 3 ≤ far99 3) : Above (far N 50 25) far99
  | 2 => ⟨by norm_num [far99], .inl h.1⟩
  | 3 => ⟨by norm_num [far99], .inl h.2⟩
  | 0 | 1 | _ + 4 => ⟨zero_le_one, .inr rfl⟩

/-! ### Rounding up the inputs of `planTV` -/

/-- Nonnegative entries, rounded up. -/
abbrev Rounded : List ℚ → List ℚ → Prop := List.Forall₂ fun e E => 0 ≤ e ∧ e ≤ E

lemma reach_le {q Q : ℕ → ℚ} (h : Above q Q) : ∀ n, 0 ≤ reach Q n ∧ reach q n ≤ reach Q n
  | 0 => ⟨zero_le_one, le_rfl⟩
  | n + 1 => by
    refine ⟨le_min zero_le_one (mul_nonneg zero_le_two (h n).1), ?_⟩
    rcases (h n).2 with l | l
    · exact min_le_min_left _ (by linarith)
    · rw [reach, reach, l]; exact (min_le_left _ _).trans (by norm_num)

lemma sum_rounded {l L : List ℚ} (h : Rounded l L) : 0 ≤ l.sum ∧ l.sum ≤ L.sum := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    rw [List.sum_cons, List.sum_cons]
    exact ⟨add_nonneg h.1 ih.1, add_le_add h.2 ih.2⟩

lemma early_mono {q Q : ℕ → ℚ} (h : Above q Q) (n : ℕ) {x X : ℚ} (hx : 0 ≤ x ∧ x ≤ X)
    {l L : List ℚ} (hl : Rounded l L) : early q n x l ≤ early Q n X L := by
  induction hl with
  | nil => exact le_rfl
  | @cons e E l L he hl ih =>
    have r := reach_le h (L.length + n)
    rw [early, early, hl.length_eq]
    exact add_le_add (mul_le_mul (by linarith) he.2 he.1 (by linarith)) ih

lemma late_mono {q Q : ℕ → ℚ} (h : Above q Q) {l L : List ℚ} (hl : Rounded l L) (n : ℕ) :
    late q n l ≤ late Q n L := by
  induction hl generalizing n with
  | nil => exact le_rfl
  | cons he _ ih =>
    exact add_le_add (mul_le_mul (reach_le h n).2 he.2 he.1 (reach_le h n).1) (ih _)

lemma planTV_mono {q Q : ℕ → ℚ} (h : Above q Q) {n : ℕ} (hn : q n ≤ Q n) {l L l' L' : List ℚ}
    (hl : Rounded l L) (hl' : Rounded l' L') (len : l.length + l'.length - 1 = n) :
    planTV q l l' ≤ planTV Q L L' := by
  rw [planTV, planTV, ← hl.length_eq, ← hl'.length_eq, len]
  exact add_le_add (add_le_add hn (early_mono h _ (sum_rounded hl') hl)) (late_mono h hl' _)

lemma pass_nonneg {s : ℕ} (hs : 0 < s) (r : ℕ) : 0 ≤ rifflePassTV s r := by
  rw [rifflePassTV_eq_tv s hs r]; exact Dist.tv_nonneg _ _

lemma phase_le {N r s : ℕ} {x y : ℚ} (hN : 50 < N) (hx : rifflePassTV 50 r ≤ x)
    (hy : rifflePassTV (N - 50) s ≤ y) : 0 ≤ phaseTV N 50 (r, s) ∧ phaseTV N 50 (r, s) ≤ x + y :=
  ⟨add_nonneg (pass_nonneg (by norm_num) r) (pass_nonneg (by omega) s), add_le_add hx hy⟩

lemma rest_le {r : ℕ} {x : ℚ} (hx : rifflePassTV 50 r ≤ x) :
    0 ≤ rifflePassTV 50 r ∧ rifflePassTV 50 r ≤ x := ⟨pass_nonneg (by norm_num) r, hx⟩

lemma two_piles_reach {N n : ℕ} {r : ℕ × ℕ} {rs : List (ℕ × ℕ)} (l l' : List (ℕ × ℕ))
    {L L' : List ℚ} {ε U : ℚ} (split : r :: rs = l ++ l') (len : l.length + l'.length - 1 = n)
    (hN : 50 < N) (hk : 25 ≤ N - 50) (h : (twoPiles 50 25 r rs).Plays 50 N 0 0)
    (q : Above (far N 50 25) far99) (hn : far N 50 25 n ≤ far99 n)
    (hl : Rounded (l.map (phaseTV N 50)) L) (hl' : Rounded (l'.map (phaseTV N 50)) L')
    (tv : planTV far99 L L' ≤ ε) (time : (twoPiles 50 25 r rs).time reference N 0 = U) :
    ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays 50 N 0 0 ∧ as.tv N 0 0 ≤ ε ∧
      as.time reference N 0 = U :=
  ⟨_, _, h, (twoPiles_tv_le l l' split hN (by norm_num) (by norm_num) (by norm_num) hk h).trans
    (Rat.cast_le.mpr ((planTV_mono q hn hl hl' (by simpa using len)).trans tv)), time⟩

lemma resting_reach {n r : ℕ} {rs : List ℕ} (l l' : List ℕ) {L L' : List ℚ} {ε U : ℚ}
    (split : r :: rs = l ++ l') (len : l.length + l'.length - 1 = n)
    (h : (resting 52 50 r rs).Plays 50 52 0 0) (hn : far 52 50 2 n ≤ far52 n)
    (hl : Rounded (l.map (rifflePassTV 50)) L) (hl' : Rounded (l'.map (rifflePassTV 50)) L')
    (tv : planTV far52 L L' ≤ ε) (time : (resting 52 50 r rs).time reference 52 0 = U) :
    ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays 50 52 0 0 ∧ as.tv 52 0 0 ≤ ε ∧
      as.time reference 52 0 = U :=
  ⟨_, _, h, (resting_tv_le l l' split (by norm_num) (by norm_num) h).trans
    (Rat.cast_le.mpr ((planTV_mono far52_above hn hl hl' (by simpa using len)).trans tv)), time⟩

/-! ### The plans -/

theorem fifty_two_hundredth : Between 52 (1 / 100) 22 126 := by
  obtain ⟨h12, -, h14, -, -, -⟩ := passes_50
  exact ⟨resting_reach (n := 2) [12] [14, 12] rfl rfl
    ⟨by decide +kernel, by decide +kernel⟩ chain_52.2.1
    (.cons (rest_le h12) .nil)
    (.cons (rest_le h14) (.cons (rest_le h12) .nil))
    (by decide +kernel) (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_52 h hε⟩

theorem fifty_two_thousandth : Between 52 (1 / 1000) 22 178 := by
  obtain ⟨h12, -, -, h15, -, -⟩ := passes_50
  exact ⟨resting_reach (n := 3) [12, 15] [15, 12] rfl rfl
    ⟨by decide +kernel, by decide +kernel⟩ chain_52.2.2
    (.cons (rest_le h12) (.cons (rest_le h15) .nil))
    (.cons (rest_le h15) (.cons (rest_le h12) .nil))
    (by decide +kernel) (by decide +kernel), fun _ _ _ _ _ _ h hε => 
      time_ge_52 h (hε.trans (Rat.cast_le.mpr (by norm_num)))⟩

theorem ninety_nine_hundredth : Between 99 (1 / 100) 45 290 := by
  obtain ⟨-, -, -, h15, -, -⟩ := passes_50
  obtain ⟨-, k15, -⟩ := passes_49
  exact ⟨two_piles_reach (n := 2) [] [(15, 15), (15, 15), (15, 15)] rfl rfl (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ (far99_above chain_99) chain_99.1
    .nil
    (.cons (phase_le (by norm_num) h15 k15) (.cons (phase_le (by norm_num) h15 k15) (.cons (phase_le (by norm_num) h15 k15) .nil)))
    (by decide +kernel) (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_99' h hε⟩

theorem ninety_nine_thousandth : Between 99 (1 / 1000) 51 400 := by
  obtain ⟨-, h13, -, -, -, h18⟩ := passes_50
  obtain ⟨k13, -, k18⟩ := passes_49
  exact ⟨two_piles_reach (n := 3) [(13, 13)] [(18, 18), (18, 18), (13, 13)] rfl rfl (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ (far99_above chain_99) chain_99.2
    (.cons (phase_le (by norm_num) h13 k13) .nil)
    (.cons (phase_le (by norm_num) h18 k18) (.cons (phase_le (by norm_num) h18 k18) (.cons (phase_le (by norm_num) h13 k13) .nil)))
    (by decide +kernel) (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_99 h hε⟩

theorem hundred_hundredth : Between 100 (1 / 100) 45 293 := by
  obtain ⟨-, -, -, h15, h16, -⟩ := passes_50
  exact ⟨two_piles_reach (n := 2) [] [(15, 15), (15, 15), (15, 16)] rfl rfl (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ (far99_above chain_100) chain_100.1
    .nil
    (.cons (phase_le (by norm_num) h15 h15) (.cons (phase_le (by norm_num) h15 h15) (.cons (phase_le (by norm_num) h15 h16) .nil)))
    (by decide +kernel) (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_100' h hε⟩

theorem hundred_thousandth : Between 100 (1 / 1000) 51 400 := by
  obtain ⟨-, h13, -, -, -, h18⟩ := passes_50
  exact ⟨two_piles_reach (n := 3) [(13, 13)] [(18, 18), (18, 18), (13, 13)] rfl rfl (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ (far99_above chain_100) chain_100.2
    (.cons (phase_le (by norm_num) h13 h13) .nil)
    (.cons (phase_le (by norm_num) h18 h18) (.cons (phase_le (by norm_num) h18 h18) (.cons (phase_le (by norm_num) h13 h13) .nil)))
    (by decide +kernel) (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_100 h hε⟩

end Shufflemath.HumanTime
