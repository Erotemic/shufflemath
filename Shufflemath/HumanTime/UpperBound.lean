module

public import Shufflemath.HumanTime.Headline
public import Shufflemath.HumanTime.TwoPiles
public import Shufflemath.HumanTime.PackedChain

@[expose] public section

/-!
# 99 and 100 cards, both directions

Riffle two piles and exchange 25 cards (52 cards are in `FiftyTwo.lean`).  Two routes reach 1/100 and three reach 1/1000.  The kernel
evaluates every distance itself.
-/

namespace Shufflemath.HumanTime

open FiniteDeck

/-- The script `as` is legal, comes within `ε` of uniform, and takes `k`: passes, cuts, stacks, carries. -/
def Script.Reaches {p : ℕ} (as : Script (Fin (p + 1))) (cap n : ℕ) (ε : ℚ) (k : ℕ × ℕ × ℕ × ℕ) : Prop :=
  as.Plays cap n 0 0 ∧ as.tv n 0 0 ≤ ε ∧ as.total Action.tally (newView n 0) = k

/-- Some script does. -/
def Reaches (cap n : ℕ) (ε : ℚ) (k : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Reaches cap n ε k

lemma total_tally {ι : Type*} [DecidableEq ι] [Fintype ι] [LT ι] [DecidableLT ι] (as : Script ι)
    (D : ι → List (Option ℕ)) : as.total Action.tally D = (as.total Action.passCount D,
      as.total Action.cutCount D, as.total Action.stackCount D, as.total Action.carryCount D) := by
  induction as generalizing D with
  | nil => rfl
  | cons a as ih => simp only [Script.total, ih]; rfl

/-- One script for all constant prices. -/
theorem Reaches.time {cap n : ℕ} {ε : ℚ} {R C S M : ℕ} (h : Reaches cap n ε (R, C, S, M)) :
    ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays cap n 0 0 ∧ as.tv n 0 0 ≤ ε ∧
      ∀ ρ x y c, as.time (constant ρ x y c) n 0 = ρ * R + x * C + y * S + c * M := by
  obtain ⟨p, as, h1, h2, h3⟩ := h
  rw [total_tally] at h3
  simp only [Prod.mk.injEq] at h3
  exact ⟨p, as, h1, h2, fun ρ x y c => by
    rw [Script.time, time_constant, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]⟩

/-- Under the reference prices with piles of at most 50 cards, and whatever carrying a packet costs:
one legal script gets within `ε` of uniform in `U` seconds and `M` carries, and none takes less than
`L` seconds. -/
def Between (n : ℕ) (ε L U : ℚ) (M : ℕ) : Prop :=
  (∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays 50 n 0 0 ∧ as.tv n 0 0 ≤ ε ∧
    ∀ c, as.time (reference c) n 0 = U + c * M) ∧
  ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (as : Script ι) (r r' : ι) (c : ℚ), 0 ≤ c →
    as.Plays 50 n r r' → as.tv n r r' ≤ ε → L ≤ as.time (reference c) n r

lemma Reaches.between {n : ℕ} {ε L U : ℚ} {R C S M : ℕ} (h : Reaches 50 n ε (R, C, S, M))
    (hU : (3 * R + 2 * C + 2 * S : ℚ) = U)
    (low : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (as : Script ι) (r r' : ι) (c : ℚ), 0 ≤ c →
      as.Plays 50 n r r' → as.tv n r r' ≤ ε → L ≤ as.time (reference c) n r) :
    Between n ε L U M := by
  obtain ⟨p, as, h1, h2, h3⟩ := h.time
  exact ⟨⟨p, as, h1, h2, fun c => by rw [h3, ← hU]⟩, low⟩

/-- `x` bounds both errors of `r` passes over `s` cards. -/
def Covers (s : ℕ) (v : ℚ) (x : ℚ × ℚ) (r : ℕ) : Prop := rifflePassTV s r ≤ x.1 ∧ slicedTV s v r ≤ x.2

instance (s : ℕ) (v : ℚ) (x : ℚ × ℚ) (r : ℕ) : Decidable (Covers s v x r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Rounded-up errors of `r` passes over 50 cards: in full, and in two slices of uniform order. -/
def pile50 : ℕ → ℚ × ℚ
  | 8 => (1582416 / 10000000, 462735 / 10000000)
  | 9 => (806696 / 10000000, 137884 / 10000000)
  | 10 => (405324 / 10000000, 44761 / 10000000)
  | 11 => (202910 / 10000000, 16284 / 10000000)
  | 12 => (101486 / 10000000, 6615 / 10000000)
  | 13 => (50747 / 10000000, 2926 / 10000000)
  | 14 => (25374 / 10000000, 1368 / 10000000)
  | 15 => (12688 / 10000000, 660 / 10000000)
  | _ => (1, 1)

lemma pile50_ok : ∀ r ∈ [8, 9, 10, 11, 12, 13, 14, 15], Covers 50 (1 / 6) (pile50 r) r := by
  simp only [Covers, rifflePassTV, localTVNum, eulerianCounts_eq, slicedTV, secondOrder, labelFiberNum,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Rounded-up errors of `r` passes over 49 cards: in full, and in two slices of uniform order. -/
def pile49 : ℕ → ℚ × ℚ
  | 8 => (1564519 / 10000000, 439971 / 10000000)
  | 9 => (778060 / 10000000, 128686 / 10000000)
  | 10 => (386192 / 10000000, 41885 / 10000000)
  | 11 => (192169 / 10000000, 15431 / 10000000)
  | 12 => (95826 / 10000000, 6351 / 10000000)
  | 13 => (47846 / 10000000, 2834 / 10000000)
  | 14 => (23906 / 10000000, 1332 / 10000000)
  | 15 => (11949 / 10000000, 645 / 10000000)
  | _ => (1, 1)

lemma pile49_ok : ∀ r ∈ [8, 9, 10, 11, 12, 13, 14, 15], Covers 49 (1 / 6) (pile49 r) r := by
  simp only [Covers, rifflePassTV, localTVNum, eulerianCounts_eq, slicedTV, secondOrder, labelFiberNum,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Distances of the ideal chain after each number of exchanges, rounded up. -/
def far99 : ℕ → ℚ
  | 2 => 24842 / 10000000
  | 3 => 258 / 10000000
  | _ => 1

/-- `chain_le`, for a bound given as one number. -/
lemma chain_below {N m k W X : ℕ} {q : ℚ} (hm : m ≤ N) (hk : k ≤ min m (N - m)) (hq : 0 ≤ q)
    (h : ChainBelow N m k W X q.num.toNat q.den) : exchangeChainTV N m k X ≤ q := by
  refine (chain_le hm hk q.den_pos h).trans (le_of_eq ?_)
  have e : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  rw [show ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) by exact_mod_cast e, Rat.num_div_den]

lemma chain_99 : exchangeChainTV 99 50 25 2 ≤ far99 2 ∧ exchangeChainTV 99 50 25 3 ≤ far99 3 := by
  constructor <;> exact chain_below (W := 2 ^ 400) (by norm_num) (by norm_num)
    (by norm_num [far99]) (by decide +kernel)

lemma chain_100 : exchangeChainTV 100 50 25 2 ≤ far99 2 ∧
    exchangeChainTV 100 50 25 3 ≤ far99 3 := by
  constructor <;> exact chain_below (W := 2 ^ 400) (by norm_num) (by norm_num)
    (by norm_num [far99]) (by decide +kernel)

/-- `Q` rounds `q` up, or says nothing. -/
def Above (q Q : ℕ → ℚ) : Prop := ∀ n, 0 ≤ q n ∧ (q n ≤ Q n ∨ Q n = 1)

lemma far_nonneg (N m k n : ℕ) : 0 ≤ far N m k n := by
  cases n with
  | zero => exact zero_le_one
  | succ n =>
    unfold far exchangeChainTV vectorTV
    positivity

lemma far99_above {N : ℕ} (h : exchangeChainTV N 50 25 2 ≤ far99 2 ∧
    exchangeChainTV N 50 25 3 ≤ far99 3) : Above (far N 50 25) far99
  | 2 => ⟨far_nonneg .., .inl h.1⟩
  | 3 => ⟨far_nonneg .., .inl h.2⟩
  | 0 | 1 | _ + 4 => ⟨far_nonneg .., .inr rfl⟩

/-! ### Rounding up the inputs of `planTV` -/

lemma reach_le {q Q : ℕ → ℚ} (h : Above q Q) : ∀ n, 0 ≤ reach q n ∧ reach q n ≤ reach Q n
  | 0 => ⟨zero_le_one, le_rfl⟩
  | n + 1 => by
    refine ⟨le_min zero_le_one (mul_nonneg zero_le_two (h n).1), ?_⟩
    rcases (h n).2 with l | l
    · exact min_le_min_left _ (by linarith)
    · rw [reach, reach, l]; exact (min_le_left _ _).trans (by norm_num)

/-- `E` bounds the two errors `e`. -/
def Below (e E : ℚ × ℚ) : Prop := (0 ≤ e.1 ∧ e.1 ≤ E.1) ∧ 0 ≤ e.2 ∧ e.2 ≤ E.2

section

variable {ρ : Type*} {q Q : ℕ → ℚ} (h : Above q Q) {e E : ρ → ℚ × ℚ}

include h

lemma drift_mono : ∀ (l : List ρ) (n : ℕ), (∀ r ∈ l, Below (e r) (E r)) →
    0 ≤ drift q n (l.map e) ∧ drift q n (l.map e) ≤ drift Q n (l.map E)
  | [], _, _ => ⟨le_rfl, le_rfl⟩
  | r :: l, n, b => by
    have b' := fun r hr => b r (.tail _ hr)
    have next := drift_mono l (n + 1) b'
    have rest := drift_mono l 0 b'
    have far := reach_le h l.length
    have a := reach_le h n
    obtain ⟨c, c'⟩ := b r (.head _)
    have s0 : 0 ≤ sight q (l.map e) := le_min zero_le_one (by rw [List.length_map]; linarith)
    have s : sight q (l.map e) ≤ sight Q (l.map E) := by
      unfold sight
      rw [List.length_map, List.length_map]
      exact min_le_min_left _ (by linarith)
    simp only [List.map_cons, drift_cons]
    split_ifs
    · exact ⟨add_nonneg (mul_nonneg c.1 s0) next.1,
        add_le_add (mul_le_mul c.2 s s0 (c.1.trans c.2)) next.2⟩
    · exact ⟨add_nonneg (mul_nonneg (mul_nonneg a.1 c'.1) s0) next.1,
        add_le_add (mul_le_mul (mul_le_mul a.2 c'.2 c'.1 (a.1.trans a.2)) s s0
          (mul_nonneg (a.1.trans a.2) (c'.1.trans c'.2))) next.2⟩

lemma planTV_mono (l : List ρ) (hn : q (l.length - 1) ≤ Q (l.length - 1))
    (b : ∀ r ∈ l, Below (e r) (E r)) : planTV q (l.map e) ≤ planTV Q (l.map E) := by
  rw [planTV, planTV, List.length_map, List.length_map]
  exact add_le_add hn (drift_mono h l 0 b).2

end

lemma pass_nonneg {s : ℕ} (hs : 0 < s) (r : ℕ) : 0 ≤ rifflePassTV s r := by
  rw [rifflePassTV_eq_tv s hs r]; exact Dist.tv_nonneg _ _

lemma sliced_nonneg (s : ℕ) {v : ℚ} (hv : 0 ≤ v) (r : ℕ) : 0 ≤ slicedTV s v r := by
  unfold slicedTV; positivity

lemma two_piles_reach {N : ℕ} {r : ℕ × ℕ} {rs : List (ℕ × ℕ)}
    {A B : ℕ → ℚ × ℚ} {as bs : List ℕ} {ε : ℚ} {t : ℕ × ℕ × ℕ × ℕ}
    (hN : 50 < N) (hk : 25 ≤ N - 50)
    (ha : ∀ r ∈ as, Covers 50 (1 / 6) (A r) r) (hb : ∀ r ∈ bs, Covers (N - 50) (1 / 6) (B r) r)
    (v : Junction 25 (N - 50 - 25) (1 / 6)) (q : Above (far N 50 25) far99) 
    (hn : far N 50 25 rs.length ≤ far99 rs.length)
    (h : (twoPiles 50 25 r rs).Plays 50 N 0 0)
    (mem : ∀ x ∈ r :: rs, x.1 ∈ as ∧ x.2 ∈ bs)
    (tv : planTV far99 ((r :: rs).map fun r => A r.1 + B r.2) ≤ ε)
    (time : (twoPiles 50 25 r rs).total Action.tally (newView N 0) = t) : (twoPiles 50 25 r rs).Reaches 50 N ε t := by
  refine ⟨h, (twoPiles_tv_le hN (by norm_num) (by norm_num) (by norm_num) hk
    (by decide +kernel) v h).trans (Rat.cast_le.mpr ((planTV_mono q (r :: rs) hn fun r hr => ?_).trans tv)), time⟩
  have a := ha _ (mem r hr).1
  have b := hb _ (mem r hr).2
  exact ⟨⟨add_nonneg (pass_nonneg (by norm_num) _) (pass_nonneg (by omega) _), add_le_add a.1 b.1⟩,
    add_nonneg (sliced_nonneg _ (by norm_num) _) (sliced_nonneg _ (by norm_num) _), add_le_add a.2 b.2⟩

/-! ### The plans -/

def ninety_nine_hundredth_plan : Script (Fin 4) := twoPiles 50 25 (15, 15) [(12, 11), (12, 11)]

theorem ninety_nine_hundredth_reached : ninety_nine_hundredth_plan.Reaches 50 99 (1 / 100) (76, 5, 5, 2) :=
  two_piles_reach (r := (15, 15)) (rs := [(12, 11), (12, 11)]) (by norm_num)
    (by norm_num) pile50_ok pile49_ok (by decide +kernel) (far99_above chain_99) chain_99.1
    ⟨by decide +kernel, by decide +kernel⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem ninety_nine_hundredth : Between 99 (1 / 100) 55 248 2 :=
  Reaches.between ⟨_, _, ninety_nine_hundredth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_99' hc h hε

def ninety_nine_thousandth_plan : Script (Fin 4) := twoPiles 50 25 (13, 13) [(14, 14), (14, 14), (10, 10)]

theorem ninety_nine_thousandth_reached : ninety_nine_thousandth_plan.Reaches 50 99 (1 / 1000) (102, 7, 7, 3) :=
  two_piles_reach (r := (13, 13)) (rs := [(14, 14), (14, 14), (10, 10)]) (by norm_num)
    (by norm_num) pile50_ok pile49_ok (by decide +kernel) (far99_above chain_99) chain_99.2
    ⟨by decide +kernel, by decide +kernel⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem ninety_nine_thousandth : Between 99 (1 / 1000) 55 334 3 :=
  Reaches.between ⟨_, _, ninety_nine_thousandth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_99 hc h hε

def hundred_hundredth_plan : Script (Fin 4) := twoPiles 50 25 (15, 15) [(11, 11), (12, 12)]

theorem hundred_hundredth_reached : hundred_hundredth_plan.Reaches 50 100 (1 / 100) (76, 5, 5, 2) :=
  two_piles_reach (r := (15, 15)) (rs := [(11, 11), (12, 12)]) (by norm_num)
    (by norm_num) pile50_ok pile50_ok (by decide +kernel) (far99_above chain_100) chain_100.1
    ⟨by decide +kernel, by decide +kernel⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem hundred_hundredth : Between 100 (1 / 100) 55 248 2 :=
  Reaches.between ⟨_, _, hundred_hundredth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_100' hc h hε

def hundred_thousandth_plan : Script (Fin 4) := twoPiles 50 25 (13, 13) [(14, 14), (14, 14), (10, 10)]

theorem hundred_thousandth_reached : hundred_thousandth_plan.Reaches 50 100 (1 / 1000) (102, 7, 7, 3) :=
  two_piles_reach (r := (13, 13)) (rs := [(14, 14), (14, 14), (10, 10)]) (by norm_num)
    (by norm_num) pile50_ok pile50_ok (by decide +kernel) (far99_above chain_100) chain_100.2
    ⟨by decide +kernel, by decide +kernel⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem hundred_thousandth : Between 100 (1 / 1000) 55 334 3 :=
  Reaches.between ⟨_, _, hundred_thousandth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_100 hc h hε

def ninety_nine_third_plan : Script (Fin 4) := twoPiles 50 25 (10, 9) [(8, 8), (8, 8)]

theorem ninety_nine_third_reached : ninety_nine_third_plan.Reaches 50 99 (1 / 3) (51, 5, 5, 2) :=
  two_piles_reach (r := (10, 9)) (rs := [(8, 8), (8, 8)]) (by norm_num)
    (by norm_num) pile50_ok pile49_ok (by decide +kernel) (far99_above chain_99) chain_99.1
    ⟨by decide +kernel, by decide +kernel⟩ (by decide) (by decide +kernel) (by decide +kernel)

def ninety_nine_tenth_plan : Script (Fin 4) := twoPiles 50 25 (11, 11) [(9, 9), (9, 9)]

theorem ninety_nine_tenth_reached : ninety_nine_tenth_plan.Reaches 50 99 (1 / 10) (58, 5, 5, 2) :=
  two_piles_reach (r := (11, 11)) (rs := [(9, 9), (9, 9)]) (by norm_num)
    (by norm_num) pile50_ok pile49_ok (by decide +kernel) (far99_above chain_99) chain_99.1
    ⟨by decide +kernel, by decide +kernel⟩ (by decide) (by decide +kernel) (by decide +kernel)

def hundred_third_plan : Script (Fin 4) := twoPiles 50 25 (10, 9) [(8, 8), (8, 8)]

theorem hundred_third_reached : hundred_third_plan.Reaches 50 100 (1 / 3) (51, 5, 5, 2) :=
  two_piles_reach (r := (10, 9)) (rs := [(8, 8), (8, 8)]) (by norm_num)
    (by norm_num) pile50_ok pile50_ok (by decide +kernel) (far99_above chain_100) chain_100.1
    ⟨by decide +kernel, by decide +kernel⟩ (by decide) (by decide +kernel) (by decide +kernel)

def hundred_tenth_plan : Script (Fin 4) := twoPiles 50 25 (11, 11) [(9, 9), (9, 9)]

theorem hundred_tenth_reached : hundred_tenth_plan.Reaches 50 100 (1 / 10) (58, 5, 5, 2) :=
  two_piles_reach (r := (11, 11)) (rs := [(9, 9), (9, 9)]) (by norm_num)
    (by norm_num) pile50_ok pile50_ok (by decide +kernel) (far99_above chain_100) chain_100.1
    ⟨by decide +kernel, by decide +kernel⟩ (by decide) (by decide +kernel) (by decide +kernel)

/-- **99 cards within 1/3**, the standard of seven riffles for 52. -/
theorem ninety_nine_third : Between 99 (1 / 3) 49 173 2 :=
  Reaches.between ⟨_, _, ninety_nine_third_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_third_99 hc h hε

/-- **99 cards within 1/10.** -/
theorem ninety_nine_tenth : Between 99 (1 / 10) 49 194 2 :=
  Reaches.between ⟨_, _, ninety_nine_tenth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε =>
    time_ge_third_99 hc h (hε.trans (Rat.cast_le.mpr (by norm_num)))

/-- **100 cards within 1/3**, the standard of seven riffles for 52. -/
theorem hundred_third : Between 100 (1 / 3) 49 173 2 :=
  Reaches.between ⟨_, _, hundred_third_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_third_100 hc h hε

/-- **100 cards within 1/10.** -/
theorem hundred_tenth : Between 100 (1 / 10) 49 194 2 :=
  Reaches.between ⟨_, _, hundred_tenth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε =>
    time_ge_third_100 hc h (hε.trans (Rat.cast_le.mpr (by norm_num)))

end Shufflemath.HumanTime
