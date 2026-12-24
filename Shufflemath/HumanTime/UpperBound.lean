module

public import Shufflemath.HumanTime.Headline
public import Shufflemath.HumanTime.RestingPile
public import Shufflemath.HumanTime.PackedChain

@[expose] public section

/-!
# 52, 99 and 100 cards, both directions

52 cards: riffle 50 and exchange the two resting cards.  99 and 100 cards: riffle two
piles and exchange 25 cards.  Two routes reach 1/100 and three reach 1/1000.  The kernel
evaluates every distance itself.
-/

namespace Shufflemath.HumanTime

open FiniteDeck

/-- **Price-free.**  Some legal script, riffling at most `cap` cards at once, brings `n` cards within
`ε` of uniform by `k = (R, C, S, M)`: `R` passes, `C` cuts, `S` stacks and `M` carried packets. -/
def Reaches (cap n : ℕ) (ε : ℚ) (k : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays cap n 0 0 ∧ as.tv n 0 0 ≤ ε ∧
    as.total Action.tally (newView n 0) = k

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

/-- Rounded-up errors of `r` passes over 50 cards: in full, and when all but two are a slice of uniform order. -/
def resting50 : ℕ → ℚ × ℚ
  | 10 => (405324 / 10000000, 125124 / 10000000)
  | 12 => (101486 / 10000000, 26706 / 10000000)
  | 13 => (50747 / 10000000, 12971 / 10000000)
  | 14 => (25374 / 10000000, 6390 / 10000000)
  | 15 => (12688 / 10000000, 3172 / 10000000)
  | _ => (1, 1)

lemma resting50_ok : ∀ r ∈ [10, 12, 13, 14, 15], Covers 50 (33 / 40) (resting50 r) r := by
  simp only [Covers, rifflePassTV, localTVNum, slicedTV, secondOrder, labelFiberNum,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Rounded-up errors of `r` passes over 50 cards: in full, and in two slices of uniform order. -/
def pile50 : ℕ → ℚ × ℚ
  | 10 => (405324 / 10000000, 44761 / 10000000)
  | 11 => (202910 / 10000000, 16284 / 10000000)
  | 12 => (101486 / 10000000, 6615 / 10000000)
  | 14 => (25374 / 10000000, 1368 / 10000000)
  | 15 => (12688 / 10000000, 660 / 10000000)
  | _ => (1, 1)

lemma pile50_ok : ∀ r ∈ [10, 11, 12, 14, 15], Covers 50 (1 / 6) (pile50 r) r := by
  simp only [Covers, rifflePassTV, localTVNum, slicedTV, secondOrder, labelFiberNum,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Rounded-up errors of `r` passes over 49 cards: in full, and in two slices of uniform order. -/
def pile49 : ℕ → ℚ × ℚ
  | 10 => (386192 / 10000000, 41885 / 10000000)
  | 11 => (192169 / 10000000, 15431 / 10000000)
  | 12 => (95826 / 10000000, 6351 / 10000000)
  | 14 => (23906 / 10000000, 1332 / 10000000)
  | 15 => (11949 / 10000000, 645 / 10000000)
  | _ => (1, 1)

lemma pile49_ok : ∀ r ∈ [10, 11, 12, 14, 15], Covers 49 (1 / 6) (pile49 r) r := by
  simp only [Covers, rifflePassTV, localTVNum, slicedTV, secondOrder, labelFiberNum,
    Nat.choose_eq_descFactorial_div_factorial]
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

/-- `chain_le`, for a bound given as one number. -/
lemma chain_below {N m k W X : ℕ} {q : ℚ} (hm : m ≤ N) (hk : k ≤ min m (N - m)) (hq : 0 ≤ q)
    (h : ChainBelow N m k W X q.num.toNat q.den) : exchangeChainTV N m k X ≤ q := by
  refine (chain_le hm hk q.den_pos h).trans (le_of_eq ?_)
  have e : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  rw [show ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) by exact_mod_cast e, Rat.num_div_den]

lemma chain_52 : exchangeChainTV 52 50 2 1 ≤ far52 1 ∧ exchangeChainTV 52 50 2 2 ≤ far52 2 ∧
    exchangeChainTV 52 50 2 3 ≤ far52 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> exact chain_below (W := 2 ^ 100) (by norm_num) (by norm_num)
    (by norm_num [far52]) (by decide +kernel)

lemma chain_99 : exchangeChainTV 99 50 25 2 ≤ far99 2 ∧ exchangeChainTV 99 50 25 3 ≤ far99 3 := by
  constructor <;> exact chain_below (W := 2 ^ 400) (by norm_num) (by norm_num)
    (by norm_num [far99]) (by decide +kernel)

lemma chain_100 : exchangeChainTV 100 50 25 2 ≤ far99 2 ∧
    exchangeChainTV 100 50 25 3 ≤ far99 3 := by
  constructor <;> exact chain_below (W := 2 ^ 400) (by norm_num) (by norm_num)
    (by norm_num [far99]) (by decide +kernel)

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

lemma reach_le {q Q : ℕ → ℚ} (h : Above q Q) : ∀ n, 0 ≤ reach Q n ∧ reach q n ≤ reach Q n
  | 0 => ⟨zero_le_one, le_rfl⟩
  | n + 1 => by
    refine ⟨le_min zero_le_one (mul_nonneg zero_le_two (h n).1), ?_⟩
    rcases (h n).2 with l | l
    · exact min_le_min_left _ (by linarith)
    · rw [reach, reach, l]; exact (min_le_left _ _).trans (by norm_num)

section

variable {ρ : Type*} {q Q : ℕ → ℚ} (h : Above q Q) {e e' : ρ → ℚ} {E : ρ → ℚ × ℚ}

/-- `E r` bounds the two errors of phase `r`. -/
def Below (e e' : ρ → ℚ) (E : ρ → ℚ × ℚ) (r : ρ) : Prop :=
  (0 ≤ e r ∧ e r ≤ (E r).1) ∧ 0 ≤ e' r ∧ e' r ≤ (E r).2

lemma sum_mono : ∀ l : List ρ, (∀ r ∈ l, Below e e' E r) →
    0 ≤ (l.map e).sum ∧ (l.map e).sum ≤ (l.map fun r => (E r).1).sum
  | [], _ => by simp
  | r :: l, b => by
    have ih := sum_mono l fun r hr => b r (.tail _ hr)
    have := (b r (.head _)).1
    simp only [List.map_cons, List.sum_cons]
    constructor <;> linarith

include h

lemma early_mono (n : ℕ) {x X : ℚ} (hx : 0 ≤ x ∧ x ≤ X) : ∀ l : List ρ,
    (∀ r ∈ l, Below e e' E r) → early q n x (l.map e) ≤ early Q n X (l.map fun r => (E r).1)
  | [], _ => le_rfl
  | r :: l, b => by
    have a := reach_le h (l.length + n)
    have c := (b r (.head _)).1
    simp only [List.map_cons, early, List.length_map]
    exact add_le_add (mul_le_mul (by linarith) c.2 c.1 (by linarith))
      (early_mono n hx l fun r hr => b r (.tail _ hr))

lemma late_mono : ∀ (l : List ρ) (n : ℕ), (∀ r ∈ l, Below e e' E r) →
    late q n (l.map fun r => (e r, e' r)) ≤ late Q n (l.map E)
  | [], n, _ => by cases n <;> exact le_rfl
  | r :: l, n, b => by
    have c := b r (.head _)
    have ih := late_mono l (n + 1) fun r hr => b r (.tail _ hr)
    cases n with
    | zero => exact add_le_add c.1.2 ih
    | succ n =>
      have a := reach_le h (n + 1)
      exact add_le_add (mul_le_mul a.2 c.2.2 c.2.1 a.1) ih

lemma planTV_mono {n : ℕ} (hn : q n ≤ Q n) (l l' : List ρ) (len : l.length + l'.length - 1 = n)
    (b : ∀ r ∈ l ++ l', Below e e' E r) :
    planTV q (l.map e) (l'.map fun r => (e r, e' r)) ≤
      planTV Q (l.map fun r => (E r).1) (l'.map E) := by
  have b1 := fun r hr => b r (List.mem_append_left l' hr)
  have b2 := fun r hr => b r (List.mem_append_right l hr)
  simp only [planTV, List.length_map, List.map_map, Function.comp_def, len]
  exact add_le_add (add_le_add hn (early_mono h _ (sum_mono l' b2) l b1)) (late_mono h l' _ b2)

end

lemma pass_nonneg {s : ℕ} (hs : 0 < s) (r : ℕ) : 0 ≤ rifflePassTV s r := by
  rw [rifflePassTV_eq_tv s hs r]; exact Dist.tv_nonneg _ _

lemma sliced_nonneg (s : ℕ) {v : ℚ} (hv : 0 ≤ v) (r : ℕ) : 0 ≤ slicedTV s v r := by
  unfold slicedTV; positivity

lemma two_piles_reach {N n : ℕ} {r : ℕ × ℕ} {rs : List (ℕ × ℕ)} (l l' : List (ℕ × ℕ))
    {A B : ℕ → ℚ × ℚ} {as bs : List ℕ} {ε : ℚ} {t : ℕ × ℕ × ℕ × ℕ}
    (split : r :: rs = l ++ l') (len : l.length + l'.length - 1 = n) (hN : 50 < N) (hk : 25 ≤ N - 50)
    (ha : ∀ r ∈ as, Covers 50 (1 / 6) (A r) r) (hb : ∀ r ∈ bs, Covers (N - 50) (1 / 6) (B r) r)
    (v : Junction 25 (N - 50 - 25) (1 / 6)) (q : Above (far N 50 25) far99) (hn : far N 50 25 n ≤ far99 n)
    (h : (twoPiles 50 25 r rs).Plays 50 N 0 0)
    (mem : ∀ r ∈ l ++ l', r.1 ∈ as ∧ r.2 ∈ bs)
    (tv : planTV far99 (l.map fun r => (A r.1 + B r.2).1) (l'.map fun r => A r.1 + B r.2) ≤ ε)
    (time : (twoPiles 50 25 r rs).total Action.tally (newView N 0) = t) : Reaches 50 N ε t := by
  refine ⟨_, _, h, (twoPiles_tv_le l l' split hN (by norm_num) (by norm_num) (by norm_num) hk
    (by decide +kernel) v h).trans (Rat.cast_le.mpr ((planTV_mono q hn l l' len fun r hr => ?_).trans tv)), time⟩
  have a := ha _ (mem r hr).1
  have b := hb _ (mem r hr).2
  exact ⟨⟨add_nonneg (pass_nonneg (by norm_num) _) (pass_nonneg (by omega) _), add_le_add a.1 b.1⟩,
    add_nonneg (sliced_nonneg _ (by norm_num) _) (sliced_nonneg _ (by norm_num) _), add_le_add a.2 b.2⟩

lemma resting_reach {n r : ℕ} {rs : List ℕ} (l l' : List ℕ) {ε : ℚ} {t : ℕ × ℕ × ℕ × ℕ}
    (split : r :: rs = l ++ l') (len : l.length + l'.length - 1 = n)
    (hn : far 52 50 2 n ≤ far52 n) (h : (resting 52 50 r rs).Plays 50 52 0 0)
    (mem : ∀ r ∈ l ++ l', r ∈ [10, 12, 13, 14, 15])
    (tv : planTV far52 (l.map fun r => (resting50 r).1) (l'.map resting50) ≤ ε)
    (time : (resting 52 50 r rs).total Action.tally (newView 52 0) = t) : Reaches 50 52 ε t := by
  refine ⟨_, _, h, (resting_tv_le l l' split (by norm_num) (by norm_num) rfl
    (by norm_num) (v := 33 / 40) (by norm_num) (by norm_num) h).trans
    (Rat.cast_le.mpr ((planTV_mono far52_above hn l l' len fun r hr => ?_).trans tv)), time⟩
  have a := resting50_ok _ (mem r hr)
  exact ⟨⟨pass_nonneg (by norm_num) _, a.1⟩, sliced_nonneg _ (by norm_num) _, a.2⟩

/-! ### The plans -/

theorem fifty_two_hundredth_reached : Reaches 50 52 (1 / 100) (35, 3, 3, 2) :=
  resting_reach (n := 2) [12] [13, 10] rfl rfl chain_52.2.1 ⟨by decide +kernel, by decide +kernel⟩ (by decide)
    (by decide +kernel) (by decide +kernel)

theorem fifty_two_hundredth : Between 52 (1 / 100) 30 117 2 :=
  fifty_two_hundredth_reached.between (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_52 hc h hε

theorem fifty_two_thousandth_reached : Reaches 50 52 (1 / 1000) (52, 4, 4, 3) :=
  resting_reach (n := 3) [14] [15, 13, 10] rfl rfl chain_52.2.2 ⟨by decide +kernel, by decide +kernel⟩ (by decide)
    (by decide +kernel) (by decide +kernel)

theorem fifty_two_thousandth : Between 52 (1 / 1000) 30 172 3 :=
  fifty_two_thousandth_reached.between (by norm_num) fun _ _ _ _ _ _ _ hc h hε => 
    time_ge_52 hc h (hε.trans (Rat.cast_le.mpr (by norm_num)))

theorem ninety_nine_hundredth_reached : Reaches 50 99 (1 / 100) (76, 5, 5, 3) :=
  two_piles_reach (n := 2) [] [(15, 15), (12, 11), (12, 11)] rfl rfl (by norm_num)
    (by norm_num) pile50_ok pile49_ok (by decide +kernel) (far99_above chain_99) chain_99.1
    ⟨by decide +kernel, by decide +kernel⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem ninety_nine_hundredth : Between 99 (1 / 100) 51 248 3 :=
  ninety_nine_hundredth_reached.between (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_99' hc h hε

theorem ninety_nine_thousandth_reached : Reaches 50 99 (1 / 1000) (107, 7, 7, 4) :=
  two_piles_reach (n := 3) [(15, 15)] [(14, 14), (14, 14), (11, 10)] rfl rfl (by norm_num)
    (by norm_num) pile50_ok pile49_ok (by decide +kernel) (far99_above chain_99) chain_99.2
    ⟨by decide +kernel, by decide +kernel⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem ninety_nine_thousandth : Between 99 (1 / 1000) 51 349 4 :=
  ninety_nine_thousandth_reached.between (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_99 hc h hε

theorem hundred_hundredth_reached : Reaches 50 100 (1 / 100) (76, 5, 5, 3) :=
  two_piles_reach (n := 2) [] [(15, 15), (11, 11), (12, 12)] rfl rfl (by norm_num)
    (by norm_num) pile50_ok pile50_ok (by decide +kernel) (far99_above chain_100) chain_100.1
    ⟨by decide +kernel, by decide +kernel⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem hundred_hundredth : Between 100 (1 / 100) 51 248 3 :=
  hundred_hundredth_reached.between (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_100' hc h hε

theorem hundred_thousandth_reached : Reaches 50 100 (1 / 1000) (107, 7, 7, 4) :=
  two_piles_reach (n := 3) [(15, 15)] [(14, 14), (14, 14), (10, 11)] rfl rfl (by norm_num)
    (by norm_num) pile50_ok pile50_ok (by decide +kernel) (far99_above chain_100) chain_100.2
    ⟨by decide +kernel, by decide +kernel⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem hundred_thousandth : Between 100 (1 / 1000) 51 349 4 :=
  hundred_thousandth_reached.between (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_100 hc h hε

end Shufflemath.HumanTime
