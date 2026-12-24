module

public import Shufflemath.HumanTime.Halving
public import Shufflemath.HumanTime.UpperBound

@[expose] public section

/-!
# 200 cards, both directions

Shuffle two halves of 100 cards by riffling and exchanging, exchange 50 cards between the
halves, and repeat: `halving_shuffles` over `riffled_halves`.  Two exchanges of 50 reach 1/100
and three reach 1/1000.  The planner has much faster scripts (756 s and 876 s), whose
proof still lacks the mixing rate of a route between four piles.
-/

namespace Shufflemath.HumanTime

open FiniteDeck

/-- Rounded-up errors of `r` passes over 50 cards: in full, and in two slices of uniform order. -/
def fine50 : ℕ → ℚ × ℚ
  | 9 => (8066953 / 100000000, 1378835 / 100000000)
  | 10 => (4053234 / 100000000, 447610 / 100000000)
  | 12 => (1014861 / 100000000, 66147 / 100000000)
  | 13 => (507470 / 100000000, 29254 / 100000000)
  | 14 => (253741 / 100000000, 13672 / 100000000)
  | 15 => (126872 / 100000000, 6598 / 100000000)
  | 16 => (63437 / 100000000, 3240 / 100000000)
  | 17 => (31719 / 100000000, 1606 / 100000000)
  | _ => (1, 1)

lemma fine50_ok : ∀ r ∈ [9, 10, 12, 13, 14, 15, 16, 17], Covers 50 (1 / 6) (fine50 r) r := by
  simp only [Covers, rifflePassTV, localTVNum, slicedTV, secondOrder, labelFiberNum,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Distances of the ideal chain for 100 and 100 cards, exchanging 50, rounded up. -/
def far200 : ℕ → ℚ
  | 2 => 122580 / 100000000
  | 3 => 625 / 100000000
  | _ => 1

lemma chain_200 : exchangeChainTV 200 100 50 2 ≤ far200 2 ∧
    exchangeChainTV 200 100 50 3 ≤ far200 3 := by
  constructor <;> exact chain_below (W := 2 ^ 800) (by norm_num) (by norm_num)
    (by norm_num [far200]) (by decide +kernel)

lemma far200_above : Above (far 200 100 50) far200
  | 2 => ⟨by norm_num [far200], .inl chain_200.1⟩
  | 3 => ⟨by norm_num [far200], .inl chain_200.2⟩
  | 0 | 1 | _ + 4 => ⟨zero_le_one, .inr rfl⟩

/-! ### One half -/

/-- Passes for the phases of a shuffle of 100 cards. -/
abbrev Half := (ℕ × ℕ) × List (ℕ × ℕ)

/-- Shuffle the 100 cards in slot `a`, with slots 4, 5 and 6. -/
def half (p : Half) : Fin 7 → Script (Fin 7) :=
  halved 50 25 (fun r => riffles r.1) (fun r => riffles r.2) p.1 p.2 4 5 6

attribute [local irreducible] rifflePassTV slicedTV in
lemma half_shuffles {p : Half} {e : ℚ} (l l' : List (ℕ × ℕ)) (split : p.1 :: p.2 = l ++ l') {n : ℕ}
    (len : l.length + l'.length - 1 = n) (hn : far 100 50 25 n ≤ far99 n)
    (mem : ∀ r ∈ l ++ l', r.1 ∈ [9, 10, 12, 13, 14, 15, 16, 17] ∧
      r.2 ∈ [9, 10, 12, 13, 14, 15, 16, 17])
    (tv : planTV far99 (l.map fun r => (fine50 r.1 + fine50 r.2).1)
      (l'.map fun r => fine50 r.1 + fine50 r.2) ≤ e) :
    Shuffles (half p) {0, 1, 2} {4, 5, 6} 100 e := by
  have sh := riffled_halves (N := 100) (m := 50) (k := 25) (A := {0, 1, 2}) (b := (4 : Fin 7))
    (c := 5) (d := 6) (v := 1 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) l l' split
  refine sh.mono subset_rfl (by decide) (le_trans ?_ tv)
  refine planTV_mono (q := far 100 50 25) (Q := far99)
    (e := fun r : ℕ × ℕ => rifflePassTV 50 r.1 + rifflePassTV (100 - 50) r.2)
    (e' := phaseSlicedTV 100 50 (1 / 6)) (E := fun r => fine50 r.1 + fine50 r.2)
    (far99_above chain_100) hn l l' len fun r hr => ?_
  have a := fine50_ok _ (mem r hr).1
  have b : Covers (100 - 50) (1 / 6) (fine50 r.2) r.2 := fine50_ok _ (mem r hr).2
  exact ⟨⟨add_nonneg (pass_nonneg (by norm_num) _) (pass_nonneg (by norm_num) _),
      add_le_add a.1 b.1⟩,
    add_nonneg (sliced_nonneg _ (by norm_num) _) (sliced_nonneg _ (by norm_num) _),
    add_le_add a.2 b.2⟩

/-- One half, from a new pile of 100 cards, with a bound of its error. -/
structure GoodHalf where
  plan : Half
  err : ℚ
  nonneg : 0 ≤ err
  ok : Shuffles (half plan) {0, 1, 2} {4, 5, 6} 100 err

/-! ### Both halves -/

/-- Shuffle 200 cards: both halves by the plans `p`, `ps` in turn, with slots 1, 2 and 3. -/
def twoHundred (p : GoodHalf) (ps : List GoodHalf) : Script (Fin 7) :=
  halved 100 50 (fun q => half q.plan) (fun q => half q.plan) p ps 1 2 3 0

lemma two_hundred_reach {p : GoodHalf} {ps : List GoodHalf} {ε U : ℚ} (l l' : List GoodHalf)
    (split : p :: ps = l ++ l') {n : ℕ} (len : l.length + l'.length - 1 = n)
    (hn : far 200 100 50 n ≤ far200 n) (h : (twoHundred p ps).Plays 50 200 0 0)
    (tv : planTV far200 (l.map fun q => q.err + q.err)
      (l'.map fun q => (q.err + q.err, q.err + q.err)) ≤ ε)
    (time : (twoHundred p ps).time reference 200 0 = U) :
    ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays 50 200 0 0 ∧ as.tv 200 0 0 ≤ ε ∧
      as.time reference 200 0 = U := by
  have sh := halving_shuffles (N := 200) (m := 100) (k := 50) (A := {0}) (b := (1 : Fin 7)) (c := 2)
    (d := 3) (Z := {4, 5, 6}) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q : GoodHalf => q.ok.mono (by decide) subset_rfl le_rfl)
    (fun q : GoodHalf => q.ok.mono (by decide) subset_rfl le_rfl) l l' split
  refine ⟨6, _, h, (sh.tv_le (by simp) h).trans (Rat.cast_le.mpr (le_trans ?_ tv)), time⟩
  exact planTV_mono (q := far 200 100 50) (Q := far200) (e := fun q : GoodHalf => q.err + q.err)
    (e' := fun q : GoodHalf => q.err + q.err) far200_above hn l l' len (E := fun q => (q.err + q.err, q.err + q.err))
    fun q _ => have := add_nonneg q.nonneg q.nonneg
    ⟨⟨this, le_rfl⟩, this, le_rfl⟩

/-! ### The plans -/

def half1 : GoodHalf where
  plan := ((15, 15), [(13, 13), (13, 13), (9, 10)])
  err := 201742 / 100000000
  nonneg := by norm_num
  ok := half_shuffles [(15, 15)] [(13, 13), (13, 13), (9, 10)] rfl rfl chain_100.2 (by decide) (by decide +kernel)

def half2 : GoodHalf where
  plan := ((15, 15), [(13, 14), (14, 14), (10, 10)])
  err := 126137 / 100000000
  nonneg := by norm_num
  ok := half_shuffles [(15, 15)] [(13, 14), (14, 14), (10, 10)] rfl rfl chain_100.2 (by decide) (by decide +kernel)

def half3 : GoodHalf where
  plan := ((15, 15), [(14, 14), (14, 14), (10, 10)])
  err := 109267 / 100000000
  nonneg := by norm_num
  ok := half_shuffles [(15, 15)] [(14, 14), (14, 14), (10, 10)] rfl rfl chain_100.2 (by decide) (by decide +kernel)

def half4 : GoodHalf where
  plan := ((15, 16), [(12, 12), (12, 12)])
  err := 703317 / 100000000
  nonneg := by norm_num
  ok := half_shuffles [] [(15, 16), (12, 12), (12, 12)] rfl rfl chain_100.1 (by decide) (by decide +kernel)

def half5 : GoodHalf where
  plan := ((16, 16), [(17, 17), (17, 17), (12, 12)])
  err := 15764 / 100000000
  nonneg := by norm_num
  ok := half_shuffles [(16, 16)] [(17, 17), (17, 17), (12, 12)] rfl rfl chain_100.2 (by decide) (by decide +kernel)

def half6 : GoodHalf where
  plan := ((17, 17), [(17, 17), (17, 17), (12, 12)])
  err := 12713 / 100000000
  nonneg := by norm_num
  ok := half_shuffles [(17, 17)] [(17, 17), (17, 17), (12, 12)] rfl rfl chain_100.2 (by decide) (by decide +kernel)

def half7 : GoodHalf where
  plan := ((16, 16), [(12, 12), (12, 13)])
  err := 602989 / 100000000
  nonneg := by norm_num
  ok := half_shuffles [] [(16, 16), (12, 12), (12, 13)] rfl rfl chain_100.1 (by decide) (by decide +kernel)

theorem two_hundred_hundredth : Between 200 (1 / 100) 119 2060 :=
  ⟨two_hundred_reach (n := 2) (p := half1) (ps := [half2, half3]) [] [half1, half2, half3] rfl rfl
    chain_200.1 ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel),
    fun _ _ _ _ _ _ h hε => time_ge_200' h hε⟩

theorem two_hundred_thousandth : Between 200 (1 / 1000) 128 2680 :=
  ⟨two_hundred_reach (n := 3) (p := half4) (ps := [half5, half6, half7]) [half4]
    [half5, half6, half7] rfl rfl chain_200.2 ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel), fun _ _ _ _ _ _ h hε => time_ge_200 h hε⟩

end Shufflemath.HumanTime
