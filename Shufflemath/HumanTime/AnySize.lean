module

public import Shufflemath.HumanTime.Headline
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# One lower bound for every deck, hand, threshold and price

`Script.Plays.gaps_ge` and `Script.Plays.cuts_ge_log` are the two counts in closed form, and
`Script.Plays.time_ge_any` prices them.  With `L = ⌊log₂ (n - 1)⌋`, up to the terms in `ε`, a legal script
has

  `(cap - 1) passes + (L + 1) cuts ≥ (n - 1) (L - 1/2)`  and  `cap cuts ≥ n log₂ (n / cap) + n - cap`.

So a card needs about `log₂ n` riffles however the piles are used, and a cut saves at most `L + 1` gaps.
The numbers in `Headline.lean` are sharper, since there the tails are computed.
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] [LT ι] [DecidableLT ι] {n cap : ℕ} {as : Script ι} {r r' : ι}

/-- `1 + x ≤ 4 ^ x`, at `x = 2 ^ -q`: twice the mean is too many survivors. -/
lemma tail_le (N q : ℕ) : (1 + (1 / 2 : ℝ) ^ q) ^ N / 2 ^ (2 * ⌈(N : ℝ) / 2 ^ q⌉₊ + 1) ≤ 1 / 2 := by
  have h4 : (1 : ℝ) + (1 / 2) ^ q ≤ Real.exp ((1 / 2) ^ q) := by
    linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ q)]
  have hc : (N : ℝ) * (1 / 2) ^ q ≤ ⌈(N : ℝ) / 2 ^ q⌉₊ := by
    rw [one_div, inv_pow, ← div_eq_mul_inv]; exact Nat.le_ceil _
  have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have : (1 + (1 / 2 : ℝ) ^ q) ^ N ≤ 2 ^ (2 * ⌈(N : ℝ) / 2 ^ q⌉₊) := calc
    _ ≤ Real.exp ((1 / 2) ^ q) ^ N := pow_le_pow_left₀ (by positivity) h4 N
    _ = Real.exp (N * (1 / 2) ^ q) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp ⌈(N : ℝ) / 2 ^ q⌉₊ := Real.exp_le_exp.mpr hc
    _ = Real.exp 1 ^ ⌈(N : ℝ) / 2 ^ q⌉₊ := by rw [← Real.exp_natCast_mul, mul_one]
    _ ≤ 4 ^ ⌈(N : ℝ) / 2 ^ q⌉₊ := pow_le_pow_left₀ (by positivity) he _
    _ = _ := by rw [pow_mul]; norm_num
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma sum_tariff_half (ν : ℕ) :
    ∑ q ∈ range (ν + 1), (tariff ν q : ℝ) / 2 ^ q = ν + 2 + ν * (ν + 1) / 4 := by
  rw [sum_range_succ']
  have : ∀ q ∈ range ν, (tariff ν (q + 1) : ℝ) / 2 ^ (q + 1) = (ν - q) / 2 := fun q _ => by
    rw [tariff, ite_eq_right (by omega), Nat.add_sub_cancel, pow_succ]
    push_cast; field_simp; ring
  rw [sum_congr rfl this, ← sum_div, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have g : (∑ q ∈ range ν, (q : ℝ)) = ν * (ν - 1) / 2 := by
    clear this
    induction ν with
    | zero => simp
    | succ ν ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [g]; simp [tariff]; ring

section
variable (h : as.Plays cap n r r')
include h

/-- The count of gaps with every tail bounded: `ν` is free. -/
theorem Script.Plays.gaps_ge_of (hn : 0 < n) {ε : ℝ} (h0 : 0 ≤ ε) (hε : as.tv n r r' ≤ ε) (ν : ℕ) :
    ((ν : ℝ) + 2) * (n - 1 : ℕ) ≤ 3 * 2 ^ ν +
        2 * ε * ((n - 1 : ℕ) * (ν + 2 + ν * (ν + 1) / 4) + 2 ^ (ν + 1)) +
      as.total Action.gapCount (newView n r) + (ν + 2) * as.total Action.cutCount (newView n r) := by
  have pos : ∀ q < ν + 1, (0 : ℝ) ≤ tariff ν q := fun q hq => by
    have : (0 : ℚ) ≤ tariff ν q := by
      have : (q : ℚ) ≤ ν + 1 := by exact_mod_cast hq.le
      rw [tariff]; split <;> [positivity; exact mul_nonneg (by positivity) (by linarith)]
    exact_mod_cast this
  have key := h.survivors hn hε (ν + 2) (ν + 1) (fun q => tariff ν q)
    (fun q => 2 * ⌈((n - 1 : ℕ) : ℝ) / 2 ^ q⌉₊) pos
    (fun k => by
      have := (Rat.cast_le (K := ℝ)).mpr (le_tariff ν k)
      push_cast [Rat.cast_sum] at this ⊢
      exact this.trans_eq (sum_congr rfl fun q _ => by split <;> simp))
  have total : ∑ q ∈ range (ν + 1), (tariff ν q : ℝ) = 2 ^ (ν + 1) := by
    have := congrArg (Rat.cast (K := ℝ)) (sum_tariff ν ν)
    push_cast at this; rw [this]; ring
  have bound : ∀ q ∈ range (ν + 1), (tariff ν q : ℝ) * (1 - 1 / n +
      (2 * ⌈((n - 1 : ℕ) : ℝ) / 2 ^ q⌉₊ : ℕ) * ε +
        (1 + (1 / 2) ^ q) ^ (n - 1) / 2 ^ (2 * ⌈((n - 1 : ℕ) : ℝ) / 2 ^ q⌉₊ + 1)) ≤
      (3 / 2 + 2 * ε) * tariff ν q + 2 * ε * (n - 1 : ℕ) * (tariff ν q / 2 ^ q) := fun q hq => by
    have t := tail_le (n - 1) q
    have c := (Nat.ceil_lt_add_one (show 0 ≤ ((n - 1 : ℕ) : ℝ) / 2 ^ q by positivity)).le
    have i : (0 : ℝ) ≤ 1 / n := by positivity
    refine (mul_le_mul_of_nonneg_left (b := _) (c := 3 / 2 + 2 * ε + 2 * ε * ((n - 1 : ℕ) / 2 ^ q)) ?_
      (pos q (mem_range.mp hq))).trans_eq (by ring)
    have := mul_le_mul_of_nonneg_right c h0
    push_cast
    linarith
  have := sum_le_sum bound
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, total, sum_tariff_half] at this
  push_cast at key this ⊢
  rw [pow_succ] at this ⊢
  linarith

/-- **Every deck, every hand, every threshold.**  With `L = ⌊log₂ (n - 1)⌋`, a card needs about `L`
riffles, and a cut stands for at most `L + 1` gaps. -/
theorem Script.Plays.gaps_ge (hn : 3 ≤ n) {ε : ℝ} (h0 : 0 ≤ ε) (hε : as.tv n r r' ≤ ε) {L : ℕ}
    (hL : L = Nat.log 2 (n - 1)) :
    ((n : ℝ) - 1) * (L - 1 / 2 - ε * (L ^ 2 + 3 * L + 8) / 2) ≤
      as.total Action.gapCount (newView n r) + (L + 1) * as.total Action.cutCount (newView n r) := by
  have pw : 2 ^ L ≤ n - 1 := hL ▸ Nat.pow_log_le_self 2 (by omega)
  obtain ⟨ν, rfl⟩ : ∃ ν, L = ν + 1 :=
    Nat.exists_eq_add_one.mpr (hL ▸ Nat.log_pos (by norm_num) (by omega))
  have key := h.gaps_ge_of (by omega) h0 hε ν
  have pw : (2 : ℝ) ^ (ν + 1) ≤ n - 1 := by
    have : ((2 ^ (ν + 1) : ℕ) : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast pw
    rw [Nat.cast_sub (by omega)] at this; exact_mod_cast this
  rw [Nat.cast_sub (by omega)] at key
  have e := mul_le_mul_of_nonneg_left pw h0
  push_cast at key ⊢
  have : (3 : ℝ) * 2 ^ ν = 3 / 2 * 2 ^ (ν + 1) := by ring
  nlinarith

/-- `Script.Plays.mixing` in bits. -/
theorem Script.Plays.cuts_ge_log (hn : 0 < n) (hM : 0 < cap) {ε : ℝ} (hε : as.tv n r r' ≤ ε) (h0 : 0 < ε)
    (hu : 1 / n + ε < 1) :
    n * Real.logb 2 (n / cap) + n - cap - (1 + n * ε) * Real.logb 2 (1 + n * ε) ≤
      cap * as.total Action.cutCount (newView n r) := by
  have mix := h.mixing hn hε h0 hu
  have l2 := Real.log_pos one_lt_two
  rw [h.stacks_eq hn] at mix
  rw [Real.logb, Real.logb, Real.log_div (by positivity) (by positivity)]
  refine le_of_mul_le_mul_right ?_ l2
  have : (n * ((Real.log n - Real.log cap) / Real.log 2) + n - cap -
      (1 + n * ε) * (Real.log (1 + n * ε) / Real.log 2)) * Real.log 2 =
      n * (Real.log n - Real.log cap) + (n - cap) * Real.log 2 - (1 + n * ε) * Real.log (1 + n * ε) := by
    field_simp
    ring
  rw [this]; linarith

/-- **The time, for every deck, hand, threshold and constant prices**: `ρ` a pass, `x` a cut, `y` a
stack, `c` a carried packet, as long as a cut and a stack cost at least the `(L + 1) / (cap - 1)` passes that a cut
can save. -/
theorem Script.Plays.time_ge_any (hn : 3 ≤ n) (hM : 2 ≤ cap) {ε : ℝ} (hε : as.tv n r r' ≤ ε) (h0 : 0 < ε)
    (hu : 1 / n + ε < 1) {ρ x y c : ℚ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) {L : ℕ} (hL : L = Nat.log 2 (n - 1))
    (dear : (ρ : ℝ) * (L + 1) / (cap - 1) ≤ x + y) :
    (ρ : ℝ) / (cap - 1) * ((n - 1) * (L - 1 / 2 - ε * (L ^ 2 + 3 * L + 8) / 2)) +
      (x + y - ρ * (L + 1) / (cap - 1)) *
        ((n * Real.logb 2 (n / cap) + n - cap - (1 + n * ε) * Real.logb 2 (1 + n * ε)) / cap) ≤
      as.time (constant ρ x y c) n r := by
  have gaps := h.gaps_ge hn h0.le hε hL
  have cuts := h.cuts_ge_log (by omega) (by omega) hε h0 hu
  have pass : ((as.total Action.gapCount (newView n r) : ℕ) : ℝ) ≤
      (cap - 1) * (as.total Action.passCount (newView n r) : ℕ) := by
    have : ((as.total Action.gapCount (newView n r) : ℕ) : ℝ) ≤
      ((cap - 1) * as.total Action.passCount (newView n r) : ℕ) := by exact_mod_cast gaps_le as _ h.legal
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at this
  have hM' : (0 : ℝ) < cap - 1 := by
    have : (2 : ℝ) ≤ cap := by exact_mod_cast hM
    linarith
  have hM0 : (0 : ℝ) < cap := by linarith
  have price := h.time_constant_ge (ρ := ρ) (x := x) (y := y) (by omega) hc le_rfl
  have price := (Rat.cast_le (K := ℝ)).mpr price
  push_cast at price
  refine le_trans ?_ price
  have one := mul_le_mul_of_nonneg_left (gaps.trans (add_le_add_left pass _))
    (show (0 : ℝ) ≤ ρ / (cap - 1) from div_nonneg (by exact_mod_cast hρ) hM'.le)
  have two := mul_le_mul_of_nonneg_left ((div_le_iff₀' hM0).mpr cuts) (sub_nonneg.mpr dear)
  have e : (ρ : ℝ) / (cap - 1) * ((cap - 1) * (as.total Action.passCount (newView n r) : ℕ) +
      (L + 1) * (as.total Action.cutCount (newView n r) : ℕ)) = ρ * (as.total Action.passCount (newView n r) : ℕ) +
      ρ * (L + 1) / (cap - 1) * (as.total Action.cutCount (newView n r) : ℕ) := by
    field_simp
  rw [e] at one
  linarith

end

end Shufflemath.HumanTime
