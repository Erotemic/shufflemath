module

public import Shufflemath.HumanTime.EveryDeck
public import Shufflemath.HumanTime.Headline

@[expose] public section

/-!
# Every deck, every hand, every threshold: a plan and how far it can be from the fastest

`every_deck`: for every deck of `N ≥ 2` cards, every hand of `cap ≥ 2` cards and every threshold `ε < 1 - 1 / N` there is one script that comes
within `ε` of uniform and takes at most `factor N cap k` times as long as any other legal script that does, whatever the constant prices of
riffles, cuts, stacks and carries, zero included.  Here `k` is any number with `2 ^ -k ≤ ε`.

The factor is explicit and grows like a power of the number of hands: it is a guarantee without exceptions, not a good number.  For large decks
`many_hands_factor` has a constant, for 52 or more cards in two hands `two_hands_factor` stays below 100 (up to 1000 cards, `ε = 1 / 1024`), and for the headline decks the planner
is far better.
-/

namespace Shufflemath.HumanTime

open Finset FiniteDeck

variable {N cap k : ℕ}

/-- Windows in a sweep. -/
def windows (N cap : ℕ) : ℕ := (N - 1) / (cap / 2)

/-- Sweeps. -/
def sweepCount (N cap k : ℕ) : ℕ := slowness (windows N cap) * (Nat.log 2 N.factorial + 1 + 2 * (k + 1))

/-- Riffles of a window. -/
def beatCount (N cap k : ℕ) : ℕ := riffles (Nat.log 2 (N - 1)) (k + 2 + Nat.clog 2 (sweepCount N cap k * windows N cap))

lemma few_left {n j : ℕ} (hn : 0 < n) (le : n ≤ N) (hj : 1 ≤ j) : rifflePassTV n (riffles (Nat.log 2 (N - 1)) j) ≤ 2 * (1 / 2 ^ j) := by
  refine rifflePassTV_le_cube hn (by positivity) ?_ (le_trans ?_ (cube_le rfl j))
  · exact one_div_le_one_div_of_le (by norm_num) (by simpa using pow_le_pow_right₀ (one_le_two : (1 : ℚ) ≤ 2) hj)
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le) 3

/-- **A plan for every deck that does not fit in one hand.** -/
theorem every_deck_reaches (hcap : 2 ≤ cap) (hN : cap < N) (k : ℕ) :
    let m := windows N cap
    let T := sweepCount N cap k
    Reaches cap N (1 / 2 ^ k) (T * m * beatCount N cap k, T * m + m, T * m + m, 0) := by
  intro m T
  have b0 : 0 < cap / 2 := by omega
  have hm : 1 ≤ m := (Nat.one_le_div_iff b0).mpr (by omega)
  have lo : m * (cap / 2) < N := by have := Nat.div_mul_le_self (N - 1) (cap / 2); change m * _ ≤ _ at this; omega
  have hi : N ≤ (m + 1) * (cap / 2) := by
    have : N - 1 < cap / 2 * (m + 1) := Nat.lt_mul_div_succ (N - 1) b0
    rw [mul_comm] at this; omega
  set j := k + 2 + Nat.clog 2 (T * m) with hj
  have := row_reaches (cap := cap) (r := beatCount N cap k) (D := Nat.log 2 N.factorial + 1) (k := k + 1) (e := 2 * (1 / 2 ^ j)) hm b0 (by omega) lo hi
    (Nat.lt_pow_succ_log_self (by norm_num) _).le fun n n0 le => few_left n0 le (by omega)
  obtain ⟨p, as, h1, h2, h3⟩ := this
  refine ⟨p, as, h1, h2.trans (Rat.cast_le.mpr ?_), h3⟩
  have big : ((T * m : ℕ) : ℚ) ≤ 2 ^ Nat.clog 2 (T * m) := by exact_mod_cast Nat.le_pow_clog (by norm_num) _
  have e : (2 : ℚ) ^ j = 2 ^ k * 4 * 2 ^ Nat.clog 2 (T * m) := by rw [hj, pow_add, pow_add]; norm_num
  have c0 : (0 : ℚ) < 2 ^ Nat.clog 2 (T * m) := by positivity
  have k0 : (0 : ℚ) < 2 ^ k := by positivity
  change 1 / 2 ^ (k + 1) + (T : ℚ) * m * (2 * (1 / 2 ^ j)) ≤ 1 / 2 ^ k
  push_cast at big
  rw [e, pow_succ, show (T : ℚ) * m * (2 * (1 / (2 ^ k * 4 * 2 ^ Nat.clog 2 (T * m)))) = T * m / 2 ^ Nat.clog 2 (T * m) * (1 / (2 ^ k * 2)) by
    field_simp; ring]
  have := mul_le_mul_of_nonneg_right ((div_le_one c0).mpr big) (show (0 : ℚ) ≤ 1 / (2 ^ k * 2) by positivity)
  have half : (1 : ℚ) / 2 ^ k = 1 / (2 ^ k * 2) + 1 / (2 ^ k * 2) := by field_simp; norm_num
  linarith

/-! ### Any other script -/

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {as : Script ι} {r r' : ι}

lemma orders_large (hN : 4 ≤ N) : Nat.log 2 (N - 1) + 2 ≤ Nat.log 2 N.factorial := by
  have six : 4 * N ≤ N.factorial := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
    have : 4 ≤ (n + 3).factorial := le_trans (by decide) (Nat.factorial_le (show 3 ≤ n + 3 by omega))
    calc 4 * (n + 4) ≤ (n + 3).factorial * (n + 4) := Nat.mul_le_mul_right _ this
      _ = (n + 4).factorial := by rw [Nat.factorial_succ (n + 3)]; ring
  have p : 2 ^ Nat.log 2 (N - 1) ≤ N - 1 := Nat.pow_log_le_self 2 (by omega)
  refine Nat.le_log_of_pow_le (by norm_num) (le_trans ?_ six)
  rw [pow_add]; omega

/-- At least one riffle, and enough of them to reach the orders. -/
lemma passes_general (h : as.Plays cap N r r') (hN : 2 ≤ N) {ε : ℝ} (hε : as.tv N r r' ≤ ε) (small : 1 / N + ε < 1) :
    1 ≤ as.total Action.passCount (newView N r) ∧
      Nat.log 2 N.factorial ≤ cap * as.total Action.passCount (newView N r) + Nat.log 2 (N - 1) + 1 := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have sup := h.support hε
  have coins := coins_le as (newView N r) h.legal
  set C := as.total Action.coinCount (newView N r)
  have pos : (0 : ℝ) < N.factorial := by positivity
  have share : (N.factorial : ℝ) < N * 2 ^ C := by
    have : (1 / N : ℝ) * N.factorial < 2 ^ C := (mul_lt_mul_of_pos_right (by linarith) pos).trans_le sup
    rwa [one_div, inv_mul_lt_iff₀ n0] at this
  have share : N.factorial < N * 2 ^ C := by exact_mod_cast share
  have up : N ≤ 2 ^ (Nat.log 2 (N - 1) + 1) := by have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (N - 1); omega
  constructor
  · by_contra z
    have c0 : C = 0 := by rw [show as.total Action.passCount (newView N r) = 0 by omega, mul_zero] at coins; omega
    rw [c0, pow_zero, mul_one] at share
    exact absurd (Nat.self_le_factorial N) (by omega)
  · have := Nat.log_mono_right (b := 2) (share.le.trans (Nat.mul_le_mul_right _ up))
    rw [← pow_add, Nat.log_pow (by norm_num)] at this
    omega

/-- **How far the plan can be from the fastest script.** -/
def factor (N cap k : ℕ) : ℕ :=
  if N ≤ cap then riffles (Nat.log 2 (N - 1)) (k + 1)
  else slowness (windows N cap) * windows N cap * beatCount N cap k * (2 * cap * (Nat.log 2 (N - 1) + 1) + Nat.log 2 (N - 1) + 2 * k + 5)

lemma log_factorial (hN : 2 ≤ N) : Nat.log 2 N.factorial ≤ N * (Nat.log 2 (N - 1) + 1) := by
  have up : N ≤ 2 ^ (Nat.log 2 (N - 1) + 1) := by have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (N - 1); omega
  have := Nat.log_mono_right (b := 2) ((Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left up N))
  rwa [← pow_mul, Nat.log_pow (by norm_num), mul_comm] at this

/-- **Every deck, every hand, every threshold, all constant prices.** -/
theorem every_deck (hN : 2 ≤ N) (hcap : 2 ≤ cap) {ε : ℝ} (small : 1 / N + ε < 1) (hk : 1 / 2 ^ k ≤ ε) :
    ∃ (t : ℕ) (as : Script (Fin (t + 1))), as.Plays cap N 0 0 ∧ as.tv N 0 0 ≤ ε ∧
      ∀ ρ x y c : ℚ, 0 ≤ ρ → 0 ≤ x + y → 0 ≤ c →
        ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap N r r' → bs.tv N r r' ≤ ε →
          as.time (constant ρ x y c) N 0 ≤ factor N cap k * bs.time (constant ρ x y c) N r := by
  have n0 : 0 < N := by omega
  have hk' : (((1 / 2 ^ k : ℚ)) : ℝ) ≤ ε := by push_cast; exact hk
  by_cases one : N ≤ cap
  · have tv : rifflePassTV N (riffles (Nat.log 2 (N - 1)) (k + 1)) ≤ 1 / 2 ^ k :=
      (few_left n0 le_rfl (by omega)).trans (le_of_eq (by rw [pow_succ]; field_simp))
    obtain ⟨t, as, h1, h2, h3⟩ := (one_hand_reaches hN one tv).time
    refine ⟨t, as, h1, h2.trans hk', fun ρ x y c hρ hxy hc ι _ _ bs r r' h hε => ?_⟩
    have P := (passes_general h hN hε small).1
    have P : (1 : ℚ) ≤ (bs.total Action.passCount (newView N r) : ℕ) := by exact_mod_cast P
    have low := h.time_constant_ge n0 (ρ := ρ) (x := x) (y := y) (t := ρ) hc (by
      have := mul_le_mul_of_nonneg_left P hρ
      have := mul_nonneg hxy (Nat.cast_nonneg (α := ℚ) (bs.total Action.cutCount (newView N r)))
      linarith)
    rw [h3, factor, ite_eq_left one]
    have := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℚ) (riffles (Nat.log 2 (N - 1)) (k + 1)))
    push_cast; linarith
  · have big : cap < N := not_le.mp one
    obtain ⟨t, as, h1, h2, h3⟩ := (every_deck_reaches hcap big k).time
    refine ⟨t, as, h1, h2.trans hk', fun ρ x y c hρ hxy hc ι _ _ bs r r' h hε => ?_⟩
    obtain ⟨P1, PD⟩ := passes_general h hN hε small
    have C1 := h.cuts_ge (by omega) (by linarith)
    have Q1 : 1 ≤ (N - 1) / cap := (Nat.one_le_div_iff (by omega)).mpr (by omega)
    have NC : N ≤ 2 * cap * ((N - 1) / cap) := by
      have := Nat.lt_mul_div_succ (N - 1) (show 0 < cap by omega)
      have : cap * ((N - 1) / cap + 1) ≤ 2 * cap * ((N - 1) / cap) := by nlinarith
      omega
    have DN := log_factorial hN
    set P := bs.total Action.passCount (newView N r)
    set C := bs.total Action.cutCount (newView N r)
    set L := Nat.log 2 (N - 1)
    set D := Nat.log 2 N.factorial
    set m := windows N cap with hm
    set b := beatCount N cap k with hb
    have b1 : 1 ≤ b := by rw [hb, beatCount, riffles]; omega
    have m1 : 1 ≤ m := (Nat.one_le_div_iff (by omega)).mpr (by omega)
    have S1 : 1 ≤ slowness m := Nat.one_le_iff_ne_zero.mpr (by unfold slowness; positivity)
    have hT : sweepCount N cap k = slowness m * (D + 1 + 2 * (k + 1)) := rfl
    have hF : factor N cap k = slowness m * m * b * (2 * cap * (L + 1) + L + 2 * k + 5) := by rw [factor, ite_eq_right one]
    have cuts : N ≤ 2 * cap * C := NC.trans (Nat.mul_le_mul_left _ C1)
    have C0 : 1 ≤ C := Q1.trans C1
    have forPasses : sweepCount N cap k * m * b ≤ factor N cap k * P := by
      have : D + 1 + 2 * (k + 1) ≤ (2 * cap * (L + 1) + L + 2 * k + 5) * P := by
        have : cap * P ≤ 2 * cap * (L + 1) * P := Nat.mul_le_mul_right _ (by nlinarith)
        have : L + 2 * k + 5 ≤ (L + 2 * k + 5) * P := Nat.le_mul_of_pos_right _ P1
        calc _ ≤ cap * P + (L + 2 * k + 5) := by omega
          _ ≤ 2 * cap * (L + 1) * P + (L + 2 * k + 5) * P := by omega
          _ = _ := by ring
      calc _ = slowness m * m * b * (D + 1 + 2 * (k + 1)) := by rw [hT]; ring
        _ ≤ slowness m * m * b * ((2 * cap * (L + 1) + L + 2 * k + 5) * P) := Nat.mul_le_mul_left _ this
        _ = _ := by rw [hF]; ring
    have forCuts : sweepCount N cap k * m + m ≤ factor N cap k * C := by
      have : D + 1 + 2 * (k + 1) + 1 ≤ (2 * cap * (L + 1) + L + 2 * k + 5) * C := by
        have : D ≤ 2 * cap * (L + 1) * C := DN.trans ((Nat.mul_le_mul_right _ cuts).trans (le_of_eq (by ring)))
        have : L + 2 * k + 5 ≤ (L + 2 * k + 5) * C := Nat.le_mul_of_pos_right _ C0
        calc _ ≤ 2 * cap * (L + 1) * C + (L + 2 * k + 5) * C := by omega
          _ = _ := by ring
      calc _ ≤ slowness m * m * (D + 1 + 2 * (k + 1)) + slowness m * m := by
            rw [hT]; have := Nat.mul_le_mul_right m S1; nlinarith
        _ = slowness m * m * (D + 1 + 2 * (k + 1) + 1) := by ring
        _ ≤ slowness m * m * b * ((2 * cap * (L + 1) + L + 2 * k + 5) * C) :=
            Nat.mul_le_mul (Nat.le_mul_of_pos_right _ b1) this
        _ = _ := by rw [hF]; ring
    have low := h.time_constant_ge n0 (ρ := ρ) (x := x) (y := y) (c := c) hc le_rfl
    have p : ((sweepCount N cap k * m * b : ℕ) : ℚ) ≤ factor N cap k * P := by exact_mod_cast forPasses
    have q : ((sweepCount N cap k * m + m : ℕ) : ℚ) ≤ factor N cap k * C := by exact_mod_cast forCuts
    have f := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℚ) (factor N cap k))
    have p := mul_le_mul_of_nonneg_left p hρ
    have q := mul_le_mul_of_nonneg_left q hxy
    rw [h3]
    push_cast at p q f ⊢
    linarith

end Shufflemath.HumanTime
