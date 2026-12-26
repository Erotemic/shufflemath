module

public import Shufflemath.HumanTime.EveryDeckFactor
public import Shufflemath.HumanTime.TwoHands

@[expose] public section

/-!
# Two hands: a factor for decks of real size

`every_deck` covers every deck, but its plan sweeps a window over the deck and its factor is in the millions.  A deck of 16
or more cards that fits in two hands can use exchanges of half piles instead, whose rate is explicit (`halves_mixes`): each
one gains about `log₂ (N ^ 3 / 256) / 4` bits.  The plan is within a small factor of the fastest script for every such deck, hand
and constant price at which carrying a packet costs no more than a cut and a stack: `two_hands_factor`.
-/

namespace Shufflemath.HumanTime

variable {N cap k : ℕ}

/-- Exchanges after the first two that `ε = 2 ^ -k` needs. -/
def extra (N k : ℕ) : ℕ := (4 * k + Nat.clog 2 (9 * N) - 1) / Nat.log 2 (N ^ 3 / 256)

/-- Riffles of each pile in each phase. -/
def pileRiffles (N k : ℕ) : ℕ := riffles (Nat.log 2 (N - 1)) (k + 3 + Nat.clog 2 (extra N k + 3))

/-- **A plan for every deck of 16 or more cards that fits in two hands.** -/
theorem two_hands_any (hN : 16 ≤ N) (hcap : N ≤ 2 * cap) (k : ℕ) :
    Reaches cap N (1 / 2 ^ k) (2 * (extra N k + 3) * pileRiffles N k, 2 * extra N k + 5, 2 * extra N k + 5,
      extra N k + 2 + (extra N k + 2) / 2) := by
  set R := extra N k with hR
  have k0 : (0 : ℚ) < 2 ^ k := by positivity
  have c0 : (0 : ℚ) < 2 ^ Nat.clog 2 (R + 3) := by positivity
  refine two_hands_reaches (R := R) (r := pileRiffles N k) (d := 1 / 2 ^ (k + 1)) (e := 2 * (2 * (1 / 2 ^ (k + 3 + Nat.clog 2 (R + 3)))))
    hN hcap (by positivity) ?_ (fun n hn le => ?_) ?_
  · have big : 256 ^ (R + 1) * (9 * N) * (2 ^ k) ^ 4 ≤ (N ^ 3) ^ (R + 1) := by
      set β := Nat.log 2 (N ^ 3 / 256) with hβ
      have cube : 16 ≤ N ^ 3 / 256 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (le_trans (by norm_num) (Nat.pow_le_pow_left hN 3))
      have β0 : 0 < β := Nat.log_pos (by norm_num) (by omega)
      have gain : 256 * 2 ^ β ≤ N ^ 3 :=
        (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))).trans (Nat.mul_div_le _ _)
      have bits : 4 * k + Nat.clog 2 (9 * N) ≤ β * (R + 1) := by
        have := Nat.lt_mul_div_succ (4 * k + Nat.clog 2 (9 * N) - 1) β0
        change _ < β * (R + 1) at this
        omega
      calc _ = 256 ^ (R + 1) * (2 ^ (4 * k) * (9 * N)) := by rw [← pow_mul, mul_comm k 4]; ring
        _ ≤ 256 ^ (R + 1) * (2 ^ (4 * k) * 2 ^ Nat.clog 2 (9 * N)) := by
            gcongr; exact Nat.le_pow_clog (by norm_num) _
        _ ≤ 256 ^ (R + 1) * 2 ^ (β * (R + 1)) := by
            rw [← pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) bits)
        _ = (256 * 2 ^ β) ^ (R + 1) := by rw [pow_mul, mul_pow]
        _ ≤ _ := Nat.pow_le_pow_left gain _
    have big : (256 ^ (R + 1) * (9 * N) * (2 ^ k) ^ 4 : ℚ) ≤ (N ^ 3) ^ (R + 1) := by exact_mod_cast big
    have e : (2 * (1 / 2 ^ (k + 1)) : ℚ) ^ 4 = 1 / (2 ^ k) ^ 4 := by rw [pow_succ]; field_simp; ring
    rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact big
  · rw [mul_div_cancel_left₀ _ (two_ne_zero)]
    exact few_left hn (by omega) (by omega)
  · have big : (R + 3 : ℚ) ≤ 2 ^ Nat.clog 2 (R + 3) := by exact_mod_cast Nat.le_pow_clog (by norm_num) (R + 3)
    have part : (R + 3 : ℚ) * (1 / 2 ^ Nat.clog 2 (R + 3)) ≤ 1 := by rw [mul_one_div]; exact (div_le_one c0).mpr big
    calc _ = 1 / 2 ^ (k + 1) + (R + 3 : ℚ) * (1 / 2 ^ Nat.clog 2 (R + 3)) * (1 / 2 ^ (k + 1)) := by
          rw [pow_add _ (k + 3), pow_add _ k, pow_add _ k]; field_simp
      _ ≤ 1 / 2 ^ (k + 1) + 1 * (1 / 2 ^ (k + 1)) := by gcongr
      _ = _ := by rw [pow_succ]; field_simp; norm_num

/-- **How far the plan can be from the fastest script**: by cuts, or by riffles, of which the number of orders asks for
`log₂ N! / cap` or so. -/
def twoFactor (N cap k : ℕ) : ℕ :=
  max (2 * extra N k + 5 + (extra N k + 2 + (extra N k + 2) / 2))
    (2 * (extra N k + 3) * pileRiffles N k * cap / (Nat.log 2 N.factorial - Nat.log 2 (N - 1) - 1) + 1)

lemma orders_large (hN : 4 ≤ N) : Nat.log 2 (N - 1) + 2 ≤ Nat.log 2 N.factorial := by
  have six : 4 * N ≤ N.factorial := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
    have : 4 ≤ (n + 3).factorial := le_trans (by decide) (Nat.factorial_le (show 3 ≤ n + 3 by omega))
    calc 4 * (n + 4) ≤ (n + 3).factorial * (n + 4) := Nat.mul_le_mul_right _ this
      _ = (n + 4).factorial := by rw [Nat.factorial_succ (n + 3)]; ring
  have p : 2 ^ Nat.log 2 (N - 1) ≤ N - 1 := Nat.pow_log_le_self 2 (by omega)
  refine Nat.le_log_of_pow_le (by norm_num) (le_trans ?_ six)
  rw [pow_add]; omega

/-- **Every deck of 16 or more cards in two hands, every threshold, and all constant prices at which a carried packet costs at
most a cut and a stack**: one script within `twoFactor N cap k` of the fastest. -/
theorem two_hands_factor (hN : 16 ≤ N) (two : cap < N) (hcap : N ≤ 2 * cap) {ε : ℝ} (small : 1 / N + ε < 1) (hk : 1 / 2 ^ k ≤ ε) :
    ∃ (t : ℕ) (as : Script (Fin (t + 1))), as.Plays cap N 0 0 ∧ as.tv N 0 0 ≤ ε ∧
      ∀ ρ x y c : ℚ, 0 ≤ ρ → 0 ≤ c → c ≤ x + y →
        ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap N r r' → bs.tv N r r' ≤ ε →
          as.time (constant ρ x y c) N 0 ≤ twoFactor N cap k * bs.time (constant ρ x y c) N r := by
  obtain ⟨t, as, h1, h2, h3⟩ := (two_hands_any hN hcap k).time
  refine ⟨t, as, h1, h2.trans (by push_cast; exact hk), fun ρ x y c hρ hc hcx ι _ _ bs r r' h hε => ?_⟩
  obtain ⟨-, PD⟩ := passes_general h (by omega) hε small
  have C1 := h.cuts_ge (by omega) (by linarith)
  have Q1 : 1 ≤ (N - 1) / cap := (Nat.one_le_div_iff (by omega)).mpr (by omega)
  have large := orders_large (N := N) (by omega)
  set P := bs.total Action.passCount (newView N r)
  set C := bs.total Action.cutCount (newView N r)
  set R := extra N k
  set A := 2 * (R + 3) * pileRiffles N k with hA
  set E := Nat.log 2 N.factorial - Nat.log 2 (N - 1) - 1 with hE
  have F1 : 2 * R + 5 + (R + 2 + (R + 2) / 2) ≤ twoFactor N cap k := le_max_left _ _
  have F2 : A * cap / E + 1 ≤ twoFactor N cap k := le_max_right _ _
  have forCuts : 2 * R + 5 + (R + 2 + (R + 2) / 2) ≤ twoFactor N cap k * C :=
    F1.trans (Nat.le_mul_of_pos_right _ (by omega))
  have forPasses : A ≤ twoFactor N cap k * P := by
    have a : A * cap ≤ twoFactor N cap k * E :=
      ((Nat.lt_div_mul_add (a := A * cap) (b := E) (by omega)).le.trans (le_of_eq (by ring))).trans (Nat.mul_le_mul_right E F2)
    have b : twoFactor N cap k * E ≤ twoFactor N cap k * (cap * P) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right ((a.trans b).trans (le_of_eq (by ring))) (show 0 < cap by omega)
  have hxy : 0 ≤ x + y := hc.trans hcx
  have low := h.time_constant_ge (ρ := ρ) (x := x) (y := y) (c := c) (by omega) hc le_rfl
  have f := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℚ) (twoFactor N cap k))
  have p := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ).mpr forPasses) hρ
  have q := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ).mpr forCuts) hxy
  have m := mul_le_mul_of_nonneg_right hcx (Nat.cast_nonneg (α := ℚ) (R + 2 + (R + 2) / 2))
  rw [h3]
  push_cast at p q f m ⊢
  linarith

/-- A bridge deck and a hundred cards in hands of fifty, within `1 / 128` and `1 / 1024`. -/
example : twoFactor 52 50 7 = 71 ∧ twoFactor 52 50 10 = 92 ∧ twoFactor 100 50 7 = 28 ∧ twoFactor 100 50 10 = 37 := by decide +kernel

end Shufflemath.HumanTime
