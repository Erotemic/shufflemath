module

public import Shufflemath.HumanTime.AllPrices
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
      extra N k + 2) := by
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
  max (3 * extra N k + 7) (2 * (extra N k + 3) * pileRiffles N k * cap / orderBits N + 1)

/-- **Every deck of 16 or more cards in two hands, every threshold, and all constant prices at which a carried packet costs at
most a cut and a stack**: one script gets within `2 ^ -k` and takes at most `twoFactor N cap k` times as long as any that gets within `δ`. -/
theorem two_hands_factor (hN : 16 ≤ N) (two : cap < N) (hcap : N ≤ 2 * cap) {δ : ℝ} (small : 1 / N + δ < 1) :
    WithinFactor cap N (1 / 2 ^ k) δ (twoFactor N cap k) := by
  have := (two_hands_any hN hcap k).within (s := 1) (F := twoFactor N cap k) (by omega) (by omega) small (fun ι _ _ bs r r' h hδ => ?_)
    (Nat.cast_nonneg _) ?_ ?_
  · exact this.mono (by omega) (by push_cast; exact le_rfl) le_rfl le_rfl
  · have := h.cuts_ge (by omega) (by linarith)
    have : 1 ≤ (N - 1) / cap := (Nat.one_le_div_iff (by omega)).mpr (by omega)
    omega
  · have := (Nat.lt_div_mul_add (a := 2 * (extra N k + 3) * pileRiffles N k * cap) (orderBits_pos (N := N) (by omega))).le
    exact_mod_cast this.trans ((le_of_eq (by ring)).trans (Nat.mul_le_mul_right (orderBits N) (le_max_right _ _)))
  · have : 3 * extra N k + 7 ≤ twoFactor N cap k := le_max_left _ _
    exact_mod_cast (show 2 * extra N k + 5 + (extra N k + 2) ≤ twoFactor N cap k * 1 by omega)

/-- A bridge deck and a hundred cards in hands of fifty, within `1 / 128` and `1 / 1024`. -/
example : twoFactor 52 50 7 = 71 ∧ twoFactor 52 50 10 = 92 ∧ twoFactor 100 50 7 = 28 ∧ twoFactor 100 50 10 = 37 := by decide +kernel

end Shufflemath.HumanTime
