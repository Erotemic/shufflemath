module

public import Shufflemath.HumanTime.Headline

@[expose] public section

/-! # Prices for the 100-draw game -/

namespace Shufflemath.HumanTime

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {as : Script ι} {r r' : ι}
  {n k m : ℕ} {J : Fin k ↪ Fin n} {ε δ : ℝ} {T : ((ι → List ℕ) → ℝ) → ℝ}

omit [DecidableEq ι] [Fintype ι] in
lemma DrawsWithin.mono (tv : DrawsWithin T r' J ε) (le : ε ≤ δ) : DrawsWithin T r' J δ :=
  fun E _ => (tv E).trans (add_le_add_right le _)

variable [LT ι] [DecidableLT ι]

theorem Script.Plays.draw_passes (h : as.Plays m n r r')
    (tv : DrawsWithin (fun f => as.expect f (newDeck n r)) r' J ε)
    (b : ℕ) (few : (2 : ℝ) ^ (m*b) < (1-ε)*n.descFactorial k) :
    b < as.total Action.passCount (newView n r) := by
  by_contra! low
  have le := (coins_le as _ h.legal).trans (Nat.mul_le_mul_left m low)
  exact few.not_ge ((h.draw_support tv).trans (pow_le_pow_right₀ one_le_two le))

variable {I : Fin 100 ↪ Fin 500}

/-- For any 100 distinct positions fixed in advance. The independent
GSR assumption enters only through the number of passes. -/
theorem needs_draw_100 (h : as.Plays 50 500 r r')
    (tv : DrawsWithin (fun f => as.expect f (newDeck 500 r)) r' I ε) (small : ε ≤ 1/3) :
    18 ≤ as.total Action.passCount (newView 500 r) ∧
    17 ≤ as.total Action.cutCount (newView 500 r) := by
  refine ⟨h.draw_passes (tv.mono small) 17 ?_, cuts_draw_100 h (handled_expect r as) (tv.mono small)⟩
  have bound := (Rat.cast_lt (K := ℝ)).mpr (show (2 : ℚ) ^ (50*17) <
      (1-1/3)*(500 : ℕ).descFactorial 100 by decide +kernel)
  push_cast at bound
  exact bound


theorem time_ge_draw_100 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 500 r r')
    (tv : DrawsWithin (fun f => as.expect f (newDeck 500 r)) r' I ε) (small : ε ≤ 1/3) :
    122 ≤ as.time (reference c) 500 r := by
  have counts := needs_draw_100 h tv small
  exact_mod_cast h.time_ge (by decide) c0 (t := 122) (by omega)

theorem time_ge_draw_100_hundredth {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 500 r r')
    (tv : DrawsWithin (fun f => as.expect f (newDeck 500 r)) r' I ε) (small : ε ≤ 1/100) :
    126 ≤ as.time (reference c) 500 r := by
  have counts := needs_draw_100 h tv (small.trans (by norm_num))
  have cuts := cuts_draw_100_hundredth h (handled_expect r as) (tv.mono small)
  exact_mod_cast h.time_ge (by decide) c0 (t := 126) (by omega)

end Shufflemath.HumanTime
