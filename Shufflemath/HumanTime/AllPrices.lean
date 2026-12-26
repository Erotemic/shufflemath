module

public import Shufflemath.HumanTime.EveryDeckFactor

@[expose] public section

/-!
# From the counts of a plan to a factor at all prices

`WithinFactor cap N ε δ F`: one script gets within `ε` of uniform, and at all constant prices at which carrying a packet costs no more than a
cut and a stack it takes at most `F` times as long as any script that gets within `δ`.  `Reaches.within` reads this off the counts of a
plan: riffles are compared by the number of orders, cuts, stacks and carries by the least number of cuts.
-/

namespace Shufflemath.HumanTime

/-- One script is within a factor `F` of the fastest, at all these prices. -/
def WithinFactor (cap N : ℕ) (ε δ : ℝ) (F : ℚ) : Prop :=
  ∃ (t : ℕ) (as : Script (Fin (t + 1))), as.Plays cap N 0 0 ∧ as.tv N 0 0 ≤ ε ∧
    ∀ ρ x y c : ℚ, 0 ≤ ρ → 0 ≤ c → c ≤ x + y →
      ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap N r r' → bs.tv N r r' ≤ δ →
        as.time (constant ρ x y c) N 0 ≤ F * bs.time (constant ρ x y c) N r

/-- Every script that gets within `δ` has at least `s` cuts. -/
def NeedsCuts (cap N : ℕ) (δ : ℝ) (s : ℕ) : Prop :=
  ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap N r r' → bs.tv N r r' ≤ δ →
    s ≤ bs.total Action.cutCount (newView N r)

/-- Every script needs `orderBits N / cap` passes: about `log₂ N!` bits. -/
def orderBits (N : ℕ) : ℕ := Nat.log 2 N.factorial - Nat.log 2 (N - 1) - 1

variable {cap N P C M s : ℕ} {ε : ℚ} {δ : ℝ} {F : ℚ}

lemma orderBits_pos (hN : 4 ≤ N) : 0 < orderBits N := by have := orders_large hN; unfold orderBits; omega

/-- **Counts give a factor.** -/
theorem Reaches.within (h : Reaches cap N ε (P, C, C, M)) (hN : 2 ≤ N) (cap0 : 0 < cap) (small : 1 / N + δ < 1)
    (cuts : NeedsCuts cap N δ s) (F0 : 0 ≤ F) (hP : (P * cap : ℕ) ≤ F * orderBits N) (hC : (C + M : ℕ) ≤ F * s) :
    WithinFactor cap N ε δ F := by
  obtain ⟨t, as, h1, h2, h3⟩ := h.time
  refine ⟨t, as, h1, h2, fun ρ x y c hρ hc hcx ι _ _ bs r r' play hδ => ?_⟩
  obtain ⟨-, PD⟩ := passes_general play hN hδ small
  have D := cuts ι bs r r' play hδ
  set P' := bs.total Action.passCount (newView N r)
  set C' := bs.total Action.cutCount (newView N r)
  have PD : (orderBits N : ℚ) ≤ cap * P' := by exact_mod_cast (by unfold orderBits; omega : orderBits N ≤ cap * P')
  have forCuts : ((C + M : ℕ) : ℚ) ≤ F * C' := hC.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast D) F0)
  have forPasses : (P : ℚ) ≤ F * P' := by
    have a := hP.trans (mul_le_mul_of_nonneg_left PD F0)
    push_cast at a
    exact le_of_mul_le_mul_right (a.trans (le_of_eq (by ring))) (by exact_mod_cast cap0 : (0 : ℚ) < cap)
  have hxy : 0 ≤ x + y := hc.trans hcx
  have f := mul_le_mul_of_nonneg_left (play.time_constant_ge (ρ := ρ) (x := x) (y := y) (c := c) (by omega) hc le_rfl) F0
  have p := mul_le_mul_of_nonneg_left forPasses hρ
  have q := mul_le_mul_of_nonneg_left forCuts hxy
  have m := mul_le_mul_of_nonneg_right hcx (Nat.cast_nonneg (α := ℚ) M)
  rw [h3]
  push_cast at q
  linarith

/-- **The same when the least passes `p` and cuts `s` are known**: the factor is the larger of the two quotients. -/
theorem Reaches.within_counts {p : ℕ} (h : Reaches cap N ε (P, C, C, M)) (hN : 0 < N)
    (least : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays cap N r r' → bs.tv N r r' ≤ δ →
      p ≤ bs.total Action.passCount (newView N r) ∧ s ≤ bs.total Action.cutCount (newView N r))
    (F0 : 0 ≤ F) (hP : P ≤ F * p) (hC : (C + M : ℕ) ≤ F * s) : WithinFactor cap N ε δ F := by
  obtain ⟨t, as, h1, h2, h3⟩ := h.time
  refine ⟨t, as, h1, h2, fun ρ x y c hρ hc hcx ι _ _ bs r r' play hδ => ?_⟩
  obtain ⟨PD, D⟩ := least ι bs r r' play hδ
  have forCuts := hC.trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ).mpr D) F0)
  have forPasses := hP.trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ).mpr PD) F0)
  have f := mul_le_mul_of_nonneg_left (play.time_constant_ge (ρ := ρ) (x := x) (y := y) (c := c) hN hc le_rfl) F0
  have a := mul_le_mul_of_nonneg_left forPasses hρ
  have b := mul_le_mul_of_nonneg_left forCuts (hc.trans hcx)
  have m := mul_le_mul_of_nonneg_right hcx (Nat.cast_nonneg (α := ℚ) M)
  rw [h3]
  push_cast at b
  linarith

lemma WithinFactor.mono {ε' : ℝ} {δ' : ℝ} {F' : ℚ} {ε : ℝ} (h : WithinFactor cap N ε δ F) (hN : 0 < N) (hε : ε ≤ ε') (hδ : δ' ≤ δ) (hF : F ≤ F') :
    WithinFactor cap N ε' δ' F' := by
  obtain ⟨t, as, h1, h2, h3⟩ := h
  refine ⟨t, as, h1, h2.trans hε, fun ρ x y c hρ hc hcx ι _ _ bs r r' play tv =>
    (h3 ρ x y c hρ hc hcx ι bs r r' play (tv.trans hδ)).trans (mul_le_mul_of_nonneg_right hF ?_)⟩
  exact play.time_constant_ge hN hc (add_nonneg (mul_nonneg hρ (Nat.cast_nonneg _)) (mul_nonneg (hc.trans hcx) (Nat.cast_nonneg _)))

end Shufflemath.HumanTime
