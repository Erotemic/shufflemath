module

public import Shufflemath.HumanTime.AnySize
public import Shufflemath.HumanTime.Exists
public import Shufflemath.HumanTime.UpperBound

@[expose] public section

/-!
# Every deck that fits in one hand, both directions

`r` riffles bring `n` cards within `n (n - 1) / 2 ^ (r + 1)` of uniform (`one_hand_reaches`).  With
`L = ⌊log₂ (n - 1)⌋`, `2 L + 1 + k` riffles are enough for `ε = 2 ^ -k`, and no legal script, with cuts or
without, takes less time than about `L - 1/2` riffles (`one_hand`).  So plain riffling is within a factor of
about two of the best possible as the deck grows, whatever a riffle, a cut and a stack cost, unless
cuts are nearly free.
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Finset Function FiniteDeck

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ}

/-- `m` riffles are enough once `n (n - 1) ≤ ε 2 ^ (m + 1)`. -/
theorem one_hand_reaches (h2 : 2 ≤ n) (hcap : n ≤ cap) {ε : ℚ} {m : ℕ} (hm : (n * (n - 1) : ℚ) ≤ ε * 2 ^ (m + 1)) :
    Reaches cap n ε (m, 0, 0, 0) := by
  have legal := riffles_legal (cap := cap) (0 : Fin 1) h2 hcap m (l := (List.range n).map some) (by simp)
  refine ⟨0, List.replicate m (.riffle 0), ⟨legal.1, legal.2⟩, (riffles_tv 0 h2 m).trans ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; exact_mod_cast hm
  · generalize newView n (0 : Fin 1) = D
    induction m generalizing D with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, Script.total]
      have : ∀ (m : ℕ) D, Script.total Action.tally (List.replicate m (.riffle (0 : Fin 1))) D = (m, 0, 0, 0) := by
        intro m
        induction m with
        | zero => exact fun _ => rfl
        | succ m ih => intro D; rw [List.replicate_succ, Script.total, ih]; simp [Action.tally, Action.passCount,
            Action.cutCount, Action.stackCount, Action.carryCount, add_comm]
      rw [this]; simp [Action.tally, Action.passCount, Action.cutCount, Action.stackCount, Action.carryCount, add_comm]

/-- A hand larger than the deck is of no use. -/
lemma Script.Plays.cap_le {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') : as.Plays n n r r' := by
  refine ⟨?_, h.ends⟩
  have := h.legal
  clear h
  induction as using List.reverseRecOn with
  | nil => trivial
  | append_singleton as a ih =>
    rw [Script.legal_snoc] at this ⊢
    refine ⟨ih this.1, ?_⟩
    obtain ⟨S, hS⟩ := (isLaw this.1).exists
    cases a with
    | riffle i => exact ⟨this.2.1, hS.le i⟩
    | cut i j k => exact this.2
    | stack i j => exact this.2

/-- **Passes alone**, for every deck and hand: if a cut and a stack cost at least `(L + 1) / (cap - 1)` riffles, no
script takes less time than about `(n - 1) / (cap - 1) · log₂ n` riffles. -/
theorem Script.Plays.time_ge_passes [LT ι] [DecidableLT ι] {as : Script ι} {r r' : ι} (h : as.Plays cap n r r')
    (hn : 3 ≤ n) (hM : 1 ≤ cap) {ε : ℝ} (h0 : 0 ≤ ε) (hε : as.tv n r r' ≤ ε) {ρ x y c : ℚ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    {L : ℕ} (hL : L = Nat.log 2 (n - 1)) (dear : ρ * (L + 1) ≤ (x + y) * (cap - 1)) :
    (ρ : ℝ) * ((n - 1) * (L - 1 / 2 - ε * (L ^ 2 + 3 * L + 8) / 2)) ≤ (cap - 1) * as.time (constant ρ x y c) n r := by
  have gaps := h.gaps_ge hn h0 hε hL
  have pass : ((as.total Action.gapCount (newView n r) : ℕ) : ℝ) ≤
      (cap - 1) * (as.total Action.passCount (newView n r) : ℕ) := by
    have : ((as.total Action.gapCount (newView n r) : ℕ) : ℝ) ≤
      ((cap - 1) * as.total Action.passCount (newView n r) : ℕ) := by exact_mod_cast gaps_le as _ h.legal
    rwa [Nat.cast_mul, Nat.cast_sub hM, Nat.cast_one] at this
  have price := h.time_constant_ge (ρ := ρ) (x := x) (y := y) (by omega) hc le_rfl
  have price := (Rat.cast_le (K := ℝ)).mpr price
  push_cast at price
  have hM' : (0 : ℝ) ≤ cap - 1 := by
    have : (1 : ℝ) ≤ cap := by exact_mod_cast hM
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left price hM')
  have dear := (Rat.cast_le (K := ℝ)).mpr dear
  push_cast at dear
  have hρ' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have one := mul_le_mul_of_nonneg_left (gaps.trans (add_le_add_left pass _)) hρ'
  have two := mul_le_mul_of_nonneg_right dear (Nat.cast_nonneg (α := ℝ) (as.total Action.cutCount (newView n r)))
  linarith

/-- **No script beats about `log₂ n` riffles**, for every deck and hand, if a cut and a stack cost at
least `(L + 1) / (n - 1)` riffles. -/
theorem Script.Plays.time_ge_hand [LT ι] [DecidableLT ι] {as : Script ι} {r r' : ι} (h : as.Plays cap n r r')
    (hn : 3 ≤ n) {ε : ℝ} (h0 : 0 ≤ ε) (hε : as.tv n r r' ≤ ε) {ρ x y c : ℚ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) {L : ℕ}
    (hL : L = Nat.log 2 (n - 1)) (dear : ρ * (L + 1) ≤ (x + y) * (n - 1)) :
    (ρ : ℝ) * (L - 1 / 2 - ε * (L ^ 2 + 3 * L + 8) / 2) ≤ as.time (constant ρ x y c) n r := by
  have hn' : (0 : ℝ) < n - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine le_of_mul_le_mul_left ?_ hn'
  linarith [h.cap_le.time_ge_passes hn (by omega) h0 hε hρ hc hL dear]

/-- **One hand, both directions**, for every deck of `3 ≤ n ≤ cap` cards, `ε = 2 ^ -k` and constant prices at which
a cut and a stack cost at least `(L + 1) / (n - 1)` riffles: riffling `2 L + 1 + k` times does it, and nothing takes less
time than `L - 1/2 - ε (L² + 3 L + 8) / 2` riffles. -/
theorem one_hand {n cap L : ℕ} (hn : 3 ≤ n) (hcap : n ≤ cap) (hL : L = Nat.log 2 (n - 1)) (k : ℕ) {ρ x y c : ℚ}
    (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (dear : ρ * (L + 1) ≤ (x + y) * (n - 1)) :
    (∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays cap n 0 0 ∧ as.tv n 0 0 ≤ ((1 / 2 ^ k : ℚ) : ℝ) ∧
      as.time (constant ρ x y c) n 0 = ρ * (2 * L + 1 + k)) ∧
    ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (as : Script ι) (r r' : ι), as.Plays cap n r r' →
      as.tv n r r' ≤ 1 / 2 ^ k →
        (ρ : ℝ) * (L - 1 / 2 - 1 / 2 ^ k * (L ^ 2 + 3 * L + 8) / 2) ≤ as.time (constant ρ x y c) n r := by
  refine ⟨?_, fun ι _ _ as r r' h tv => h.time_ge_hand hn (by positivity) tv hρ hc hL dear⟩
  have up : n ≤ 2 ^ (L + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n - 1)
    rw [← hL] at this; omega
  have hm : (n * (n - 1) : ℚ) ≤ 1 / 2 ^ k * 2 ^ (2 * L + 1 + k + 1) := by
    have up' : (n : ℚ) ≤ 2 ^ (L + 1) := by exact_mod_cast up
    have h3 : (3 : ℚ) ≤ n := by exact_mod_cast hn
    calc (n * (n - 1) : ℚ) ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := by
          refine mul_le_mul up' (by linarith) (by linarith) (by positivity)
      _ = _ := by rw [show 2 * L + 1 + k + 1 = k + ((L + 1) + (L + 1)) by ring, pow_add _ k,
          ← mul_assoc, one_div_mul_cancel (by positivity), one_mul, pow_add _ (L + 1)]
  obtain ⟨p, as, h1, h2, h3⟩ := (one_hand_reaches (cap := cap) (by omega) hcap hm).time
  exact ⟨p, as, h1, h2, by rw [h3]; push_cast; ring⟩

end Shufflemath.HumanTime
