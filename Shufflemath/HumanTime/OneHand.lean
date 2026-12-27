module

public import Shufflemath.HumanTime.Descents
public import Shufflemath.HumanTime.ShareBound
public import Shufflemath.HumanTime.Exists
public import Shufflemath.HumanTime.UpperBound

@[expose] public section

/-!
# Every deck that fits in one hand, both directions

With `L = ⌊log₂ (n - 1)⌋`, about `(3 / 2) L + k + 3` riffles are enough for `ε = 2 ^ -k`, and no legal script, with cuts or
without, takes less time than `(1 - 3 ε / 2) L - 2` riffles (`one_hand`).  So plain riffling is within a fixed factor of
the best possible, about 3 / 2 for small `ε`, whatever a riffle, a cut and a stack cost, unless cuts are nearly free.
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Finset Function FiniteDeck

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ}

lemma one_hand_tally (m : ℕ) :
    Script.total Action.tally (List.replicate m (.riffle (0 : Fin 1))) (newView n 0) = (m, 0, 0, 0) := by
  generalize newView n (0 : Fin 1) = D
  induction m generalizing D with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, Script.total, ih]
    simp [Action.tally, Action.passCount, Action.cutCount, Action.stackCount, Action.carryCount, add_comm]

/-- `m` riffles are enough once their own distance is small enough. -/
theorem one_hand_reaches (h2 : 2 ≤ n) (hcap : n ≤ cap) {ε : ℚ} {m : ℕ} (hm : rifflePassTV n m ≤ ε) :
    Reaches cap n ε (m, 0, 0, 0) := by
  have legal := riffles_legal (cap := cap) (0 : Fin 1) h2 hcap m (l := (List.range n).map some) (by simp)
  exact ⟨0, List.replicate m (.riffle 0), ⟨legal.1, legal.2⟩, (riffles_tv_eq 0 h2 m).le.trans (by exact_mod_cast hm), one_hand_tally m⟩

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

/-- A count of gaps and cuts, priced: if a cut and a stack cost at least the `Λ / (cap - 1)` riffles that a cut can save. -/
theorem Script.Plays.time_ge_of_gaps [LT ι] [DecidableLT ι] {as : Script ι} {r r' : ι} (h : as.Plays cap n r r')
    (hn : 0 < n) (hM : 1 ≤ cap) {ρ x y c : ℚ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) {Λ : ℕ} (dear : ρ * Λ ≤ (x + y) * (cap - 1)) {B : ℝ}
    (gaps : B ≤ as.total Action.gapCount (newView n r) + Λ * as.total Action.cutCount (newView n r)) :
    (ρ : ℝ) * B ≤ (cap - 1) * as.time (constant ρ x y c) n r := by
  have pass : ((as.total Action.gapCount (newView n r) : ℕ) : ℝ) ≤
      (cap - 1) * (as.total Action.passCount (newView n r) : ℕ) := by
    have : ((as.total Action.gapCount (newView n r) : ℕ) : ℝ) ≤
      ((cap - 1) * as.total Action.passCount (newView n r) : ℕ) := by exact_mod_cast gaps_le as _ h.legal
    rwa [Nat.cast_mul, Nat.cast_sub hM, Nat.cast_one] at this
  have price := h.time_constant_ge (ρ := ρ) (x := x) (y := y) hn hc le_rfl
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

/-- **Passes alone**, for every deck and hand: if a cut and a stack cost at least `L / (cap - 1)` riffles, no
script takes less time than about `(1 - 3 ε / 2) (n - 1) / (cap - 1) · log₂ n` riffles. -/
theorem Script.Plays.time_ge_passes [LT ι] [DecidableLT ι] {as : Script ι} {r r' : ι} (h : as.Plays cap n r r')
    (hn : 3 ≤ n) (hM : 1 ≤ cap) {ε : ℝ} (hε : as.tv n r r' ≤ ε) {ρ x y c : ℚ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    {L : ℕ} (hL : L = Nat.log 2 (n - 1)) (dear : ρ * L ≤ (x + y) * (cap - 1)) :
    (ρ : ℝ) * ((n - 1) * (L - 2 - 3 / 2 * ε * L)) ≤ (cap - 1) * as.time (constant ρ x y c) n r :=
  h.time_ge_of_gaps (by omega) hM hρ hc dear (h.gaps_ge_share hn hε hL)

/-- **No script beats about `log₂ n` riffles**, for every deck and hand, if a cut and a stack cost at
least `L / (n - 1)` riffles. -/
theorem Script.Plays.time_ge_hand [LT ι] [DecidableLT ι] {as : Script ι} {r r' : ι} (h : as.Plays cap n r r')
    (hn : 3 ≤ n) {ε : ℝ} (hε : as.tv n r r' ≤ ε) {ρ x y c : ℚ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) {L : ℕ}
    (hL : L = Nat.log 2 (n - 1)) (dear : ρ * L ≤ (x + y) * (n - 1)) :
    (ρ : ℝ) * (L - 2 - 3 / 2 * ε * L) ≤ as.time (constant ρ x y c) n r := by
  have hn' : (0 : ℝ) < n - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine le_of_mul_le_mul_left ?_ hn'
  linarith [h.cap_le.time_ge_passes hn (by omega) hε hρ hc hL dear]

/-- **One hand, both directions**, for every deck of `3 ≤ n ≤ cap` cards, `ε = 2 ^ -k` and constant prices at which
a cut and a stack cost at least `L / (n - 1)` riffles: riffling `riffles L (k + 1) ≤ (3 / 2) L + k + 3` times does it, and nothing takes less
time than `(1 - 3 ε / 2) L - 2` riffles. -/
theorem one_hand {n cap L : ℕ} (hn : 3 ≤ n) (hcap : n ≤ cap) (hL : L = Nat.log 2 (n - 1)) (k : ℕ) {ρ x y c : ℚ}
    (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (dear : ρ * L ≤ (x + y) * (n - 1)) :
    (∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays cap n 0 0 ∧ as.tv n 0 0 ≤ ((1 / 2 ^ k : ℚ) : ℝ) ∧
      as.time (constant ρ x y c) n 0 = ρ * riffles L (k + 1)) ∧
    ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (as : Script ι) (r r' : ι), as.Plays cap n r r' →
      as.tv n r r' ≤ 1 / 2 ^ k →
        (ρ : ℝ) * (L - 2 - 3 / 2 * (1 / 2 ^ k) * L) ≤ as.time (constant ρ x y c) n r := by
  refine ⟨?_, fun ι _ _ as r r' h tv => h.time_ge_hand hn tv hρ hc hL dear⟩
  have half : (1 / 2 ^ (k + 1) : ℚ) ≤ 1 / 2 := by
    rw [pow_succ]; exact one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num)))
  have near := rifflePassTV_le_cube (n := n) (by omega) (t := 1 / 2 ^ (k + 1)) (by positivity) half (cube_le hL (k + 1))
  obtain ⟨p, as, h1, h2, h3⟩ := (one_hand_reaches (cap := cap) (ε := 1 / 2 ^ k) (by omega) hcap
    (near.trans (le_of_eq (by rw [pow_succ]; field_simp)))).time
  exact ⟨p, as, h1, h2, by rw [h3]; push_cast; ring⟩

end Shufflemath.HumanTime
