module

public import Shufflemath.HumanTime.Descents
public import Shufflemath.HumanTime.FourCuts
public import Shufflemath.HumanTime.Headline

@[expose] public section

/-!
# What the usual ways to shuffle leave behind

* Counting a deck into piles, or cutting and stacking in any other way, adds no randomness (`Script.Plays.no_riffles`).
* Riffling the whole deck and nothing else: the exact distance (`Script.Plays.only_riffles`), so also the least number of riffles
  (`hundred_riffles`).  Seven riffles, the advice for 52 cards, leave 100 cards far from random (`seven_riffles`).
* Two halves that are shuffled apart and exchange cards once: that is three cuts, and never within 1/3, however long each half is
  shuffled (`one_swap`).
-/

namespace Shufflemath.HumanTime

open Finset Function FiniteDeck Equiv

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ} {as : Script ι} {r r' : ι}

/-- **Without a riffle there is one possible outcome**, so the deck is as far from random as it can be. -/
theorem Script.Plays.no_riffles (h : as.Plays cap n r r') (none : as.total Action.passCount (newView n r) = 0) :
    1 - 1 / n.factorial ≤ as.tv n r r' := by
  let _ : LT ι := ⟨fun _ _ => False⟩
  let _ : DecidableLT ι := fun _ _ => isFalse id
  have coins := coins_le as (newView n r) h.legal
  rw [none, mul_zero, Nat.le_zero] at coins
  have s := h.support le_rfl
  rw [coins, pow_zero] at s
  have f0 : (0 : ℝ) < n.factorial := by positivity
  rw [sub_le_comm, le_div_iff₀ f0]
  exact s

omit [Fintype ι] in
/-- Without a cut there is only one pile, and riffling it is all one can do. -/
lemma Script.Legal.only_riffles (h : as.Legal cap (newView n r)) (none : as.total Action.cutCount (newView n r) = 0) :
    (∃ m, as = List.replicate m (.riffle r)) ∧ ∀ i ≠ r, as.view (newView n r) i = [] := by
  induction as using List.reverseRecOn with
  | nil => exact ⟨⟨0, rfl⟩, fun i hi => onePile_other hi _⟩
  | append_singleton as a ih =>
    rw [Script.legal_snoc] at h
    rw [Script.total_snoc] at none
    obtain ⟨⟨m, e⟩, empty⟩ := ih h.1 (by omega)
    rw [Script.view_snoc]
    cases a with
    | riffle i =>
      have : i = r := by
        by_contra ne
        have := h.2.1
        rw [empty i ne] at this
        simp at this
      subst this
      refine ⟨⟨m + 1, by rw [e, List.replicate_succ']⟩, fun j hj => ?_⟩
      simp [Action.view, update_of_ne hj, empty j hj]
    | cut i j k => simp [Action.cutCount] at none
    | stack i j =>
      obtain ⟨ne, hi, hj⟩ := h.2
      have : i = r := by_contra fun c => hi (empty i c)
      have : j = r := by_contra fun c => hj (empty j c)
      exact absurd (by simp_all) ne

omit [Fintype ι] in
lemma riffles_passes (r : ι) (m : ℕ) (D : ι → List (Option ℕ)) : Script.total Action.passCount (List.replicate m (.riffle r)) D = m := by
  induction m generalizing D with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, Script.total, ih]; simp [Action.passCount, add_comm]

/-- **Riffling only, without a cut in between: the exact distance from uniform.** -/
theorem Script.Plays.only_riffles (h : as.Plays cap n r r') (h2 : 2 ≤ n) (none : as.total Action.cutCount (newView n r) = 0) :
    as.tv n r r' = (rifflePassTV n (as.total Action.passCount (newView n r)) : ℚ) := by
  obtain ⟨⟨m, e⟩, empty⟩ := h.legal.only_riffles none
  have : r' = r := by
    by_contra ne
    have := h.length
    rw [empty r' ne] at this
    simp at this; omega
  subst this
  rw [e, riffles_passes, riffles_tv_eq _ h2]

/-- So it takes at least `m` riffles, or a cut, if fewer than `m` riffles are not enough. -/
theorem Script.Plays.riffles_or_cut (h : as.Plays cap n r r') (h2 : 2 ≤ n) {ε : ℚ} (hε : as.tv n r r' ≤ ε) {m : ℕ}
    (few : ∀ q < m, ε < rifflePassTV n q) : m ≤ as.total Action.passCount (newView n r) ∨ 1 ≤ as.total Action.cutCount (newView n r) := by
  by_contra! c
  have e := h.only_riffles h2 (by omega)
  rw [e] at hε
  exact absurd (Rat.cast_le.mp hε) (not_le.mpr (few _ c.1))

/-- **Eleven riffles are the fewest for 99 or 100 cards** within 1/10, for hands that can riffle the whole deck: 11 are enough, and
whoever only riffles needs 11. -/
theorem hundred_riffles {n : ℕ} (hn : n = 99 ∨ n = 100) : rifflePassTV n 11 ≤ 1 / 10 ∧ ∀ q < 11, 1 / 10 < rifflePassTV n q := by
  rcases hn with rfl | rfl <;>
  · simp only [rifflePassTV, localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

/-- **Seven riffles, the well-known advice for 52 cards, leave 99 or 100 cards at more than 0.74.** -/
theorem seven_riffles {n : ℕ} (hn : n = 99 ∨ n = 100) : 74 / 100 < rifflePassTV n 7 := by
  rcases hn with rfl | rfl <;>
  · simp only [rifflePassTV, localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

/-- If 25 cards from a fixed group of at most 50 always reach a fixed group
of at most 50 places, a Commander deck is more than 0.381 from uniform.
The in-hand mixers may use any law. -/
theorem commander_quota {T : ((ι → List ℕ) → ℝ) → ℝ} (h : as.Plays cap n r r')
    (H : Handled n r as T) (hn : n = 99 ∨ n = 100) {A B : Finset (Fin n)}
    (ha : #A ≤ 50) (hb : #B ≤ 50) (forced : Never T fun S => drawCount A B (S r') < 25) :
    381 / 1000 < lawTV n T r' := by
  refine lt_of_lt_of_le ?_ (h.tv_ge_of_quota H ha hb (by omega) (by omega) forced)
  have num : 1000 * drawWays n 50 50 (25 ≤ ·) < 619 * n.choose 50 := by
    rcases hn with rfl | rfl <;>
      simp only [drawWays, Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  have real : 1000 * (drawWays n 50 50 (25 ≤ ·) : ℝ) < 619 * (n.choose 50 : ℝ) := by
    exact_mod_cast num
  have pos : (0 : ℝ) < n.choose 50 := by exact_mod_cast Nat.choose_pos (by omega : 50 ≤ n)
  rw [lt_sub_comm, div_lt_iff₀ pos]
  linarith

/-- **One exchange between two halves is never enough.**  With hands that hold at most half the deck, any way to shuffle that cuts at most three
times (the deck, and each half once to swap) stays more than 1/3 from uniform, however often the halves are riffled. -/
theorem one_swap (h : as.Plays cap n r r') (c4 : 4 ≤ cap) (half : 2 * cap ≤ n + 1) (three : as.total Action.cutCount (newView n r) ≤ 3) :
    1 / 3 < as.tv n r r' := by
  by_contra! c
  have := h.four_cuts c4 half le_rfl c
  omega

end Shufflemath.HumanTime
