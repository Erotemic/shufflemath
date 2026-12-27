module

public import Shufflemath.HumanTime.Commander
public import Shufflemath.HumanTime.Draws
public import Shufflemath.HumanTime.FiveHundred
public import Shufflemath.HumanTime.FourPiles
public import Shufflemath.HumanTime.Thousand

@[expose] public section

/-!
# One rule for any pile of up to 1000 cards

Fill the pile up with fillers to 100, 200, 500 or 1000 cards, shuffle it once by the plan for that number, and draw through it, skipping fillers and setting
used cards aside.  Whatever is asked about the draws of all games until the pile runs out, the chance is within 1/3 (or 1/10) of what it would be
with a perfectly shuffled pile.
-/

namespace Shufflemath.HumanTime

/-- The number of cards to fill up to. -/
def filled (m : ℕ) : ℕ := if m ≤ 100 then 100 else if m ≤ 200 then 200 else if m ≤ 500 then 500 else 1000

/-- Hands of 50 cards can shuffle `m` cards and fillers so that every event about the real cards is as likely as it should be, up to `ε`, in `k`
passes, cuts, stacks and carries. -/
def PileFair (m : ℕ) (ε : ℚ) (k : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays 50 (filled m) 0 0 ∧ as.total Action.tally (newView (filled m) 0) = k ∧
    ∀ (E : List ℕ → Prop) [DecidablePred E], |as.chance (filled m) 0 0 (fun l => E (l.filter (· < m))) - share m E| ≤ ε

lemma Reaches.pile {m : ℕ} {ε : ℚ} {k : ℕ × ℕ × ℕ × ℕ} (h : Reaches 50 (filled m) ε k) (hm : m ≤ 1000) : PileFair m ε k := by
  obtain ⟨p, as, plays, close, count⟩ := h
  exact ⟨p, as, plays, count, fun E _ => plays.fair_filled (by unfold filled; split_ifs <;> omega) close E⟩

/-- **Any pile of up to 1000 cards**, every draw within 1/3 of fair. -/
theorem big_pile_third {m : ℕ} (hm : m ≤ 1000) : PileFair m (1 / 3)
    (if m ≤ 100 then (44, 5, 5, 2) else if m ≤ 200 then (108, 27, 27, 22) else if m ≤ 500 then (290, 189, 189, 178) else (1414, 439, 439, 408)) := by
  refine Reaches.pile ?_ hm
  unfold filled
  split_ifs
  exacts [⟨_, _, (half_deck_third (N := 100) (by norm_num))⟩, ⟨_, _, FourPiles.third_reached⟩, ⟨_, _, FiveHundred.third_reached⟩, ⟨_, _, Thousand.third_reached⟩]

/-- **Any pile of up to 1000 cards**, every draw within 1/10 of fair. -/
theorem big_pile_tenth {m : ℕ} (hm : m ≤ 1000) : PileFair m (1 / 10)
    (if m ≤ 100 then (50, 5, 5, 2) else if m ≤ 200 then (127, 27, 27, 22) else if m ≤ 500 then (386, 189, 189, 178) else (1580, 439, 439, 408)) := by
  refine Reaches.pile ?_ hm
  unfold filled
  split_ifs
  exacts [⟨_, _, (half_deck_tenth (N := 100) (by norm_num))⟩, ⟨_, _, FourPiles.tenth_reached⟩, ⟨_, _, FiveHundred.tenth_reached⟩, ⟨_, _, Thousand.tenth_reached⟩]

end Shufflemath.HumanTime
