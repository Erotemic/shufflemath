module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# What the main results talk about

Everything that `MainResults.lean` needs beyond Mathlib is in this file: piles of cards, the four things a person may do with them, the riffle,
what counts as well shuffled, and the time.  Read these definitions once and the main results mean what they say.

Cards are the numbers `0, 1, ..., n - 1` in the order in which the deck starts, the top card first.  The table is a row of piles, a list of lists,
numbered from 0 at the left.
-/

namespace Shufflemath.HumanTime

variable {α : Type*}

/-! ### The riffle -/

/-- Put two packets together.  Each letter says where the next card comes from: `false` is the first packet, `true` the second. -/
def merge : List Bool → List α → List α → List α
  | false :: w, a :: x, y => a :: merge w x y
  | true :: w, x, b :: y => b :: merge w x y
  | _, _, _ => []

/-- The riffle with word `w`: cut off as many cards as `w` has letters `false`, then put the two packets together as `w` says.
If all words of the length of the pile are equally likely, this is the Gilbert-Shannon-Reeds model: a binomial cut, then every way to interleave the
two packets equally likely. -/
def riffle (w : List Bool) (l : List α) : List α :=
  merge w (l.take (w.count false)) (l.drop (w.count false))

/-! ### Steps -/

/-- What a person can do. -/
inductive Step
  /-- Riffle pile `p`, `r` times. -/
  | riffle (p r : ℕ)
  /-- Keep the top `k` cards of pile `p`; the rest becomes the pile next to it. -/
  | cut (p k : ℕ)
  /-- Take pile `p` out of the row and put it back as pile `q`. -/
  | move (p q : ℕ)
  /-- Put pile `q` under pile `p`, its neighbour. -/
  | stack (p q : ℕ)
  deriving DecidableEq

/-- A way to shuffle is a fixed list of steps. -/
abbrev Steps := List Step

/-- What a step without chance does to the row. -/
def Step.rearrange : Step → List (List α) → List (List α)
  | riffle _ _, R => R
  | cut p k, R => (R.set p ((R.getD p []).take k)).insertIdx (p + 1) ((R.getD p []).drop k)
  | move p q, R => (R.eraseIdx p).insertIdx q (R.getD p [])
  | stack p q, R => (R.set p (R.getD p [] ++ R.getD q [])).eraseIdx q

/-- The average of `f` over what one riffle of pile `p` can lead to: all words of the length of the pile count alike. -/
noncomputable def Step.once (p : ℕ) (f : List (List ℕ) → ℝ) (R : List (List ℕ)) : ℝ :=
  (∑ w : Fin (R.getD p []).length → Bool, f (R.set p (HumanTime.riffle (List.ofFn w) (R.getD p [])))) / 2 ^ (R.getD p []).length

/-- The expected value of `f` after a step that is done to the row `R`. -/
noncomputable def Step.expect : Step → (List (List ℕ) → ℝ) → List (List ℕ) → ℝ
  | riffle p r, f => (once p)^[r] f
  | a, f => fun R => f (a.rearrange R)

/-- The expected value of `f` after all steps. -/
noncomputable def Steps.expect : Steps → (List (List ℕ) → ℝ) → List (List ℕ) → ℝ
  | [], f => f
  | a :: as, f => a.expect (Steps.expect as f)

/-! ### Which steps can be done

This depends only on the sizes of the piles, and the sizes are never random (`Step.sizes_eq` in `HumanTime/Steps.lean`). -/

/-- The sizes of the piles after a step. -/
def Step.sizes : Step → List ℕ → List ℕ
  | riffle _ _, s => s
  | cut p k, s => (s.set p k).insertIdx (p + 1) (s.getD p 0 - k)
  | move p q, s => (s.eraseIdx p).insertIdx q (s.getD p 0)
  | stack p q, s => (s.set p (s.getD p 0 + s.getD q 0)).eraseIdx q

/-- A step can be done, with at most `cap` cards in a riffle. -/
def Step.Ok (cap : ℕ) : Step → List ℕ → Prop
  | riffle p _, s => 2 ≤ s.getD p 0 ∧ s.getD p 0 ≤ cap
  | cut p k, s => 0 < k ∧ k < s.getD p 0
  | move p q, s => p < s.length ∧ q < s.length
  | stack p q, s => (q = p + 1 ∨ p = q + 1) ∧ p < s.length ∧ q < s.length

instance (cap : ℕ) : ∀ (a : Step) (s : List ℕ), Decidable (a.Ok cap s)
  | .riffle _ _, _ | .cut _ _, _ | .move _ _, _ | .stack _ _, _ => inferInstanceAs (Decidable (_ ∧ _))

/-- All steps can be done and leave the sizes `s'`. -/
def Steps.Ok (cap : ℕ) (s' : List ℕ) : Steps → List ℕ → Prop
  | [], s => s = s'
  | a :: as, s => a.Ok cap s ∧ Steps.Ok cap s' as (a.sizes s)

instance Steps.decidableOk (cap : ℕ) (s' : List ℕ) : ∀ (as : Steps) (s : List ℕ), Decidable (Steps.Ok cap s' as s)
  | [], _ => inferInstanceAs (Decidable (_ = _))
  | _ :: as, _ => have := decidableOk cap s' as; inferInstanceAs (Decidable (_ ∧ _))

/-! ### Well shuffled -/

/-- The deck that has card `σ k` at position `k`. -/
def deck {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun k => (σ k : ℕ)

/-- The chance of `E` for a perfectly shuffled deck: the share of all `n!` orders. -/
noncomputable def fairChance (n : ℕ) (E : Set (List ℕ)) : ℝ :=
  Nat.card {σ : Equiv.Perm (Fin n) // deck σ ∈ E} / n.factorial

/-- The chance that the deck is in `E` after the steps, all piles being put together from left to right. -/
noncomputable def Steps.chance (as : Steps) (start : List ℕ) (E : Set (List ℕ)) : ℝ :=
  as.expect ({R | R.flatten ∈ E}.indicator 1) [start]

/-- **The steps shuffle `n` cards up to `ε`**: they can be done with at most `hand` cards in a riffle, they begin and end with all cards in one pile, and
every event about the final order is as likely as for a perfectly shuffled deck, up to `ε` (total variation distance at most `ε`). -/
structure Shuffles (hand n : ℕ) (ε : ℝ) (as : Steps) : Prop where
  ok : as.Ok hand [n] [n]
  near : ∀ E : Set (List ℕ), |as.chance (List.range n) E - fairChance n E| ≤ ε

/-! ### Counting and time -/

/-- Riffles in all. -/
def Steps.riffles : Steps → ℕ
  | [] => 0
  | .riffle _ r :: as => r + Steps.riffles as
  | _ :: as => Steps.riffles as

/-- Cuts in all. -/
def Steps.cuts : Steps → ℕ
  | [] => 0
  | .cut _ _ :: as => 1 + Steps.cuts as
  | _ :: as => Steps.cuts as

/-- Seconds per action, by pile sizes; `move` is for carrying a packet past another pile. -/
structure Profile where
  riffle : ℕ → ℚ
  cut : ℕ → ℕ → ℚ
  stack : ℕ → ℕ → ℚ
  move : ℕ → ℚ

/-- Seconds for a step, by the sizes of the piles. -/
def Step.cost (P : Profile) : Step → List ℕ → ℚ
  | riffle p r, s => r * P.riffle (s.getD p 0)
  | cut p k, s => P.cut (s.getD p 0) k
  | move p _, s => P.move (s.getD p 0)
  | stack p q, s => P.stack (s.getD p 0) (s.getD q 0)

/-- Seconds for all steps. -/
def Steps.cost (P : Profile) : Steps → List ℕ → ℚ
  | [], _ => 0
  | a :: as, s => a.cost P s + Steps.cost P as (a.sizes s)

/-- `ρ` seconds a riffle, `x` a cut, `y` a stack and `c` a carried packet, whatever the sizes. -/
def constant (ρ x y c : ℚ) : Profile := ⟨fun _ => ρ, fun _ _ => x, fun _ _ => y, fun _ => c⟩

end Shufflemath.HumanTime
