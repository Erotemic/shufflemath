module

public import Shufflemath.HumanTime.Riffle

@[expose] public section

/-!
# Shuffling scripts: semantics, prices, legality

The declared physical grammar of the planner.  Cards are numbered `0, ..., n-1`
in their starting order and lie in piles, one per slot of a finite type `ι`; the slots form a
row.  A cut or a stack that reaches past another pile means carrying a packet of cards
(`Action.carryCount`), which has a price of its own.
`Script.expect as f S` is the expected value of `f` after running `as` from `S`.
A routing step of the planner is a sequence of cuts, free moves and stacks.
-/

namespace Shufflemath.HumanTime

open Function

variable {ι α : Type*} [DecidableEq ι]

inductive Action (ι : Type*)
  /-- One forward GSR pass over pile `i`. -/
  | riffle (i : ι)
  /-- Keep the top `k` cards of pile `i`; put the rest in the empty slot `j`. -/
  | cut (i j : ι) (k : ℕ)
  /-- Put pile `j` under pile `i`. -/
  | stack (i j : ι)

/-- Cut and stack act alike on real piles and on partial knowledge of them. -/
def doCut (i j : ι) (k : ℕ) (S : ι → List α) : ι → List α :=
  update (update S j ((S i).drop k)) i ((S i).take k)

def doStack (i j : ι) (S : ι → List α) : ι → List α :=
  update (update S i (S i ++ S j)) j []

namespace Action

/-- Expected value of `f` after one action. -/
noncomputable def expect : Action ι → ((ι → List ℕ) → ℝ) → (ι → List ℕ) → ℝ
  | riffle i, f => fun S => coin (S i).length fun w => f (update S i (HumanTime.riffle w (S i)))
  | cut i j k, f => fun S => f (doCut i j k S)
  | stack i j, f => fun S => f (doStack i j S)

/-- What is known for sure: `some c` marks a card `c` that was never riffled. -/
def view : Action ι → (ι → List (Option ℕ)) → (ι → List (Option ℕ))
  | riffle i, D => update D i (List.replicate (D i).length none)
  | cut i j k, D => doCut i j k D
  | stack i j, D => doStack i j D

def Legal (cap : ℕ) : Action ι → (ι → List (Option ℕ)) → Prop
  | riffle i, D => 2 ≤ (D i).length ∧ (D i).length ≤ cap
  | cut i j k, D => i ≠ j ∧ D j = [] ∧ 0 < k ∧ k < (D i).length
  | stack i j, D => i ≠ j ∧ D i ≠ [] ∧ D j ≠ []

def gapCount : Action ι → (ι → List (Option ℕ)) → ℕ
  | riffle i, D => (D i).length - 1
  | _, _ => 0

/-- Coins tossed, one per riffled card. -/
def coinCount : Action ι → (ι → List (Option ℕ)) → ℕ
  | riffle i, D => (D i).length
  | _, _ => 0

def passCount : Action ι → (ι → List (Option ℕ)) → ℕ
  | riffle _, _ => 1
  | _, _ => 0

def cutCount : Action ι → (ι → List (Option ℕ)) → ℕ
  | cut _ _ _, _ => 1
  | _, _ => 0

def stackCount : Action ι → (ι → List (Option ℕ)) → ℕ
  | stack _ _, _ => 1
  | _, _ => 0

end Action

/-- Another pile lies between slots `i` and `j`; `s` gives the sizes. -/
def Apart [LT ι] (i j : ι) (s : ι → ℕ) : Prop := ∃ x, (i < x ∧ x < j ∨ j < x ∧ x < i) ∧ s x ≠ 0

instance [LT ι] [DecidableLT ι] [Fintype ι] (i j : ι) (s : ι → ℕ) : Decidable (Apart i j s) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- Packets carried past another pile. -/
def Action.carryCount [LT ι] [DecidableLT ι] [Fintype ι] : Action ι → (ι → List (Option ℕ)) → ℕ
  | riffle _, _ => 0
  | cut i j _, D => if Apart i j fun x => (D x).length then 1 else 0
  | stack i j, D => if Apart i j fun x => (D x).length then 1 else 0

/-- Riffle passes, cuts, stacks and carried packets. -/
def Action.tally [LT ι] [DecidableLT ι] [Fintype ι] (a : Action ι) (D : ι → List (Option ℕ)) :
    ℕ × ℕ × ℕ × ℕ := (a.passCount D, a.cutCount D, a.stackCount D, a.carryCount D)

/-- Seconds per action, by pile sizes; `move` is for carrying a packet past another pile. -/
structure Profile where
  riffle : ℕ → ℚ
  cut : ℕ → ℕ → ℚ
  stack : ℕ → ℕ → ℚ
  move : ℕ → ℚ

def Action.price [LT ι] [DecidableLT ι] [Fintype ι] (P : Profile) : Action ι → (ι → List (Option ℕ)) → ℚ
  | riffle i, D => P.riffle (D i).length
  | cut i j k, D => P.cut (D i).length k +
      if Apart i j fun x => (D x).length then P.move ((D i).length - k) else 0
  | stack i j, D => P.stack (D i).length (D j).length +
      if Apart i j fun x => (D x).length then P.move (D j).length else 0

abbrev Script (ι : Type*) := List (Action ι)

namespace Script

noncomputable def expect : Script ι → ((ι → List ℕ) → ℝ) → (ι → List ℕ) → ℝ
  | [], f => f
  | a :: as, f => a.expect (expect as f)

def view : Script ι → (ι → List (Option ℕ)) → (ι → List (Option ℕ))
  | [], D => D
  | a :: as, D => view as (a.view D)

def Legal (cap : ℕ) : Script ι → (ι → List (Option ℕ)) → Prop
  | [], _ => True
  | a :: as, D => a.Legal cap D ∧ Legal cap as (a.view D)

/-- Add up a per-action quantity along the script. -/
def total {M : Type*} [AddMonoid M] (q : Action ι → (ι → List (Option ℕ)) → M) :
    Script ι → (ι → List (Option ℕ)) → M
  | [], _ => 0
  | a :: as, D => q a D + total q as (a.view D)

lemma expect_snoc (as : Script ι) (a : Action ι) (f : (ι → List ℕ) → ℝ) :
    expect (as ++ [a]) f = expect as (a.expect f) := by
  induction as with
  | nil => rfl
  | cons b as ih => simp [expect, ih]

lemma view_snoc (as : Script ι) (a : Action ι) (D : ι → List (Option ℕ)) :
    view (as ++ [a]) D = a.view (view as D) := by
  induction as generalizing D with
  | nil => rfl
  | cons b as ih => simp [view, ih]

lemma legal_snoc (cap : ℕ) (as : Script ι) (a : Action ι) (D : ι → List (Option ℕ)) :
    Legal cap (as ++ [a]) D ↔ Legal cap as D ∧ a.Legal cap (view as D) := by
  induction as generalizing D with
  | nil => simp [Legal, view]
  | cons b as ih => simp [Legal, view, ih, and_assoc]

lemma total_snoc {M : Type*} [AddMonoid M] (q : Action ι → (ι → List (Option ℕ)) → M)
    (as : Script ι) (a : Action ι) (D : ι → List (Option ℕ)) :
    total q (as ++ [a]) D = total q as D + q a (view as D) := by
  induction as generalizing D with
  | nil => simp [total, view]
  | cons b as ih => simp [total, view, ih, add_assoc]

end Script

/-- One pile holding `l`, in slot `r`. -/
def onePile (r : ι) (l : List α) : ι → List α := update (fun _ => []) r l

/-- A new deck in slot `r`, and everything being known about it. -/
abbrev newDeck (n : ℕ) (r : ι) : ι → List ℕ := onePile r (List.range n)

abbrev newView (n : ℕ) (r : ι) : ι → List (Option ℕ) := onePile r ((List.range n).map some)

/-- The deck that has card `σ k` at position `k`. -/
def deck {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun k => (σ k : ℕ)

/-- Probability, under the law `T`, of ending as deck `σ` in slot `r'`. -/
noncomputable def lawProb {n : ℕ} (T : ((ι → List ℕ) → ℝ) → ℝ) (r' : ι) (σ : Equiv.Perm (Fin n)) : ℝ :=
  open Classical in T fun S => if S = onePile r' (deck σ) then 1 else 0

/-- Total variation distance of the final deck from uniform under the law `T`. -/
noncomputable def lawTV (n : ℕ) (T : ((ι → List ℕ) → ℝ) → ℝ) (r' : ι) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), |lawProb T r' σ - 1 / n.factorial|) / 2

/-- Probability that `as`, run on a new deck in slot `r`, ends as deck `σ` in slot `r'`. -/
noncomputable def Script.prob {n : ℕ} (as : Script ι) (r r' : ι) (σ : Equiv.Perm (Fin n)) : ℝ :=
  lawProb (fun f => as.expect f (newDeck n r)) r' σ

/-- Full-deck total variation distance from uniform at the end of the script. -/
noncomputable def Script.tv (n : ℕ) (as : Script ι) (r r' : ι) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), |as.prob r r' σ - 1 / n.factorial|) / 2

/-- A legal way to shuffle `n` cards: from one pile in slot `r` to one in `r'`. -/
structure Script.Plays (cap n : ℕ) (as : Script ι) (r r' : ι) : Prop where
  legal : as.Legal cap (newView n r)
  ends : ∀ i ≠ r', as.view (newView n r) i = []

/-- Seconds the script takes. -/
def Script.time [LT ι] [DecidableLT ι] [Fintype ι] (P : Profile) (n : ℕ) (as : Script ι) (r : ι) : ℚ :=
  as.total (Action.price P) (newView n r)

end Shufflemath.HumanTime
