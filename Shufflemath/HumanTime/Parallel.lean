module

public import Shufflemath.HumanTime.Steps

@[expose] public section

/-!
# Sharing independent riffles

All handling stays serial. Between handling steps each pile has one
owner, who finishes its riffles before the next handling step. Independent
riffles have the same law in every order. A round trip for each pile
leaving the dealer is charged outside the concurrent work.
-/

namespace Shufflemath.HumanTime

open Function Finset

namespace Parallel

/-- The two coin words are independent. Each changes only its own pile. -/
theorem once_commute (i j : ℕ) : Function.Commute (Step.once i) (Step.once j) := by
  by_cases h : i = j
  · subst j
    exact Function.Commute.refl _
  intro f
  funext R
  have hn : j ≠ i := Ne.symm h
  simp only [Step.once_eq_coin, List.getD_eq_getElem?_getD, List.getElem?_set_ne h,
    List.getElem?_set_ne hn, List.set_comm _ _ h]
  simp only [coin_eq_sum, ← sum_div]
  rw [sum_comm, div_right_comm]

abbrev Job := ℕ × ℕ

def steps (jobs : List Job) : Steps := jobs.map fun (i, r) => .riffle i r

/-- Any interleaving of the jobs in one round preserves every test,
including tests of the final deck after the rest of the script. -/
theorem perm_expect {a b : List Job} (h : a.Perm b) (f : List (List ℕ) → ℝ) :
    (steps a).expect f = (steps b).expect f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [steps, List.map_cons, Steps.expect] at *; rw [ih]
  | swap x y l =>
    exact ((once_commute y.1 x.1).iterate_iterate y.2 x.2) ((steps l).expect f)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- The complete deck law is unchanged in any surrounding script. -/
theorem perm_chance {a b : List Job} (h : a.Perm b) (before after : Steps)
    (start : List ℕ) (E : Set (List ℕ)) :
    (before ++ steps a ++ after).chance start E =
    (before ++ steps b ++ after).chance start E := by
  simp only [Steps.chance, Steps.expect_append, perm_expect h]


/-- The zero-based inclusive step range and one list of piles per player.
Player zero is the dealer. -/
structure Round where
  first : ℕ
  last : ℕ
  groups : List (List ℕ)
  work : ℚ
  fee : ℚ

/-- The end of a maximal consecutive run of riffles and the duration
of every job, stored in reverse order. -/
abbrev Batch := ℕ × List (ℕ × ℚ)

def flush (i : ℕ) (jobs : List (ℕ × ℚ)) (rest : List Batch) : List Batch :=
  if jobs.isEmpty then rest else (i, jobs) :: rest

def batches (P : Profile) (s : List ℕ) (i : ℕ) (jobs : List (ℕ × ℚ)) : Steps → List Batch
  | [] => flush i jobs []
  | .riffle j r :: as =>
    batches P s (i+1) ((j, Step.cost P (.riffle j r) s) :: jobs) as
  | a :: as => flush i jobs (batches P (a.sizes s) (i+1) [] as)

/-- Every active pile has a unique owner. The duration is the largest
individual load plus a serial round trip for each delegated pile. -/
def Round.valid (players : ℕ) (trip : ℚ) (r : Round) (batch : Batch) : Bool :=
  let piles := batch.2.map Prod.fst
  let assigned := r.groups.flatten
  let load := fun group : List ℕ =>
    ((batch.2.filter fun job => group.contains job.1).map Prod.snd).sum
  r.first + piles.length == batch.1 && r.last + 1 == batch.1 &&
    decide (r.groups.length ≤ players) && r.groups.all (fun g => !g.isEmpty) &&
    decide assigned.Nodup && piles.all assigned.contains && assigned.all piles.contains &&
    r.work == (r.groups.map load).foldl max 0 &&
    r.fee == (r.groups.tail.flatten.length : ℚ) * trip

/-- Check a proposed assignment against the very same steps and prices
as the serial answer. The reported time concerns this assignment only. -/
def valid (n players : ℕ) (P : Profile) (trip : ℚ) (as : Steps) (rounds : List Round)
    (handling fees total : ℚ) : Bool :=
  let bs := batches P [n] 0 [] as
  decide (0 < players) && decide (0 ≤ trip) && rounds.length == bs.length &&
    (rounds.zip bs).all (fun z => z.1.valid players trip z.2) &&
    handling == as.cost { P with riffle := fun _ => 0 } [n] &&
    fees == (rounds.map Round.fee).sum &&
    total == handling + fees + (rounds.map Round.work).sum

end Parallel

end Shufflemath.HumanTime
