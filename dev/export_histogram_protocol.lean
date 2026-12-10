import Mathlib

/-!
# Executable reduced histogram protocol evaluator (serialized export)

A standalone, fully computable Lean counterpart of
`experiments/histogram_protocol.py`: the `p × c` histogram-table evaluator
with exact rational transitions over the quotient named-card allocation law
(colors are coarse-grained labels; the full per-card allocation is captured by
`prod_h choose(H_i,h,a_h) * choose(H_j,h,b_h)` selections).

It uses the SAME algorithm as the Python production evaluator — recursive
color-profile enumeration (NOT full permutation enumeration), state-by-state
propagation, and the factorial stationary closed form — so the two can be
cross-checked value-for-value.

Run via:

```bash
lake env lean --run dev/export_histogram_protocol.lean
```

The driver emits a `|`-separated serialization of exact rational masses for a
fixed set of contract cases (two-pile BL specialization, 3+ piles/3+ colors,
`k = 0`, zero categories, a zero-count color column, repeated destinations,
propagation over an ordered schedule, and stationary mass).  The Python test
`tests/test_histogram_protocol_lean.py` runs this driver and cross-checks
every emitted value against `experiments.histogram_protocol` — the actual
production API — so the executable evaluator is certified by computation
against the reference, not merely by a theorem about a noncomputable kernel.
-/

/-! ## Core evaluator (computable mirror of histogram_protocol.py) -/

/-- Recursive color-profile enumeration: all length-`c` vectors `a` with
`sum a = k` and `a_h ≤ bounds_h`, mirroring `histogram_protocol.profiles`.
Returns the empty list when `k > sum bounds` (no realizable profile). -/
def listProfiles (bounds : List Nat) (k : Nat) : List (List Nat) :=
  match bounds with
  | [] => if k = 0 then [[]] else []
  | b :: bs =>
      List.flatMap
        (fun a0 => List.map (fun rest => a0 :: rest) (listProfiles bs (k - a0)))
        (List.range (Nat.min b k + 1))

/-- `prod_h choose(counts_h, prof_h)`, the per-pile selection numerator. -/
def prodChoose (counts prof : List Nat) : Nat :=
  match counts, prof with
  | [], [] => 1
  | ch :: cs, ph :: ps => Nat.choose ch ph * prodChoose cs ps
  | _, _ => 0

/-- Row update `r - a + b` (`swap = false`) or `r - b + a` (`swap = true`). -/
def zipUpdate (r a b : List Nat) (swap : Bool) : List Nat :=
  match r, a, b with
  | rh :: rs, ah :: as, bh :: bs =>
      (if swap then rh - bh + ah else rh - ah + bh) :: zipUpdate rs as bs swap
  | _, _, _ => []

def getRow (table : List (List Nat)) (idx : Nat) : List Nat :=
  match table, idx with
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, n + 1 => getRow rs n

/-- Replace rows `i` and `j` by the updated rows `newI`, `newJ`. -/
def updateRow (table : List (List Nat)) (i j : Nat) (newI newJ : List Nat) :
    List (List Nat) :=
  go table 0
where
  go : List (List Nat) → Nat → List (List Nat)
    | [], _ => []
    | row :: rows, l =>
        if l = i then newI :: go rows (l + 1)
        else if l = j then newJ :: go rows (l + 1)
        else row :: go rows (l + 1)

/-- Add `m` to the entry for `dest` in the sparse association list `acc`,
appending a fresh entry when `dest` is absent (merging repeated destinations). -/
def addAssoc (dest : List (List Nat)) (m : Rat)
    (acc : List (List (List Nat) × Rat)) : List (List (List Nat) × Rat) :=
  match acc with
  | [] => [(dest, m)]
  | (d, n) :: rest =>
      if d = dest then (d, n + m) :: rest else (d, n) :: addAssoc dest m rest

/-- Exact outgoing law after one size-`k` exchange between piles `i` and `j`:
a sparse list of `(destination table, mass)` with repeated destinations merged.
Mirrors `histogram_protocol.transition_row`. -/
def transitionRow (table : List (List Nat)) (i j k : Nat) :
    List (List (List Nat) × Rat) :=
  let src := getRow table i
  let dst := getRow table j
  let denom : Rat := (Nat.choose src.sum k * Nat.choose dst.sum k : Nat)
  let pairs :=
    List.flatMap
      (fun a => List.map (fun b => (a, b)) (listProfiles dst k))
      (listProfiles src k)
  let weighted :=
    pairs.filterMap fun ab =>
      let a := ab.1
      let b := ab.2
      let num := prodChoose src a * prodChoose dst b
      if num = 0 then none
      else
        some (updateRow table i j (zipUpdate src a b false) (zipUpdate dst a b true),
          (num : Rat) / denom)
  weighted.foldl (fun acc p => addAssoc p.1 p.2 acc) []

/-! ## Propagation and stationary mass -/

/-- One propagation step: apply `transitionRow · i j k` to every table in the
law and merge. -/
def stepOnce (law : List (List (List Nat) × Rat)) (i j k : Nat) :
    List (List (List Nat) × Rat) :=
  law.foldl
    (fun acc tm =>
      (transitionRow tm.1 i j k).foldl (fun acc2 dm => addAssoc dm.1 (tm.2 * dm.2) acc2)
        acc)
    []

/-- Exact law after the ordered sequence of `(i, j, k)` steps, carried
state-by-state (no resets).  Mirrors `histogram_protocol.propagate`. -/
def propagateLaw (initial : List (List (List Nat) × Rat))
    (steps : List (Nat × Nat × Nat)) : List (List (List Nat) × Rat) :=
  steps.foldl (fun law s => stepOnce law s.1 s.2.1 s.2.2) initial

/-- Column (color) totals of a table. -/
def colSums (table : List (List Nat)) : List Nat :=
  match table with
  | [] => []
  | [r] => r
  | r :: r2 :: rs => List.zipWith Nat.add r (colSums (r2 :: rs))

def prodNat (l : List Nat) : Nat := l.foldl (fun x y => x * y) 1

/-- The uniform named-card allocation pushed through the histogram observation:
`prod_i n_i! * prod_h c_h! / (N! * prod_{i,h} H_i,h!)`.  Mirrors
`histogram_protocol.stationary_mass`. -/
def stationaryMass (table : List (List Nat)) : Rat :=
  let ns := table.map List.sum
  let totals := colSums table
  let num := prodNat (ns.map Nat.factorial) * prodNat (totals.map Nat.factorial)
  let den := Nat.factorial (ns.sum) * prodNat ((List.flatten table).map Nat.factorial)
  (num : Rat) / den

/-! ## Serialization -/

def rowCount (t : List (List Nat)) : Nat := t.length

def numCols (t : List (List Nat)) : Nat :=
  match t with
  | [] => 0
  | r :: _ => r.length

def serializeFlat (t : List (List Nat)) : String :=
  String.intercalate "," (List.map toString (List.flatten t))

def massNum (m : Rat) : String := toString m.num

def massDen (m : Rat) : String := toString m.den

def destLine (dest : List (List Nat)) (m : Rat) : String :=
  s!"D|{rowCount dest}|{numCols dest}|{serializeFlat dest}|{massNum m}|{massDen m}"

def transCaseLine (name : String) (i j k : Nat) (t : List (List Nat)) : String :=
  s!"C|transition|{name}|{i}|{j}|{k}|{rowCount t}|{numCols t}|{serializeFlat t}"

def propCaseLine (name : String) (t : List (List Nat))
    (steps : List (Nat × Nat × Nat)) : String :=
  let nsteps := steps.length
  let flatSteps :=
    String.intercalate ";" (steps.map fun s => s!"{s.1},{s.2.1},{s.2.2}")
  s!"C|propagate|{name}|{rowCount t}|{numCols t}|{serializeFlat t}|{nsteps}|{flatSteps}"

def statCaseLine (name : String) (t : List (List Nat)) : String :=
  s!"C|stationary|{name}|{rowCount t}|{numCols t}|{serializeFlat t}"

/-! ## Contract cases -/

def twoPile : List (List Nat) := [[1, 1, 0], [0, 1, 1]]
def threePile : List (List Nat) := [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
def zeroCat : List (List Nat) := [[], []]
def zeroColumn : List (List Nat) := [[1, 1, 0], [1, 0, 0]]
def repeated : List (List Nat) := [[1, 1], [1, 1]]

def emitTrans (name : String) (i j k : Nat) (t : List (List Nat)) : IO Unit := do
  IO.println (transCaseLine name i j k t)
  for row in transitionRow t i j k do
    IO.println (destLine row.1 row.2)

def emitProp (name : String) (t : List (List Nat))
    (steps : List (Nat × Nat × Nat)) : IO Unit := do
  IO.println (propCaseLine name t steps)
  for row in propagateLaw [(t, (1 : Rat))] steps do
    IO.println (destLine row.1 row.2)

def emitStat (name : String) (t : List (List Nat)) : IO Unit := do
  IO.println (statCaseLine name t)
  IO.println s!"S|{massNum (stationaryMass t)}|{massDen (stationaryMass t)}"

def main : IO Unit := do
  IO.println "HISTOGRAM_PROTOCOL_EXPORT_V1"
  -- two-pile Bernoulli–Laplace specialization
  emitTrans "two_pile_bl" 0 1 1 twoPile
  -- 3+ piles / 3+ colors
  emitTrans "three_pile" 0 1 1 threePile
  -- k = 0 identity
  emitTrans "k0" 0 1 0 threePile
  -- zero categories (c = 0), k = 0
  emitTrans "zero_cat_k0" 0 1 0 zeroCat
  -- a color column with zero cards, k > 0
  emitTrans "zero_column" 0 1 1 zeroColumn
  -- repeated destinations (two profile pairs land on one table)
  emitTrans "repeated" 0 1 1 repeated
  -- propagation: empty schedule and a two-step schedule
  emitProp "empty_sched" twoPile []
  emitProp "two_step" twoPile [(0, 1, 1), (0, 1, 1)]
  -- stationary mass
  emitStat "stat_two_pile" twoPile
  emitStat "stat_three_pile" threePile