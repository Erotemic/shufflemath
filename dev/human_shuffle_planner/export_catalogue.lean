import Shufflemath.HumanTime.Catalogue

/-!
Writes `catalogue` (`Shufflemath/HumanTime/Catalogue.lean`) for the planner, one entry a line, tab separated:
cards, cap, epsilon, slots, least seconds at `sizeDependent` or `-`, lower bounds `a,b,w;...`, actions.
`r3*16`: riffle slot 3 16 times; `c0,2,50`: keep 50 cards in slot 0, the rest goes to slot 2; `s0,2`: slot 2 goes under slot 0.

    lake env lean --run dev/human_shuffle_planner/export_catalogue.lean > experiments/human_shuffle/catalogue.tsv
-/

open Shufflemath.HumanTime

def words {n : Nat} : List (Action (Fin n)) → List String
  | [] => []
  | .riffle i :: as =>
    let more := as.takeWhile fun | .riffle j => j == i | _ => false
    s!"r{i.val}*{more.length + 1}" :: words (as.drop more.length)
  | .cut i j k :: as => s!"c{i.val},{j.val},{k}" :: words as
  | .stack i j :: as => s!"s{i.val},{j.val}" :: words as
termination_by as => as.length
decreasing_by all_goals simp

def main : IO Unit := do
  for e in catalogue do
    let low := ";".intercalate <| e.low.map fun (a, b, w) => s!"{a},{b},{w}"
    let sized := match e.sized with | some t => toString t | none => "-"
    IO.println <| "\t".intercalate [toString e.cards, toString e.cap, toString e.ε, toString (e.slots + 1), sized, low, " ".intercalate (words e.plan)]
