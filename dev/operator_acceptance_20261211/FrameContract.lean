import Shufflemath.FiniteDeck.GeneralOptimizer

open Shufflemath Shufflemath.FiniteDeck Shufflemath.FiniteDeck.GeneralOptimizer

/-!
Operator supplement to the frozen 2026-12-10 consumer.
This is a fail-first candidate consumer; the review environment cannot run Lean.
Keep the existing C4/C5 consumer unchanged. A full-deck optimizer must not
certify coarse or non-original-owner point-mass tables. Guard feasibility,
not the conclusion of the operational soundness theorem.
-/

namespace OperatorFrameContract

@[reducible] def coarseCfg : GenConfig :=
  { N := 2, p := 2, n := fun _ => 1, c := 1,
    color := fun _ => 0, hsum := by decide }

def coarseT : Fin 2 → Fin 1 → Nat := fun _ _ => 1

def empty2 : GenCandidate 2 := { seq := [], r := fun _ => 0 }

-- Current budget is zero, but the physical kernel is identity on S2.
example : ¬ genFeasible coarseCfg coarseT 0 0 0 (1 / 4) empty2 := by
  native_decide

@[reducible] def owner4Cfg : GenConfig :=
  { N := 4, p := 2, n := fun _ => 2, c := 2,
    color := fun x => if x.val < 2 then 0 else 1, hsum := by decide }

def mixedT : Fin 2 → Fin 2 → Nat := fun _ _ => 1

def empty4 : GenCandidate 2 := { seq := [], r := fun _ => 4 }

-- Even matching color counts do not make an arbitrary mixed start table a
-- singleton owner fiber. Current budget = 11/24; deck TV is at least 5/6.
example : ¬ genFeasible owner4Cfg mixedT 0 0 4 (1 / 2) empty4 := by
  native_decide

@[reducible] def owner2Cfg : GenConfig :=
  { N := 2, p := 2, n := fun _ => 1, c := 2,
    color := fun x => x, hsum := by decide }

def owner2T : Fin 2 → Fin 2 → Nat := fun i j => if i = j then 1 else 0

def swap2 : GenCandidate 2 := { seq := [(0, 1, 1)], r := fun _ => 0 }

def self2 : GenCandidate 2 := { seq := [(0, 0, 0)], r := fun _ => 0 }

def tooLarge2 : GenCandidate 2 := { seq := [(0, 1, 2)], r := fun _ => 0 }

-- The same legal operation is acceptable with the correct size cutoff and
-- rejected with maxK=0. No domain enumeration is necessary to check this.
example : genFeasible owner2Cfg owner2T 1 1 0 (3 / 4) swap2 := by
  native_decide
example : ¬ genFeasible owner2Cfg owner2T 1 0 0 (3 / 4) swap2 := by
  native_decide
example : ¬ genFeasible owner2Cfg owner2T 1 1 0 (3 / 4) self2 := by
  native_decide
example : ¬ genFeasible owner2Cfg owner2T 1 2 0 (3 / 4) tooLarge2 := by
  native_decide

-- A legitimate owner-frame zero-step protocol can be certified at a loose
-- threshold. Do not reject all configurations/candidates to pass the negatives.
example : genFeasible owner2Cfg owner2T 0 0 0 (3 / 4) empty2 := by
  native_decide

end OperatorFrameContract
