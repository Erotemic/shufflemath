module

public import Shufflemath.ProtocolCertificate

@[expose] public section

namespace Shufflemath.Nov28Seeds

-- UNCOMPILED CANDIDATES. Check each in isolation on the pinned toolchain.
-- These algebraic statements must stay generic, before Fin 99 specialization.
open FiniteKernel

variable {X : Type*}

 theorem compList_append_seed (xs ys : List (FiniteKernel X X)) :
    compList (xs ++ ys) = comp (compList xs) (compList ys) := by
  induction xs with
  | nil => simp only [List.nil_append, compList_nil, comp_id_left]
  | cons k xs ih =>
    simp only [List.cons_append, compList_cons, ih, comp_assoc]

 theorem compPow_head_seed (k : FiniteKernel X X) (n : Nat) :
    comp k (compPow k n) = compPow k (n+1) := by
  induction n with
  | zero => simp only [compPow_zero, compPow_succ, comp_id_left, comp_id_right]
  | succ n ih =>
    calc
      comp k (compPow k (n+1)) = comp k (comp (compPow k n) k) := by rw [compPow_succ]
      _ = comp (comp k (compPow k n)) k := (comp_assoc _ _ _).symm
      _ = comp (compPow k (n+1)) k := congrArg (fun z => comp z k) ih
      _ = compPow k (n+1+1) := (compPow_succ _ _).symm

 theorem compList_replicate_seed (k : FiniteKernel X X) (n : Nat) :
    compList (List.replicate n k) = compPow k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, compList_cons, ih, compPow_head_seed]

-- Distinct typed actions. Keep physical selection cost and riffle costs explicit.
def terminalOps (s l r : CostedKernel X) (e a b : Nat) : List (CostedKernel X) :=
  List.replicate e s ++ List.replicate a l ++ List.replicate b r

 theorem terminalOps_kernel (s l r : CostedKernel X) (e a b : Nat) :
    ProtocolCertificate.kernelOfCosted (terminalOps s l r e a b) =
      comp (comp (compPow s.step e) (compPow l.step a)) (compPow r.step b) := by
  simp only [terminalOps, ProtocolCertificate.kernelOfCosted, List.map_append,
    List.map_replicate, compList_append_seed, compList_replicate_seed, comp_assoc]

 theorem replicate_cost_seed (s : CostedKernel X) (n : Nat) :
    CostedKernel.protocolCost (List.replicate n s) = (n : Rat) * s.cost := by
  induction n with
  | zero => simp [CostedKernel.protocolCost]
  | succ n ih =>
    rw [List.replicate_succ, CostedKernel.protocolCost_cons, ih]
    push_cast
    ring

 theorem terminalOps_cost (s l r : CostedKernel X) (e a b : Nat) :
    CostedKernel.protocolCost (terminalOps s l r e a b) =
      (e : Rat)*s.cost + (a : Rat)*l.cost + (b : Rat)*r.cost := by
  simp only [terminalOps, CostedKernel.protocolCost_append, replicate_cost_seed]

-- Use terminalOps_kernel to transport the existing TV bound, after proving
-- the embedded binary left and right power equality. Do NOT use the same step
-- kernel for s,l,r merely to discharge the arithmetic.

end Shufflemath.Nov28Seeds
