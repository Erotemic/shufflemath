module

public import Shufflemath.Perturbation

@[expose] public section

namespace Shufflemath.Nov28Seeds

-- UNCOMPILED CANDIDATES for A §8. Pure kernel algebra, no finite assumptions.
open FiniteKernel
variable {X Y : Type*}

 theorem compList_square_seed (P : FiniteKernel X Y)
    (steps : List (FiniteKernel X X × FiniteKernel Y Y))
    (h : ∀ a ∈ steps, comp a.1 P = comp P a.2) :
    comp (compList (steps.map Prod.fst)) P =
      comp P (compList (steps.map Prod.snd)) := by
  induction steps with
  | nil => simp only [List.map_nil, compList_nil, comp_id_left, comp_id_right]
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have ht : ∀ b ∈ as, comp b.1 P = comp P b.2 := by
      intro b hb
      exact h b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, compList_cons]
    calc
      comp (comp a.1 (compList (as.map Prod.fst))) P =
          comp a.1 (comp (compList (as.map Prod.fst)) P) := comp_assoc _ _ _
      _ = comp a.1 (comp P (compList (as.map Prod.snd))) :=
        congrArg (comp a.1) (ih ht)
      _ = comp (comp a.1 P) (compList (as.map Prod.snd)) := (comp_assoc _ _ _).symm
      _ = comp (comp P a.2) (compList (as.map Prod.snd)) :=
        congrArg (fun z => comp z (compList (as.map Prod.snd))) ha
      _ = comp P (comp a.2 (compList (as.map Prod.snd))) := comp_assoc _ _ _

 theorem uniformReset_absorb_seed (P : FiniteKernel X Y) (U : FiniteKernel Y X)
    (Q : FiniteKernel Y Y) (h : comp U P = identity) :
    comp (comp P U) (comp P (comp Q U)) = comp P (comp Q U) := by
  calc
    _ = comp P (comp U (comp P (comp Q U))) := comp_assoc _ _ _
    _ = comp P (comp (comp U P) (comp Q U)) :=
      congrArg (comp P) (comp_assoc _ _ _).symm
    _ = comp P (comp Q U) := by rw [h, comp_id_left]

-- Build a list of square pairs (S_i,Q_i) and (R_i,identity).
-- compList_square_seed yields runDeck.project = runAlloc. Postcompose U to
-- obtain equality with ideal terminal reset. For arbitrary preserving R_i,
-- this is only an identity AFTER terminal U, not of unreset deck laws.

end Shufflemath.Nov28Seeds
