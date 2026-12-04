/- Operator consumer. Import only the public library; do not import proof scratch files.
   Required production exports are named in README.md. This file intentionally
   does not compile at c83a9cd until the missing contract is implemented.
   The independent schedule is fixed here; do not edit it to match a wrong implementation. -/
module
public import Shufflemath
@[expose] public section

namespace Shufflemath.OperatorAcceptance
open FiniteDeck

def capacities : Fin 2 → Nat := fun i => if i.val = 0 then 50 else 49

theorem capacities_sum : (∑ i : Fin 2, capacities i) = 99 := by decide

def counts (l r : Nat) : Fin 2 → Nat := fun i => if i.val = 0 then l else r

noncomputable def phase (l r : Nat) (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i) :
    List (CostedKernel (Deck 99)) :=
  physicalRiffleList 99 2 capacities capacities_sum (counts l r) c hc

noncomputable def expectedList (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i)
    (cCut : Rat) (hCut : 0 ≤ cCut) : List (CostedKernel (Deck 99)) :=
  let cut : CostedKernel (Deck 99) := ⟨deterministicFixedCutKernel99 25 (by decide) (by decide), cCut, hCut⟩
  phase 24 23 c hc ++ [cut] ++ phase 24 23 c hc ++ [cut] ++
    phase 24 23 c hc ++ [cut] ++ phase 23 23 c hc

-- The canonical public production list must be extensionally the independent list.
theorem deterministic_list_spec (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i) (cCut : Rat) (hCut : 0 ≤ cCut) :
    deterministic99MinimalList c hc cCut hCut = expectedList c hc cCut hCut := by
  -- The production list is expected to use the same public kernels. If its
  -- representation is different, prove this equality (or use an operator-reviewed
  -- equivalent refinement lemma), rather than change the independent schedule.
  exact deterministic99MinimalList_spec c hc cCut hCut

-- One proof must connect the actual executable action list to BOTH cost and TV.
theorem deterministic_cost_tv (d : Deck 99) (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i)
    (cCut : Rat) (hCut : 0 ≤ cCut) :
    CostedKernel.protocolCost (deterministic99MinimalList c hc cCut hCut) =
      95 * c 0 + 92 * c 1 + 3 * cCut ∧
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
      (ProtocolCertificate.kernelOfCosted (deterministic99MinimalList c hc cCut hCut)))
      (GSR.uniformDist (Deck 99)) < 1 / 1000 :=
  deterministic99MinimalList_cost_and_tv d c hc cCut hCut

-- General fixed-position exchange: the reset precedes the cut. The equation
-- compares kernels on every start deck, not just one globally uniform law.
theorem fixed_position_cut_square {N p : Nat} (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (hki : k ≤ (P i).card) (hkj : k ≤ (P j).card)
    (z : physicalPick P i k × physicalPick P j k) :
    FiniteKernel.comp (FiniteKernel.comp (sourceIdealResetKernel P hP)
      (FiniteKernel.deterministic (fun d : Deck N => (physicalSwapEquiv P hP i j k hij z).trans d)))
      (FiniteKernel.deterministic (obsAlloc P hP)) =
    FiniteKernel.comp (FiniteKernel.deterministic (obsAlloc P hP))
      (fun A => fixedPairKernel A i j k hij hki hkj) :=
  fixedPositionSwap_afterReset_obs_square P hP i j k hij hki hkj z

#print axioms deterministic_list_spec
#print axioms deterministic_cost_tv
#print axioms fixed_position_cut_square

end Shufflemath.OperatorAcceptance
