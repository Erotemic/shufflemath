/-
  Uncompiled operator statement template. Expected to fail at 7e04676 because
  the required exports do not exist yet. Independent reference definitions
  below use existing production operations. Choose equivalent production
  names via aliases; mechanical elaboration repairs permitted in this draft,
  but not changes to the hypotheses, reference operations or conclusions.
  At final acceptance create a compiled consumer, audit its axioms, and have
  the operator compare its types with this template. Never import this file
  into the production library or use it as an axiom.
-/
import Shufflemath

open scoped BigOperators
open Shufflemath Shufflemath.FiniteDeck Shufflemath.BernoulliLaplaceGeneral

namespace OperatorRemaining

-- Mathematical reference mode, independent of any new implementation.
def refDegree (p : ExchangeAdmissible) : Nat :=
  min (min p.m (p.N - p.m)) (min p.r (p.N - p.r))

noncomputable def refMode (p : ExchangeAdmissible) (j : Nat) : BLState p.N p.m p.r → Rat :=
  if hj : j ≤ p.r then
    if hjN : p.r + j ≤ p.N then
      applyFn (uniformCountFiberMembership p)
        (fun S : Membership p.N p.m => signedMode p.N p.r j p.hrN hj hjN S.1)
    else fun _ => 0
  else fun _ => 0

def refRho (p : ExchangeAdmissible) : Rat :=
  (List.range (refDegree p)).foldl
    (fun a j => max a |blEigenvalue p.N p.m p.k (j + 1)|) 0

-- Produce these actual propositions (names below are suggested API names).
-- A basis is stronger than a collection of eigenvectors: it excludes zero
-- modes and proves independence and spanning.
theorem projected_mode (p : ExchangeAdmissible) (j : Nat) (hj : j ≤ refDegree p) :
    applyFn (blExchangeKernel p) (refMode p j) =
      fun x => blEigenvalue p.N p.m p.k j * refMode p j x := by
  -- Apply the general production projection theorem; simplify guards.
  exact blProjectedMode_eigen p j hj

theorem complete_basis (p : ExchangeAdmissible) :
    ∃ b : Basis (Fin (refDegree p + 1)) Rat (BLState p.N p.m p.r → Rat),
      ∀ j x, b j x = refMode p j.val x := by
  exact blProjectedMode_basis p

theorem actual_point_start_upper (p : ExchangeAdmissible) (x : BLState p.N p.m p.r) (t : Nat) :
    4 * (Dist.tv (FiniteKernel.run (blExchangeKernel p) t (Dist.pointMass x))
      (blStationaryDist p)) ^ 2 ≤
      refRho p ^ (2*t) * (1 / Dist.mass (blStationaryDist p) x - 1) := by
  exact blProjectedMode_tv_sq_le p x t

theorem actual_worst_start_lower (p : ExchangeAdmissible) (hd : 0 < refDegree p) (t : Nat) :
    ∃ x : BLState p.N p.m p.r,
      refRho p ^ t / 2 ≤ Dist.tv
        (FiniteKernel.run (blExchangeKernel p) t (Dist.pointMass x)) (blStationaryDist p) := by
  exact blProjectedMode_worst_tv_ge p hd t

-- R1 singleton version must refer to existing production U, D, H, Q.
theorem cut_singleton {N p : Nat} (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (c : CutPick P) :
    FiniteKernel.comp (FiniteKernel.comp (fiberLawKernel P hP) (cutPickSwapKernel P hP c))
      (sourceIdealResetKernel P hP) =
    FiniteKernel.comp (cutPickExchKernel P hP c) (fiberLawKernel P hP) := by
  exact fiber_cut_reset P hP c

-- Concrete physical-list oracle: actual random subset choices and actual
-- binary riffles, not a membership resampling or an ideal reset. Check cost
-- AND execution shape AND bound, with the existing numerical predicate.
open MixedOptimizer

def caps : Fin 2 → Nat := fun i => if i = 0 then 50 else 49

theorem caps_sum : (∑ i, caps i) = 99 := by decide

noncomputable def referenceExchange (k : Nat) : FiniteKernel (Deck 99) (Deck 99) :=
  if hk : k ≤ 49 then
    physicalFixedPairKernel (blockCap 99 2 caps) (blockIsPartition 99 2 caps caps_sum)
      0 1 k (by decide)
      (by rw [blockCap_card 99 2 caps caps_sum]; simp [caps]; omega)
      (by rw [blockCap_card 99 2 caps caps_sum]; simpa [caps] using hk)
  else FiniteKernel.identity

noncomputable def referenceSteps (c : MixedCandidate) : List (FiniteKernel (Deck 99) (Deck 99)) :=
  c.seq.map referenceExchange ++
    List.replicate c.r (physicalPileKernel 99 2 caps caps_sum 0 2 (by decide)) ++
    List.replicate c.s (physicalPileKernel 99 2 caps caps_sum 1 2 (by decide))

theorem mixed_actual_list_sound (c : MixedCandidate)
    (hlegal : ∀ k ∈ c.seq, 0 < k ∧ k ≤ 49) (start : Deck 99) :
    ∃ ops : List (CostedKernel (Deck 99)),
      ops.map CostedKernel.step = referenceSteps c ∧
      CostedKernel.protocolCost ops = (mixedCostProd c : Rat) ∧
      Dist.tv (FiniteKernel.apply (Dist.pointMass start)
        (ProtocolCertificate.kernelOfCosted ops)) (GSR.uniformDist (Deck 99)) ≤ mixedCertifiedBudget c := by
  exact mixedPhysicalList_sound c hlegal start

#print axioms projected_mode
#print axioms complete_basis
#print axioms actual_point_start_upper
#print axioms actual_worst_start_lower
#print axioms cut_singleton
#print axioms mixed_actual_list_sound
end OperatorRemaining
