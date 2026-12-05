/-
Source-targeted candidate for bd5a29e4d07f. NOT compiler-verified in the
operator environment. Compile with lake env lean from the repository root.
Once green, merge into DeterministicCutCertificate.lean (a downstream leaf),
not DeterministicFixedCut.lean. No new axioms or admissions are intended.
-/
module
public import Shufflemath.FiniteDeck.DeterministicCutCertificate

@[expose] public section

namespace Shufflemath.FiniteDeck

open CommanderMembershipKernels CommanderPhysicalExchange

-- Short opaque names keep the proof-state output small. All three names
-- refer to the existing production operations, not substitute operations.
private noncomputable def obs99 : Deck 99 →
    Allocation 99 2 (fun i => (twoPilePartition 99 50 i).card) :=
  obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide))

private noncomputable def reset99 : FiniteKernel (Deck 99) (Deck 99) :=
  sourceIdealResetKernel (twoPilePartition 99 50)
    (twoPilePartition_isPartition 99 50 (by decide))

private noncomputable def cut99 : FiniteKernel (Deck 99) (Deck 99) :=
  deterministicFixedCutKernel99 25 (by decide) (by decide)

-- 1. Two descriptions of a fiber have exactly the same members.
private theorem obs99_eq_iff_membership (e d : Deck 99) :
    obs99 e = obs99 d ↔ membership e = membership d := by
  constructor
  · intro h
    have h' := congrArg (allocationForgetMembership (by decide)) h
    change allocationForgetMembership (by decide)
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide)) e) =
      allocationForgetMembership (by decide)
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide)) d) at h'
    simpa only [forget_obsAlloc] using h'
  · intro h
    apply allocationForgetMembership_injective (by decide)
    change allocationForgetMembership (by decide)
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide)) e) =
      allocationForgetMembership (by decide)
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide)) d)
    simpa only [forget_obsAlloc] using h

private theorem reset99_eq_idealLocalReset : reset99 = idealLocalReset := by
  classical
  rw [idealLocalReset, GSR.comp_deterministic_left]
  funext d
  have hfib : FiberDisintegration.fiberSet obs99 (obs99 d) =
      FiberDisintegration.fiberSet membership (membership d) := by
    ext e
    simp only [FiberDisintegration.fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact obs99_eq_iff_membership e d
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro e
  change Dist.mass (FiberDisintegration.fiberLaw obs99
      (obsAlloc_surj (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide)))
      (obs99 d)) e = Dist.mass (localLift (membership d)) e
  rw [FiberDisintegration.fiberLaw_mass, localLift_mass]
  simp only [hfib, obs99_eq_iff_membership]

-- 2. Specialization of the sequential ideal riffles to the SAME reset.
-- Use equality of the capacity functions before applying the bridge, rather
-- than rewriting an index under a dependent proof of its sum.
private theorem pileIdealProtocol_congr99 (n n' : Fin 2 → Nat)
    (h : n = n') (hs : (∑ i, n i) = 99) (hs' : (∑ i, n' i) = 99) :
    pileIdealProtocol 99 2 n hs = pileIdealProtocol 99 2 n' hs' := by
  subst n'
  rfl

private theorem pileIdeal99_eq_reset99 :
    pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum = reset99 := by
  have hcap : twoPileCap99 = (fun i : Fin 2 => if i = 0 then 50 else 99 - 50) := by
    funext i
    fin_cases i <;> rfl
  calc
    _ = pileIdealProtocol 99 2 (fun i => if i = 0 then 50 else 99 - 50)
        (twoPilePartition_sum 99 50 (by decide)) :=
      pileIdealProtocol_congr99 _ _ hcap _ _
    _ = reset99 := by
      rw [pileIdealProtocol_eq_reset] <;> rfl

-- 3. The ONLY remaining nontrivial kernel bridge. The allocation square
-- has already been proved for the actual contiguous cut. Push it through
-- the forget map and use the newly landed physicalCut_forget_pushforward.
private theorem reset99_cut99_membership :
    FiniteKernel.comp (FiniteKernel.comp reset99 cut99)
      (FiniteKernel.deterministic membership) = rawExchangeMembership := by
  classical
  funext d
  change FiniteKernel.apply (FiniteKernel.apply (reset99 d) cut99)
    (FiniteKernel.deterministic membership) = rawExchangeMembership d
  rw [GSR.apply_deterministic]
  have hs := deterministicFixedCutKernel99_25_afterReset_obs_square
  rw [GSR.comp_deterministic_left] at hs
  have hrow := congrFun hs d
  change FiniteKernel.apply (FiniteKernel.apply (reset99 d) cut99)
    (FiniteKernel.deterministic obs99) = _ at hrow
  rw [GSR.apply_deterministic] at hrow
  have h := congrArg (fun (mu : Dist (Allocation 99 2
      (fun i => (twoPilePartition 99 50 i).card))) =>
      mu.map (allocationForgetMembership (by decide))) hrow
  rw [Convexity.StdSimplex.map_map] at h
  have hforget : allocationForgetMembership (by decide) ∘ obs99 = membership := by
    funext e
    exact forget_obsAlloc (by decide) e
  rw [hforget] at h
  exact h.trans (physicalCut_forget_pushforward d)

-- 4. The post-reset erases ALL ordering differences, so this is a full
-- deck-kernel equality, not just a marginal comparison.
private theorem reset99_cut99_reset99_eq_L :
    FiniteKernel.comp (FiniteKernel.comp reset99 cut99) reset99 = TerminalReset.L := by
  calc
    _ = FiniteKernel.comp (FiniteKernel.comp reset99 cut99)
        (FiniteKernel.comp (FiniteKernel.deterministic membership) localLift) :=
      congrArg (FiniteKernel.comp (FiniteKernel.comp reset99 cut99)) reset99_eq_idealLocalReset
    _ = FiniteKernel.comp (FiniteKernel.comp (FiniteKernel.comp reset99 cut99)
        (FiniteKernel.deterministic membership)) localLift :=
      (FiniteKernel.comp_assoc _ _ _).symm
    _ = FiniteKernel.comp rawExchangeMembership localLift := by
      rw [reset99_cut99_membership]
    _ = TerminalReset.L := TerminalReset.L_eq_idealFullRound.symm

-- L already finishes in a uniform membership fiber. Note the direction:
-- L;H = L, whereas TerminalReset.comp_H_L_eq_L is H;L = L.
private theorem L_reset99_eq_L :
    FiniteKernel.comp TerminalReset.L reset99 = TerminalReset.L := by
  calc
    _ = FiniteKernel.comp (FiniteKernel.comp rawExchangeMembership localLift)
        (FiniteKernel.comp (FiniteKernel.deterministic membership) localLift) := by
      rw [TerminalReset.L_eq_idealFullRound, reset99_eq_idealLocalReset] <;> rfl
    _ = FiniteKernel.comp rawExchangeMembership
        (FiniteKernel.comp (FiniteKernel.comp localLift (FiniteKernel.deterministic membership)) localLift) := by
      simp only [FiniteKernel.comp_assoc]
    _ = FiniteKernel.comp rawExchangeMembership localLift := by
      rw [localLift_preserves_membership, FiniteKernel.comp_id_left]
    _ = TerminalReset.L := TerminalReset.L_eq_idealFullRound.symm

private theorem apply_reset_cut_reset (mu : Dist (Deck 99)) :
    FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply mu reset99) cut99) reset99 =
      FiniteKernel.apply mu TerminalReset.L := by
  calc
    _ = FiniteKernel.apply mu (FiniteKernel.comp (FiniteKernel.comp reset99 cut99) reset99) := by
      rw [← FiniteKernel.apply_comp, ← FiniteKernel.apply_comp]
    _ = _ := by rw [reset99_cut99_reset99_eq_L]

private theorem apply_L_cut_reset (mu : Dist (Deck 99)) :
    FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply mu TerminalReset.L) cut99) reset99 =
      FiniteKernel.apply (FiniteKernel.apply mu TerminalReset.L) TerminalReset.L := by
  have h : FiniteKernel.apply (FiniteKernel.apply mu TerminalReset.L) reset99 =
      FiniteKernel.apply mu TerminalReset.L := by
    rw [FiniteKernel.apply_comp, L_reset99_eq_L]
  calc
    _ = FiniteKernel.apply (FiniteKernel.apply
          (FiniteKernel.apply (FiniteKernel.apply mu TerminalReset.L) reset99) cut99) reset99 := by rw [h]
    _ = _ := apply_reset_cut_reset (FiniteKernel.apply mu TerminalReset.L)

-- 5. Exact ideal-list identity for ARBITRARY input laws, as required by
-- the semantic acceptance standard. No new scalar q4 is needed.
theorem deterministic99IdealList_apply_eq_run (mu : Dist (Deck 99)) :
    FiniteKernel.apply mu (compList [pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
      deterministicFixedCutKernel99 25 (by decide) (by decide),
      pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
      deterministicFixedCutKernel99 25 (by decide) (by decide),
      pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
      deterministicFixedCutKernel99 25 (by decide) (by decide),
      pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum]) =
      FiniteKernel.run TerminalReset.L 3 mu := by
  rw [pileIdeal99_eq_reset99]
  change FiniteKernel.apply mu (compList [reset99, cut99, reset99, cut99, reset99, cut99, reset99]) = _
  simp only [apply_compList, compList_nil, FiniteKernel.apply_id_left]
  rw [apply_reset_cut_reset mu, apply_L_cut_reset mu,
      apply_L_cut_reset (FiniteKernel.apply mu TerminalReset.L)] <;>
    simp only [FiniteKernel.run_succ] <;> rfl

theorem deterministic99IdealList_tv_le_q3 (d : Deck 99) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
      (compList [pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
        deterministicFixedCutKernel99 25 (by decide) (by decide),
        pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
        deterministicFixedCutKernel99 25 (by decide) (by decide),
        pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
        deterministicFixedCutKernel99 25 (by decide) (by decide),
        pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum]))
      (GSR.uniformDist (Deck 99)) ≤ q3 := by
  rw [deterministic99IdealList_apply_eq_run]
  exact TerminalReset.ideal3_anyDeck_tv_le_q3 d

private theorem final_collision_scalar :
    3 * pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i) +
      pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ finalPhaseCounts i) + q3 < (1 : Rat) / 1000 := by
  have hm : pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i) =
      phaseCollisionBudget 24 23 := phaseCollisionBudget_24_23_eq_telescope.symm
  have hf : pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ finalPhaseCounts i) =
      phaseCollisionBudget 23 23 := by
    unfold phaseCollisionBudget pileTelescopeBound
    simp [twoPileCap99, finalPhaseCounts, List.finRange] <;> norm_num [Nat.choose]
  rw [hm, hf]
  norm_num [phaseCollisionBudget, Shufflemath.q3]

-- 6. Exact operator-required export. This concerns the actual costed list.
theorem deterministic99MinimalList_cost_and_tv (d : Deck 99) (c : Fin 2 → Rat)
    (hc : ∀ i, 0 ≤ c i) (cCut : Rat) (hCut : 0 ≤ cCut) :
    CostedKernel.protocolCost (deterministic99MinimalList c hc cCut hCut) =
      95 * c 0 + 92 * c 1 + 3 * cCut ∧
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
      (ProtocolCertificate.kernelOfCosted (deterministic99MinimalList c hc cCut hCut)))
      (GSR.uniformDist (Deck 99)) < 1 / 1000 := by
  constructor
  · exact deterministic99MinimalList_cost c hc cCut hCut
  · have hphys := deterministic99MinimalList_physical_vs_ideal_tv_le c hc cCut hCut (Dist.pointMass d)
    have hideal := deterministic99IdealList_tv_le_q3 d
    exact lt_of_le_of_lt (le_trans (Dist.tv_triangle _ _ _) (add_le_add hphys hideal)) final_collision_scalar

#print axioms deterministic99IdealList_apply_eq_run
#print axioms deterministic99IdealList_tv_le_q3
#print axioms deterministic99MinimalList_cost_and_tv

end Shufflemath.FiniteDeck
