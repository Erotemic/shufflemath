module

public import Shufflemath.FiniteDeck.RandomCutBridge
public import Shufflemath.FiniteDeck.RandomCutSchedule
public import Shufflemath.CommanderMembershipKernels
public import Shufflemath.CommanderPermutation

@[expose] public section

set_option linter.style.haveILetI false

namespace Shufflemath
namespace FiniteDeck

/-!
# The Commander membership bridge (§4 of the final-bridges guide)

The 66-riffle random-size-cut schedule is measured in `CommanderMembershipKernels.membership`
(the exact 50-card left pile), while the allocation-valued §3.3 bound is measured through
the generic `obsAlloc (twoPilePartition 99 50)`.  This leaf module connects the two with a
single deterministic forgetful map and the TV contraction — no new bijection is needed.

* `allocationForgetMembership hm` — the forget map: an allocation's 0-pile card set, with
  its card-50 proof.
* `leftCardsImage_eq` — the left positions of the two-pile partition, imaged by `d`, are
  exactly the Commander left-pile card set.
* `forget_obsAlloc` — `forget (obsAlloc P hP d) = membership d`, for every deck `d`.
* `uniformDeck_map_eq_marginalLaw` — pushing the uniform deck law through `membership`
  is exactly the marginal law.
* `preCutLaw_eq_correctedU` — the pre-row of `preCutLaw` is identified with the §3.3
  corrected-U pre-kernel at `a = 2^16`.
* `randomCutSchedule_preCut_membership_bound` — the projected pre-error bound for the
  actual post-cut law, measured through the Commander membership.
* `randomCutSchedule_tv_lt_one_thousandth_unconditional` and
  `randomCutSchedule_cost_and_tv` — the unconditional 66-riffle certificate and its cost.
-/

/-- The forget map: from the allocation carrier `Allocation 99 2 (fun i => (P i).card)`
to the exact 50-card Commander left-pile membership.  The image is the 0-pile card set;
the card-50 proof comes from the two-pile pile-0 cardinality. -/
noncomputable def allocationForgetMembership (hm : 50 ≤ 99)
    (A : Allocation 99 2 (fun i => (twoPilePartition 99 50 i).card)) :
    CommanderMembershipKernels.Membership :=
  ⟨pileCard A 0, by
    rw [pileCard_card]
    have hcard := twoPilePartition_card 99 50 hm (0 : Fin 2)
    rw [hcard]
    simp⟩

/-- The left-pile positions of the two-pile partition, imaged by a deck, are exactly the
Commander left-pile card set (both are the image of the 50 left-position indices under `d`). -/
theorem leftCardsImage_eq (hm : 50 ≤ 99) (d : Deck 99) :
    (leftPositions 99 50 hm).image (fun p => d p) =
      (Finset.univ : Finset (Fin 50)).image
        (fun i => d (CommanderPermutation.leftPosition i)) := by
  have heq : ∀ i : Fin 50, (Fin.castLE hm i : Fin 99) = CommanderPermutation.leftPosition i := by
    intro i
    exact Fin.ext rfl
  rw [leftPositions, Finset.image_image]
  apply Finset.image_congr
  intro i _
  show d (Fin.castLE hm i) = d (CommanderPermutation.leftPosition i)
  rw [heq i]

/-- The forget map applied to the observation of `d` is exactly the Commander membership of `d`. -/
theorem forget_obsAlloc (hm : 50 ≤ 99) (d : Deck 99) :
    allocationForgetMembership hm
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm) d) =
      CommanderMembershipKernels.membership d := by
  unfold allocationForgetMembership
  apply Subtype.ext
  show pileCard (obsAlloc (twoPilePartition 99 50)
      (twoPilePartition_isPartition 99 50 hm) d) 0 =
    CommanderPermutation.leftCards d
  rw [obsAlloc_pileCard, twoPilePartition_zero_eq_leftPositions]
  exact leftCardsImage_eq hm d

/-- The uniform deck law pushed through `membership` is exactly the marginal law: both
are `fiberSet / Fintype.card` pointwise. -/
theorem uniformDeck_map_eq_marginalLaw :
    (GSR.uniformDist (Deck 99)).map CommanderMembershipKernels.membership =
      FiberDisintegration.marginalLaw CommanderMembershipKernels.membership := by
  ext x
  change Dist.mass ((GSR.uniformDist (Deck 99)).map CommanderMembershipKernels.membership) x =
    Dist.mass (FiberDisintegration.marginalLaw CommanderMembershipKernels.membership) x
  rw [ReversibleQuotient.uniformPushforward_mass, FiberDisintegration.marginalLaw_mass]

/-- The pre-row of `preCutLaw` is identified with the §3.3 corrected-U pre-kernel at
alphabet `2^16` (proof terms irrelevant). -/
theorem preCutLaw_eq_correctedU (d : Deck 99) (hm : 50 ≤ 99) (hLpos : 0 < 50) (hRpos : 0 < 99 - 50) :
    preCutLaw d hm hLpos hRpos =
      FiniteKernel.apply
        (permutationActionKernel
          (rhoRoundFiniteCorrectedU 99 50 hm hLpos hRpos (2 ^ 16) (by norm_num) (2 ^ 16) (by norm_num)) d)
        (randomBlockCutKernel 99 50 hm) := by
  unfold preCutLaw randomCutPreShell
  rw [FiniteKernel.apply_pointMass, RiffleSchedule.leftRightsComposite_eq_correctedU]

/-- **The projected pre-error bound for the actual post-cut law**, measured through the
Commander left-pile membership: the actual pre-shuffle + sampled-cut law, pushed through
`membership`, is no more than `99 / (4·2^16)` in TV from the uniform membership marginal.
Proof: §3.3 at `a = 2^16` + the contraction through `forget` + the two map identities. -/
theorem randomCutSchedule_preCut_membership_bound
    (d : Deck 99) (hm : 50 ≤ 99) (hLpos : 0 < 50) (hRpos : 0 < 99 - 50) :
    Dist.tv ((preCutLaw d hm hLpos hRpos).map CommanderMembershipKernels.membership)
      (FiberDisintegration.marginalLaw CommanderMembershipKernels.membership) ≤
      99 / (4 * (2 ^ 16 : Rat)) := by
  classical
  -- The map identity: forget ∘ obsAlloc = membership.
  have hforget : ∀ e : Deck 99,
      allocationForgetMembership hm
          (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm) e) =
        CommanderMembershipKernels.membership e := fun e => forget_obsAlloc hm e
  -- Transport the actual law through the allocation observation.
  have hfun : (fun x : Deck 99 => allocationForgetMembership hm
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm) x)) =
      CommanderMembershipKernels.membership := funext fun e => hforget e
  have hact : ((preCutLaw d hm hLpos hRpos).map
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm))).map
        (allocationForgetMembership hm) =
      (preCutLaw d hm hLpos hRpos).map CommanderMembershipKernels.membership := by
    rw [Convexity.StdSimplex.map_map]
    exact congrArg (fun f => (preCutLaw d hm hLpos hRpos).map f) hfun
  -- The uniform reference pushed through the allocation observation, then forget.
  have href : (GSR.uniformDist (Deck 99)).map CommanderMembershipKernels.membership =
      ((GSR.uniformDist (Deck 99)).map
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm))).map
        (allocationForgetMembership hm) := by
    rw [Convexity.StdSimplex.map_map]
    exact (congrArg (fun f => (GSR.uniformDist (Deck 99)).map f) hfun).symm
  -- Transport the marginal law.
  have hmarg : FiberDisintegration.marginalLaw CommanderMembershipKernels.membership =
      ((GSR.uniformDist (Deck 99)).map
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm))).map
        (allocationForgetMembership hm) := by
    rw [← uniformDeck_map_eq_marginalLaw, href]
  -- The §3.3 bound at a = 2^16, transported through the pre-row identity.
  have hpreLaw := preCutLaw_eq_correctedU d hm hLpos hRpos
  have hbound := actual_mixture_tv_le_fair 99 50 hm d (2 ^ 16) (by norm_num) hLpos hRpos
  have hnorm : ((50 : Nat) : Rat) * ((2 ^ 16 : Nat) : Rat)⁻¹ / 4 +
      ((99 - 50 : Nat) : Rat) * ((2 ^ 16 : Nat) : Rat)⁻¹ / 4 =
      99 / (4 * (2 ^ 16 : Rat)) := by
    field_simp
    ring
  rw [hnorm] at hbound
  have hstep : Dist.tv ((preCutLaw d hm hLpos hRpos).map
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm)))
        ((GSR.uniformDist (Deck 99)).map
          (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm))) ≤
      99 / (4 * (2 ^ 16 : Rat)) := by
    rw [hpreLaw]
    exact hbound
  -- Contraction through `forget`, then transport.
  have hcontract := Dist.tv_map_contraction
    ((preCutLaw d hm hLpos hRpos).map
      (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm)))
    ((GSR.uniformDist (Deck 99)).map
      (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm)))
    (allocationForgetMembership hm)
  calc Dist.tv ((preCutLaw d hm hLpos hRpos).map CommanderMembershipKernels.membership)
        (FiberDisintegration.marginalLaw CommanderMembershipKernels.membership)
      = Dist.tv (((preCutLaw d hm hLpos hRpos).map
            (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm))).map
          (allocationForgetMembership hm))
          (((GSR.uniformDist (Deck 99)).map
            (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm))).map
          (allocationForgetMembership hm)) := by
        rw [hact, ← hmarg]
    _ ≤ Dist.tv ((preCutLaw d hm hLpos hRpos).map
            (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm)))
            ((GSR.uniformDist (Deck 99)).map
              (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 hm))) := hcontract
    _ ≤ 99 / (4 * (2 ^ 16 : Rat)) := hstep

/-- The unconditional 66-riffle random-size-cut certificate: the post-stage row bound
plus the §4 membership projected-pre-error bound. -/
theorem randomCutSchedule_tv_lt_one_thousandth_unconditional (d : Deck 99)
    (hm : 50 ≤ 99) (hLpos : 0 < 50) (hRpos : 0 < 99 - 50) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
      (ProtocolCertificate.kernelOfCosted (randomCutSchedule 0 0 0 (by positivity) (by positivity)
        (by positivity) hm hLpos hRpos)))
      (GSR.uniformDist (Deck 99)) < 1 / 1000 :=
  randomCutSchedule_tv_lt_one_thousandth d hm hLpos hRpos
    (randomCutSchedule_preCut_membership_bound d hm hLpos hRpos)

/-- The exact cost + TV pair of the 66-riffle random-size-cut protocol for **arbitrary
nonnegative declared costs**: the cost export is `33*c_left + c_cut + 33*c_right` and the
terminal-TV bound is unconditional (the kernel is independent of the declared costs). -/
theorem randomCutSchedule_cost_and_tv (d : Deck 99) (c_left c_right c_cut : Rat)
    (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) (hc : 0 ≤ c_cut)
    (hm : 50 ≤ 99) (hLpos : 0 < 50) (hRpos : 0 < 99 - 50) :
    CostedKernel.protocolCost
        (randomCutSchedule c_left c_right c_cut hl hr hc hm hLpos hRpos) =
      33 * c_left + c_cut + 33 * c_right ∧
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
      (ProtocolCertificate.kernelOfCosted (randomCutSchedule c_left c_right c_cut hl hr hc hm hLpos hRpos)))
      (GSR.uniformDist (Deck 99)) < 1 / 1000 := by
  have hcost := randomCutSchedule_cost c_left c_right c_cut hl hr hc hm hLpos hRpos
  have hkernel : ProtocolCertificate.kernelOfCosted
        (randomCutSchedule c_left c_right c_cut hl hr hc hm hLpos hRpos) =
      ProtocolCertificate.kernelOfCosted
        (randomCutSchedule 0 0 0 (by positivity) (by positivity) (by positivity) hm hLpos hRpos) := by
    rw [kernelOfCosted_randomCutSchedule, kernelOfCosted_randomCutSchedule]
  refine ⟨hcost, ?_⟩
  rw [hkernel]
  exact randomCutSchedule_tv_lt_one_thousandth_unconditional d hm hLpos hRpos

end FiniteDeck
end Shufflemath
