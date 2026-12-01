module

public import Shufflemath.FiniteDeck.RiffleSchedule
public import Shufflemath.FiniteDeck.RandomCutMixture
public import Shufflemath.FiniteDeck.TerminalReset
public import Shufflemath.FiniteDeck.FiberResetKernel
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.Optimizer
public import Shufflemath.Gate6K1Capstone

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open ProtocolCertificate

/-!
# The 66-riffle random-size-cut operational schedule (§3.4 of the closure guide)

The `randomCutSchedule` — 16 left + 16 right riffles, one sampled random-size cut
(`randomBlockCutKernel`, k sampled from the `wK` k-carrier), 17 left + 17 right riffles —
from the 2026-12-01 closure guide.  The module exports:

* `randomCutSchedule` — the costed operational schedule;
* `randomCutSchedule_cost` — the cost export `33 * c_left + c_cut + 33 * c_right`;
* `kernelOfCosted_randomCutSchedule` — the kernel identity for the schedule;
* `randomCutPreShell` / `randomCutPostShell` — the pre-stage (16+16) and post-stage
  (17+17) composite kernels;
* `preCutLaw` — the actual post-cut law (actual finite pre-shuffle followed by the
  sampled cut);
* `randomCutSchedule_tv_le_rowBound_add_fiberLeg` — the triangle decomposition: the
  certificate TV is at most the post-stage row bound `productTV(50,49,2^17,2^17)`
  plus the fiber-lift (projected pre-error) term;
* `randomCutSchedule_tv_lt_one_thousandth` — the full `1/1000` bound, conditioned on
  the projected pre-error bound (the remaining open piece of the §3.4 integration).

No 99!-permutation enumeration and no redefinition of the certificate; the
operational form is assembled directly from `RiffleSchedule.leftRiffleKernel` /
`rightRiffleKernel` and the `randomBlockCutKernel`.
-/

/-- The random-size-cut operational schedule (§3.4): 16 left + 16 right + one sampled
random-size cut + 17 left + 17 right riffles — the 66-riffle witness of the
2026-12-01 closure guide.  The sampled cut's kernel is `randomBlockCutKernel` (k sampled
from `twoPileWK`, selecting `twoPileCut`); its cost is a declared constant per-cut
`c_cut` (constant per-cut cost is a declared model, not empirical timing evidence). -/
noncomputable def randomCutSchedule (c_left c_right c_cut : Rat) (hl : 0 ≤ c_left)
    (hr : 0 ≤ c_right) (hc : 0 ≤ c_cut) (hm : 50 ≤ 99) (hLpos : 0 < 50) (hRpos : 0 < 99 - 50) :
    List (CostedKernel (Deck 99)) :=
  List.replicate 16 ⟨RiffleSchedule.leftRiffleKernel 99 50 hm hLpos hRpos, c_left, hl⟩ ++
  List.replicate 16 ⟨RiffleSchedule.rightRiffleKernel 99 50 hm hLpos hRpos, c_right, hr⟩ ++
  [⟨randomBlockCutKernel 99 50 hm, c_cut, hc⟩] ++
  List.replicate 17 ⟨RiffleSchedule.leftRiffleKernel 99 50 hm hLpos hRpos, c_left, hl⟩ ++
  List.replicate 17 ⟨RiffleSchedule.rightRiffleKernel 99 50 hm hLpos hRpos, c_right, hr⟩

/-- The cost export: `33 * c_left + c_cut + 33 * c_right`. -/
theorem randomCutSchedule_cost (c_left c_right c_cut : Rat) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right)
    (hc : 0 ≤ c_cut) (hm : 50 ≤ 99) (hLpos : 0 < 50) (hRpos : 0 < 99 - 50) :
    CostedKernel.protocolCost
      (randomCutSchedule c_left c_right c_cut hl hr hc hm hLpos hRpos) =
      33 * c_left + c_cut + 33 * c_right := by
  unfold randomCutSchedule CostedKernel.protocolCost
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem compList_append {α : Type*} (xs ys : List (FiniteKernel α α)) :
    compList (xs ++ ys) = FiniteKernel.comp (compList xs) (compList ys) := by
  induction xs with
  | nil => simp [compList, FiniteKernel.comp_id_left]
  | cons k ks ih =>
    simp [compList_cons, ih, FiniteKernel.comp_assoc]

private theorem comp_compPow {α : Type*} (K : FiniteKernel α α) (n : Nat) :
    FiniteKernel.comp K (FiniteKernel.compPow K n) = FiniteKernel.compPow K (n + 1) := by
  induction n with
  | zero => simp [FiniteKernel.compPow_succ]
  | succ n ih =>
    show FiniteKernel.comp K (FiniteKernel.compPow K (n + 1)) = FiniteKernel.compPow K (n + 2)
    rw [FiniteKernel.compPow_succ]
    rw [← FiniteKernel.comp_assoc]
    rw [ih]
    rfl

private theorem compList_replicate {α : Type*} (K : FiniteKernel α α) (n : Nat) :
    compList (List.replicate n K) = FiniteKernel.compPow K n := by
  induction n with
  | zero => simp [compList, FiniteKernel.compPow_zero]
  | succ n ih =>
    show compList (List.replicate (n + 1) K) = FiniteKernel.compPow K (n + 1)
    rw [List.replicate_succ, compList_cons, ih]
    exact comp_compPow K n

/-- The pre-stage kernel: 16 left + 16 right riffles (`leftRightsComposite 16 16`). -/
noncomputable def randomCutPreShell (N m : Nat) (hm : m ≤ N) (hLpos : 0 < m) (hRpos : 0 < N - m) :
    FiniteKernel (Deck N) (Deck N) :=
  RiffleSchedule.leftRightsComposite N m hm hLpos hRpos 16 16

/-- The post-stage kernel: 17 left + 17 right riffles (`leftRightsComposite 17 17`). -/
noncomputable def randomCutPostShell (N m : Nat) (hm : m ≤ N) (hLpos : 0 < m) (hRpos : 0 < N - m) :
    FiniteKernel (Deck N) (Deck N) :=
  RiffleSchedule.leftRightsComposite N m hm hLpos hRpos 17 17

/-- The actual post-cut law: the finite pre-shuffle followed by the sampled cut. -/
noncomputable def preCutLaw (d : Deck 99) (hm : 50 ≤ 99) (hLpos : 0 < 50) (hRpos : 0 < 99 - 50) :
    Dist (Deck 99) :=
  FiniteKernel.apply
    (FiniteKernel.apply (Dist.pointMass d) (randomCutPreShell 99 50 hm hLpos hRpos))
    (randomBlockCutKernel 99 50 hm)

/-- The ideal terminal reset kernel — the perfect-local reset `PAK rho99Ideal`,
matching the row bound `TerminalReset.rowTV_correctedU_exactProductTV`. -/
noncomputable def idealTerminalReset : FiniteKernel (Deck 99) (Deck 99) :=
  FiniteDeck.permutationActionKernel Gate6Crux.rho99Ideal

/-- The composite-kernel identity of the schedule: the 16-left-then-16-right
run, then the cut, then the 17-left-then-17-right run. -/
theorem kernelOfCosted_randomCutSchedule (c_left c_right c_cut : Rat) (hl : 0 ≤ c_left)
    (hr : 0 ≤ c_right) (hc : 0 ≤ c_cut) (hm : 50 ≤ 99) (hLpos : 0 < 50) (hRpos : 0 < 99 - 50) :
    ProtocolCertificate.kernelOfCosted (randomCutSchedule c_left c_right c_cut hl hr hc hm hLpos hRpos) =
      FiniteKernel.comp
        (FiniteKernel.comp (FiniteKernel.compPow (RiffleSchedule.leftRiffleKernel 99 50 hm hLpos hRpos) 16)
          (FiniteKernel.compPow (RiffleSchedule.rightRiffleKernel 99 50 hm hLpos hRpos) 16))
        (FiniteKernel.comp (randomBlockCutKernel 99 50 hm)
          (FiniteKernel.comp (FiniteKernel.compPow (RiffleSchedule.leftRiffleKernel 99 50 hm hLpos hRpos) 17)
            (FiniteKernel.compPow (RiffleSchedule.rightRiffleKernel 99 50 hm hLpos hRpos) 17))) := by
  unfold ProtocolCertificate.kernelOfCosted randomCutSchedule
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil]
  rw [compList_append]
  rw [compList_append]
  rw [compList_append]
  rw [compList_append]
  rw [compList_replicate]
  rw [compList_replicate]
  rw [compList_replicate]
  rw [compList_replicate]
  simp only [compList_cons, compList_nil, FiniteKernel.comp_id_right]
  rw [FiniteKernel.comp_assoc]
  simp [FiniteKernel.comp_assoc]

/-- **The §3.4 triangle decomposition.**  Applying the 66-riffle random-size-cut
protocol to a deterministic 99-card start is at most the post-stage row bound
`productTV(50,49,2^17,2^17)` plus the fiber-lift (projected pre-error) term —
the TV between the post-cut law's membership marginal and the uniform membership
marginal.  This is the exact kernel-level decomposition of the closure guide's
final triangle, with the two legs separated so that the projected pre-error
bound can be plugged in as an explicit, named hypothesis (see
`randomCutSchedule_tv_lt_one_thousandth`). -/
theorem randomCutSchedule_tv_le_rowBound_add_fiberLeg (d : Deck 99) (hm : 50 ≤ 99)
    (hLpos : 0 < 50) (hRpos : 0 < 99 - 50) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
      (kernelOfCosted (randomCutSchedule 0 0 0 (by positivity) (by positivity)
        (by positivity) hm hLpos hRpos)))
      (GSR.uniformDist (Deck 99))
    ≤ (productTVNum 50 49 (2 ^ 17) (2 ^ 17) : Rat) /
        (productTVDen 50 49 (2 ^ 17) (2 ^ 17)) +
      Dist.tv ((preCutLaw d hm hLpos hRpos).map
          CommanderMembershipKernels.membership)
        (Shufflemath.FiberDisintegration.marginalLaw
          CommanderMembershipKernels.membership) := by
  -- 1. The kernel identity, then peel the point mass into pre-stage ∘ cut ∘ post-stage.
  rw [kernelOfCosted_randomCutSchedule]
  rw [← FiniteKernel.apply_comp, ← FiniteKernel.apply_comp]
  -- 2. Bring the goal into the named-def form (definitionally equal).
  change Dist.tv (FiniteKernel.apply (preCutLaw d hm hLpos hRpos)
      (randomCutPostShell 99 50 hm hLpos hRpos))
      (GSR.uniformDist (Deck 99)) ≤
    (productTVNum 50 49 (2 ^ 17) (2 ^ 17) : Rat) /
      (productTVDen 50 49 (2 ^ 17) (2 ^ 17)) +
      Dist.tv ((preCutLaw d hm hLpos hRpos).map
          CommanderMembershipKernels.membership)
        (Shufflemath.FiberDisintegration.marginalLaw
          CommanderMembershipKernels.membership)
  -- 3. The triangle inequality around the ideal terminal reset.
  have hTriangle := Dist.tv_triangle (FiniteKernel.apply (preCutLaw d hm hLpos hRpos)
    (randomCutPostShell 99 50 hm hLpos hRpos))
    (FiniteKernel.apply (preCutLaw d hm hLpos hRpos) idealTerminalReset)
    (GSR.uniformDist (Deck 99))
  -- 4. Term 1: the post-stage row bound (per row, vs the ideal reset).
  have hterm1 : Dist.tv (FiniteKernel.apply (preCutLaw d hm hLpos hRpos)
        (randomCutPostShell 99 50 hm hLpos hRpos))
        (FiniteKernel.apply (preCutLaw d hm hLpos hRpos) idealTerminalReset) ≤
      (productTVNum 50 49 (2 ^ 17) (2 ^ 17) : Rat) /
        (productTVDen 50 49 (2 ^ 17) (2 ^ 17)) := by
    apply apply_tv_of_row_bound (randomCutPostShell 99 50 hm hLpos hRpos) idealTerminalReset
      (preCutLaw d hm hLpos hRpos) _
    intro x
    simp only [randomCutPostShell]
    rw [RiffleSchedule.leftRightsComposite_eq_correctedU]
    exact TerminalReset.rowTV_correctedU_exactProductTV x (2 ^ 17) (2 ^ 17)
      (by positivity) (by positivity)
  -- 5. Term 2: the fiber-lift identity for the ideal terminal reset.
  have hterm2 : Dist.tv (FiniteKernel.apply (preCutLaw d hm hLpos hRpos) idealTerminalReset)
        (GSR.uniformDist (Deck 99)) =
      Dist.tv ((preCutLaw d hm hLpos hRpos).map
          CommanderMembershipKernels.membership)
        (Shufflemath.FiberDisintegration.marginalLaw
          CommanderMembershipKernels.membership) := by
    rw [idealTerminalReset, Shufflemath.riffleApply]
    exact Shufflemath.FiberDisintegration.fiberLaw_apply_tv_eq_marginal_tv
      CommanderMembershipKernels.membership
      CommanderMembershipKernels.membership_surjective _
  -- 6. Assemble.
  calc Dist.tv (FiniteKernel.apply (preCutLaw d hm hLpos hRpos)
        (randomCutPostShell 99 50 hm hLpos hRpos))
        (GSR.uniformDist (Deck 99))
      ≤ Dist.tv (FiniteKernel.apply (preCutLaw d hm hLpos hRpos)
            (randomCutPostShell 99 50 hm hLpos hRpos))
            (FiniteKernel.apply (preCutLaw d hm hLpos hRpos) idealTerminalReset)
          + Dist.tv (FiniteKernel.apply (preCutLaw d hm hLpos hRpos) idealTerminalReset)
            (GSR.uniformDist (Deck 99)) := hTriangle
    _ = Dist.tv (FiniteKernel.apply (preCutLaw d hm hLpos hRpos)
            (randomCutPostShell 99 50 hm hLpos hRpos))
            (FiniteKernel.apply (preCutLaw d hm hLpos hRpos) idealTerminalReset)
          + Dist.tv ((preCutLaw d hm hLpos hRpos).map
            CommanderMembershipKernels.membership)
            (Shufflemath.FiberDisintegration.marginalLaw
              CommanderMembershipKernels.membership) := by
        rw [hterm2]
    _ ≤ (productTVNum 50 49 (2 ^ 17) (2 ^ 17) : Rat) /
          (productTVDen 50 49 (2 ^ 17) (2 ^ 17)) +
        Dist.tv ((preCutLaw d hm hLpos hRpos).map
            CommanderMembershipKernels.membership)
          (Shufflemath.FiberDisintegration.marginalLaw
            CommanderMembershipKernels.membership) := by
        exact add_le_add hterm1 le_rfl

/-- **The full 66-riffle random-size-cut certificate**, conditioned on the
projected pre-error bound — the remaining open piece of the §3.4 integration
(see the acceptance matrix's L5 quantitative-projection row: the deck-level bound
through the physical destination-allocation observation is not yet landed).  The
post-stage row bound and the fiber-lift decomposition are unconditional; the
projected pre-error bound is exposed as an explicit hypothesis. -/
theorem randomCutSchedule_tv_lt_one_thousandth (d : Deck 99) (hm : 50 ≤ 99)
    (hLpos : 0 < 50) (hRpos : 0 < 99 - 50)
    (hPre : Dist.tv ((preCutLaw d hm hLpos hRpos).map
        CommanderMembershipKernels.membership)
        (Shufflemath.FiberDisintegration.marginalLaw
          CommanderMembershipKernels.membership) ≤
        99 / (4 * (2 ^ 16 : Rat))) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
      (kernelOfCosted (randomCutSchedule 0 0 0 (by positivity) (by positivity)
        (by positivity) hm hLpos hRpos)))
      (GSR.uniformDist (Deck 99)) < 1 / 1000 := by
  have h1 := randomCutSchedule_tv_le_rowBound_add_fiberLeg d hm hLpos hRpos
  have h2 : (99 / (4 * (2 ^ 16 : Rat)) +
        (productTVNum 50 49 (2 ^ 17) (2 ^ 17) : Rat) /
          (productTVDen 50 49 (2 ^ 17) (2 ^ 17) : Rat)) < 1 / 1000 :=
    Optimizer.projectedPreError_simple_scalar_99_50_49
  linarith [h1, hPre, h2]

end FiniteDeck
end Shufflemath
