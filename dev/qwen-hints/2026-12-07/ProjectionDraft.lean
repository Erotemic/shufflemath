/-
  Uncompiled constructive proof draft against 7e0467602c71.
  Run with lake env lean after inspecting the pinned environment. These are
  intended production lemmas, not a substitute for building/importing them.
  Repair elaboration/API details if necessary; preserve the statements.
-/
import Shufflemath

open scoped BigOperators

namespace Shufflemath

-- The operator action reverses the order of function application relative to
-- distribution propagation. This is the only new algebra needed for transfer.
theorem applyFn_comp_draft {A B C : Type*} [Fintype B] [Fintype C]
    (K : FiniteKernel A B) (L : FiniteKernel B C) (f : C → Rat) :
    applyFn (FiniteKernel.comp K L) f = applyFn K (applyFn L f) := by
  classical
  funext x
  calc
    applyFn (FiniteKernel.comp K L) f x =
        ∑ z : C, (∑ y : B, Dist.mass (K x) y * Dist.mass (L y) z) * f z := by
      unfold applyFn
      apply Finset.sum_congr rfl
      intro z _
      change Dist.mass (FiniteKernel.apply (K x) L) z * f z = _
      rw [FiniteKernel.apply_mass]
    _ = ∑ z : C, ∑ y : B, (Dist.mass (K x) y * Dist.mass (L y) z) * f z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_mul]
    _ = ∑ y : B, ∑ z : C, (Dist.mass (K x) y * Dist.mass (L y) z) * f z :=
      Finset.sum_comm
    _ = applyFn K (applyFn L f) x := by
      unfold applyFn
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring

theorem applyFn_scale_draft {A B : Type*} [Fintype B]
    (K : FiniteKernel A B) (a : Rat) (f : B → Rat) :
    applyFn K (fun y => a * f y) = fun x => a * applyFn K f x := by
  funext x
  unfold applyFn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

namespace FiniteDeck
open BernoulliLaplaceGeneral

noncomputable def projectedModeDraft (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) : BLState p.N p.m p.r → Rat :=
  applyFn (uniformCountFiberMembership p)
    (fun S : Membership p.N p.m => signedMode p.N p.r j p.hrN hj hjN S.1)

theorem projectedMode_eigen_draft (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) :
    applyFn (blExchangeKernel p) (projectedModeDraft p j hj hjN) =
      fun x => blEigenvalue p.N p.m p.k j * projectedModeDraft p j hj hjN x := by
  let F : Membership p.N p.m → Rat :=
    fun S => signedMode p.N p.r j p.hrN hj hjN S.1
  have hF : applyFn (subsetExchangeMembershipKernel p) F =
      fun S => blEigenvalue p.N p.m p.k j * F S := by
    funext S
    exact applyFn_signedMode_eq_blEigenvalue_mul p j hj hjN S
  change applyFn (blExchangeKernel p) (applyFn (uniformCountFiberMembership p) F) = _
  rw [← applyFn_comp_draft, ← g4MacroIntertwining p, applyFn_comp_draft, hF,
    applyFn_scale_draft]
  rfl

-- R1: use the already proved observation square; no new combinatorics.
theorem fiber_cut_reset_draft {N p : Nat} (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (c : CutPick P) :
    FiniteKernel.comp (FiniteKernel.comp (fiberLawKernel P hP) (cutPickSwapKernel P hP c))
      (sourceIdealResetKernel P hP) =
    FiniteKernel.comp (cutPickExchKernel P hP c) (fiberLawKernel P hP) := by
  let U := fiberLawKernel P hP
  let O := obsAllocKernel P hP
  let H := sourceIdealResetKernel P hP
  let D := cutPickSwapKernel P hP c
  let Q := cutPickExchKernel P hP c
  have hH : H = FiniteKernel.comp O U := sourceIdealResetKernel_eq_obs_fiberLaw P hP
  have hUO : FiniteKernel.comp U O = FiniteKernel.identity :=
    FiberDisintegration.fiberLaw_recovers (obsAlloc P hP) (obsAlloc_surj P hP)
  have hUH : FiniteKernel.comp U H = U := by
    rw [hH, ← FiniteKernel.comp_assoc, hUO, FiniteKernel.comp_id_left]
  have hsquare : FiniteKernel.comp (FiniteKernel.comp H D) O = FiniteKernel.comp O Q :=
    cutPick_obs_square P hP c
  have hUDO : FiniteKernel.comp (FiniteKernel.comp U D) O = Q := by
    calc
      _ = FiniteKernel.comp U (FiniteKernel.comp D O) := FiniteKernel.comp_assoc _ _ _
      _ = FiniteKernel.comp (FiniteKernel.comp U H) (FiniteKernel.comp D O) := by rw [hUH]
      _ = FiniteKernel.comp U (FiniteKernel.comp (FiniteKernel.comp H D) O) := by
        simp only [FiniteKernel.comp_assoc]
      _ = FiniteKernel.comp U (FiniteKernel.comp O Q) := by rw [hsquare]
      _ = Q := by rw [← FiniteKernel.comp_assoc, hUO, FiniteKernel.comp_id_left]
  change FiniteKernel.comp (FiniteKernel.comp U D) H = FiniteKernel.comp Q U
  rw [hH, ← FiniteKernel.comp_assoc, hUDO]

end FiniteDeck
end Shufflemath
