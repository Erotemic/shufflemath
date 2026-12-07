/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: drafted for The Tau Ceti contributors (Shufflemath project;
         see dev/upstream-contrib/README.md — NOT submitted upstream)
-/
import TauCeti.Probability.Kernel.Matrix.Transition
import TauCeti.Probability.Kernel.Invariance

/-!
# The η-lazy mixture of a kernel

`lazyKernelMix η hη hη1 κ` stays at the current state with weight `η` and
otherwise moves according to `κ`: its row at `x` is
`(1 - η) • κ x + η • δ_x`.  This generalizes `lazyKernel` (the weight-`1/2`
case, `ProbabilityTheory.Kernel.lazyKernel`) to an arbitrary mixing weight
`η ∈ [0, 1]`, as used for imperfect/robust shuffling models: the mixture
kernel inherits the invariant measures and detailed-balance structure of `κ`
(for `η < 1`), its real transition matrix is `(1 - η) • P + η • 1`, and every
eigenvalue `l` of `P` moves affinely to `(1 - η) * l + η` on the same
eigenvectors.

## Main declarations

* `ProbabilityTheory.Kernel.lazyKernelMix`: the η-lazy mixture of a kernel.
* `ProbabilityTheory.Kernel.isMarkovKernel_lazyKernelMix`: the mixture of a
  Markov kernel is Markov (proved).
* `ProbabilityTheory.Kernel.lazyKernelMix_zero` / `_one`: the weight-0 and
  weight-1 endpoints (proved).
* `ProbabilityTheory.Kernel.mulVec_smul_add_one`: eigenvalue movement at the
  real-matrix level — if `P.mulVec v = l • v` then
  `((1-η) • P + η • 1).mulVec v = ((1-η) * l + η) • v` (proved).
* `ProbabilityTheory.Kernel.transitionMatrix_lazyKernelMix`: the kernel-level
  matrix identity `(lazyKernelMix ...).transitionMatrix = (1-η) • P + η • 1`
  (proved — a mechanical mirror of `transitionMatrix_lazyKernel`).
* `ProbabilityTheory.Kernel.invariant_lazyKernelMix_iff` /
  `isReversible_lazyKernelMix_iff`: invariance and detailed balance are
  preserved exactly (proved — via `invariant_iff_of_apply_eq_smul_dirac_add_smul`
  and a flux-scaling mirror of `isReversible_lazyKernel_iff`).

The kernel-level eigenvalue movement then follows by rewriting with the
matrix identity and applying `mulVec_smul_add_one`.

## Status

Prepared locally for upstream contribution (not submitted; no operator
authorization yet).  The Shufflemath local implementation of the exact
eigenvalue relation for the production signed-pair modes is
`Shufflemath/FiniteDeck/ImperfectMixture.lean`
(`applyFn_signedMode_lazyMixtureKernel`), which this contribution would
replace by a general upstream theorem once available.

## Proof notes

All statements in this file are proved (no `sorry`).  Key steps:

* `transitionMatrix_lazyKernelMix` mirrors `transitionMatrix_lazyKernel`
  entrywise, with `ENNReal.toReal_ofReal` (using `0 ≤ η ≤ 1`) discharging the
  `ofReal` casts and explicit finiteness side-conditions for
  `measureReal_add_apply`.
* `invariant_lazyKernelMix_iff` follows from the general upstream lemma
  `invariant_iff_of_apply_eq_smul_dirac_add_smul`.
* `isReversible_lazyKernelMix_iff` is a flux-scaling mirror of
  `isReversible_lazyKernel_iff` (the mixture carries `(1-η)` of the `κ`-flux
  plus `η` of the symmetric `δ`-flux, which cancels across the two sides of
  detailed balance on disjoint pairs).

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov
  Chains and Mixing Times*, second edition, American Mathematical Society,
  2017, Section 1.3 (lazy chains).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- The η-lazy mixture of a kernel: from `x` it stays at `x` with weight `η`
and otherwise moves according to `κ x`, so that its row at `x` is
`(1 - η) • κ x + η • δ_x`. -/
def lazyKernelMix (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (κ : Kernel α α) : Kernel α α where
  toFun x := ENNReal.ofReal (1 - η) • κ x + ENNReal.ofReal η • Measure.dirac x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [smul_apply, add_apply, smul_eq_mul]
    exact ((κ.measurable_coe hs).const_mul _).add
      (((Kernel.id : Kernel α α).measurable_coe hs).const_mul _)

/-- The row of the η-lazy mixture at `x`. -/
@[simp]
theorem lazyKernelMix_apply (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (κ : Kernel α α) (x : α) :
    lazyKernelMix η hη hη1 κ x =
      ENNReal.ofReal (1 - η) • κ x + ENNReal.ofReal η • Measure.dirac x := rfl

/-- The η-lazy mixture of a Markov kernel is Markov. -/
theorem isMarkovKernel_lazyKernelMix (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (κ : Kernel α α) [IsMarkovKernel κ] :
    IsMarkovKernel (lazyKernelMix η hη hη1 κ) where
  isProbabilityMeasure a := by
    have hκa : IsProbabilityMeasure (κ a) := inferInstance
    have hku : (κ a) Set.univ = 1 := hκa.measure_univ
    have hdirac : (Measure.dirac a) Set.univ = 1 := by simp
    have heq : ENNReal.ofReal (1 - η) + ENNReal.ofReal η = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hη1) hη, sub_add_cancel,
        ENNReal.ofReal_one]
    refine ⟨?_⟩
    have hrow : lazyKernelMix η hη hη1 κ a =
        ENNReal.ofReal (1 - η) • κ a + ENNReal.ofReal η • Measure.dirac a := rfl
    rw [hrow, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, hku, hdirac, mul_one, mul_one]
    exact heq

/-- Endpoint: weight 0 is the original kernel. -/
theorem lazyKernelMix_zero (κ : Kernel α α) :
    lazyKernelMix 0 (by norm_num) (by norm_num) κ = κ :=
  Kernel.ext fun x => by simp [lazyKernelMix]

/-- Endpoint: weight 1 is the identity kernel (stay put). -/
theorem lazyKernelMix_one (κ : Kernel α α) :
    lazyKernelMix 1 (by norm_num) (by norm_num) κ = Kernel.id :=
  Kernel.ext fun x => by
    have h : lazyKernelMix 1 (by norm_num) (by norm_num) κ x = Measure.dirac x := by
      simp [lazyKernelMix]
    rw [h]
    simp [Kernel.id, Kernel.deterministic]

section FiniteMatrix

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
  [DecidableEq S]

/-- **Eigenvalue movement (real-matrix level).**  If `v` is an eigenvector of
`P` with eigenvalue `l`, then `((1-η) • P + η • 1)` sends `v` to
`((1-η) * l + η) • v`. -/
theorem mulVec_smul_add_one (η : ℝ) (P : Matrix S S ℝ) (v : S → ℝ) {l : ℝ}
    (hv : P.mulVec v = l • v) :
    ((1 - η) • P + η • (1 : Matrix S S ℝ)).mulVec v = ((1 - η) * l + η) • v := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hv, smul_smul, ← add_smul]

/-- The real transition matrix of the η-lazy mixture is `(1 - η) • P + η • 1`. -/
theorem transitionMatrix_lazyKernelMix (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (κ : Kernel S S) [IsMarkovKernel κ] :
    (lazyKernelMix η hη hη1 κ).transitionMatrix =
      (1 - η) • κ.transitionMatrix + η • (1 : Matrix S S ℝ) := by
  ext x y
  have hrow : lazyKernelMix η hη hη1 κ x =
      ENNReal.ofReal (1 - η) • κ x + ENNReal.ofReal η • Measure.dirac x := rfl
  have hdirac : (Measure.dirac x).real {y} = if x = y then 1 else 0 := by
    simp only [measureReal_def, Measure.dirac_apply' x (measurableSet_singleton y),
      Set.indicator_apply, Set.mem_singleton_iff]
    split <;> simp
  have hfin1 : (ENNReal.ofReal (1 - η) • κ x) {y} ≠ ∞ := by
    have hle : (ENNReal.ofReal (1 - η) • κ x) {y} ≤ 1 := by
      rw [Measure.smul_apply, smul_eq_mul]
      have hκ : (κ x) {y} ≤ 1 := by
        have h1 : (κ x) Set.univ = 1 :=
          (inferInstance : IsProbabilityMeasure (κ x)).measure_univ
        have hsub : (κ x) {y} ≤ (κ x) Set.univ :=
          measure_mono (Set.subset_univ ({y} : Set S))
        rwa [h1] at hsub
      calc ENNReal.ofReal (1 - η) * (κ x) {y}
          ≤ ENNReal.ofReal (1 - η) * 1 := by gcongr
        _ = ENNReal.ofReal (1 - η) := mul_one _
        _ ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
    exact ne_of_lt (hle.trans_lt ENNReal.one_lt_top)
  have hfin2 : (ENNReal.ofReal η • Measure.dirac x) {y} ≠ ∞ := by
    have hle : (ENNReal.ofReal η • Measure.dirac x) {y} ≤ 1 := by
      rw [Measure.smul_apply, smul_eq_mul]
      have hd : Measure.dirac x {y} ≤ 1 := by
        have hu : Measure.dirac x Set.univ = 1 := by simp
        have hsub : Measure.dirac x {y} ≤ Measure.dirac x Set.univ :=
          measure_mono (Set.subset_univ ({y} : Set S))
        rwa [hu] at hsub
      calc ENNReal.ofReal η * Measure.dirac x {y}
          ≤ ENNReal.ofReal η * 1 := by gcongr
        _ = ENNReal.ofReal η := mul_one _
        _ ≤ 1 := ENNReal.ofReal_le_one.mpr hη1
    exact ne_of_lt (hle.trans_lt ENNReal.one_lt_top)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    transitionMatrix_apply, smul_eq_mul]
  rw [hrow, measureReal_add_apply hfin1 hfin2, measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr hη1),
    ENNReal.toReal_ofReal hη, hdirac]

end FiniteMatrix

section InvarianceReversibility

variable {S : Type*} [MeasurableSpace S]

/-- A finite measure is invariant for the η-lazy mixture (`η < 1`) exactly
when it is invariant for `κ`. -/
theorem invariant_lazyKernelMix_iff (η : ℝ) (hη : 0 ≤ η) (hη1 : η < 1)
    {κ : Kernel S S} {μ : Measure S} [IsFiniteMeasure μ] :
    (lazyKernelMix η hη (le_of_lt hη1) κ).Invariant μ ↔ κ.Invariant μ :=
  invariant_iff_of_apply_eq_smul_dirac_add_smul
    (by
      have hsum : η + (1 - η) = (1 : ℝ) := by ring
      rw [← ENNReal.ofReal_add hη (sub_nonneg.mpr (le_of_lt hη1)), hsum,
        ENNReal.ofReal_one])
    (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hη1))
    (fun x => by rw [lazyKernelMix_apply, add_comm])

/-- The η-lazy mixture (`η < 1`) is reversible for `π` exactly when `κ` is. -/
theorem isReversible_lazyKernelMix_iff (η : ℝ) (hη : 0 ≤ η) (hη1 : η < 1)
    {κ : Kernel S S} {π : Measure S} :
    (lazyKernelMix η hη (le_of_lt hη1) κ).IsReversible π ↔ κ.IsReversible π := by
  have hne : ENNReal.ofReal (1 - η) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hη1)
  have hflux {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hAB : Disjoint A B) :
      ∫⁻ x in A, lazyKernelMix η hη (le_of_lt hη1) κ x B ∂π =
        ENNReal.ofReal (1 - η) * ∫⁻ x in A, κ x B ∂π := by
    have hcong : ∀ x ∈ A, lazyKernelMix η hη (le_of_lt hη1) κ x B =
        ENNReal.ofReal (1 - η) * κ x B := by
      intro x hx
      rw [lazyKernelMix_apply, Measure.add_apply, Measure.smul_apply,
        Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      have hdx : Measure.dirac x B = 0 := by
        rw [Measure.dirac_apply' x hB,
          Set.indicator_of_notMem (hAB.notMem_of_mem_left hx)]
      rw [hdx, mul_zero, add_zero]
    rw [setLIntegral_congr_fun hA hcong, lintegral_const_mul _ (κ.measurable_coe hB)]
  simp only [isReversible_iff_on_disjoint]
  refine forall₂_congr fun A B => forall₃_congr fun hA hB hAB => ?_
  rw [hflux hA hB hAB, hflux hB hA hAB.symm]
  exact ENNReal.mul_right_inj hne ENNReal.ofReal_ne_top

end InvarianceReversibility

end ProbabilityTheory.Kernel

end
