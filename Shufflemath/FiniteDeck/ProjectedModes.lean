module

public import Shufflemath.FiniteDeck.SignedPairEigenfunction
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open BernoulliLaplaceGeneral

/-!
# Projected modes of the Bernoulli--Laplace exchange (strategy guide §2.1)

The microscopic signed modes `F_j` live on the `m`-member piles
`Membership N m`.  Pushing them through the uniform count-fiber lift
`uniformCountFiberMembership p` turns them into functions `f_j` on the
macrostate space `BLState N m r`.  The G4 macro-intertwining
(`g4MacroIntertwining`) together with the microscopic eigenfunction identity
(`applyFn_signedMode_eq_blEigenvalue_mul`) then shows each `f_j` is an
eigenfunction of the macro Bernoulli--Laplace exchange kernel
`blExchangeKernel p` with the Johnson eigenvalue `blEigenvalue N m k j`:

```
applyFn (blExchangeKernel p) (blProjectedMode p j hj hjN)
  = fun x => blEigenvalue p.N p.m p.k j * blProjectedMode p j hj hjN x .
```

This is the first step of the guide's §2 spectral-projection program: the
macro chain diagonalises on the projected signed-pair modes, which is what
feeds the TV-contraction estimates (guide §2.2--§2.3) built on top of this
module.
-/

/-- **Projected mode** (guide §2.1): the microscopic signed mode `F_j` pushed
through the uniform count-fiber lift, as a function on the admissible
macrostates: `f_j = applyFn (uniformCountFiberMembership p) F_j`. -/
noncomputable def blProjectedMode (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) :
    BLState p.N p.m p.r → Rat :=
  applyFn (uniformCountFiberMembership p)
    (fun S : Membership p.N p.m => signedMode p.N p.r j p.hrN hj hjN S.1)

/-- **Macro eigenfunction identity** (guide §2.1): each projected mode is an
eigenfunction of the macro Bernoulli--Laplace exchange kernel with the Johnson
eigenvalue.  The chain is:
`applyFn Q (applyFn U F_j) = applyFn (Q ⊳ U) F_j` (`applyFn_comp`),
`Q ⊳ U = U ⊳ P` (`g4MacroIntertwining`),
`applyFn (U ⊳ P) F_j = applyFn U (applyFn P F_j)` (`applyFn_comp`),
`applyFn P F_j = λ_j · F_j` (microscopic identity), and scalar extraction
(`applyFn_smul`). -/
theorem blProjectedMode_eigen (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) :
    applyFn (blExchangeKernel p) (blProjectedMode p j hj hjN) =
      fun x => blEigenvalue p.N p.m p.k j * blProjectedMode p j hj hjN x := by
  funext x
  simp only [blProjectedMode]
  rw [← applyFn_comp (blExchangeKernel p) (uniformCountFiberMembership p)
      (fun S : Membership p.N p.m => signedMode p.N p.r j p.hrN hj hjN S.1)]
  rw [← g4MacroIntertwining p]
  rw [applyFn_comp (uniformCountFiberMembership p) (subsetExchangeMembershipKernel p)
      (fun S : Membership p.N p.m => signedMode p.N p.r j p.hrN hj hjN S.1)]
  have heig : applyFn (subsetExchangeMembershipKernel p)
      (fun S : Membership p.N p.m => signedMode p.N p.r j p.hrN hj hjN S.1) =
      fun S => blEigenvalue p.N p.m p.k j *
        signedMode p.N p.r j p.hrN hj hjN S.1 := by
    funext S
    exact applyFn_signedMode_eq_blEigenvalue_mul p j hj hjN S
  rw [heig]
  have hsmul : (fun S => blEigenvalue p.N p.m p.k j *
        signedMode p.N p.r j p.hrN hj hjN S.1) =
      blEigenvalue p.N p.m p.k j •
        (fun S : Membership p.N p.m => signedMode p.N p.r j p.hrN hj hjN S.1) := by
    funext S
    rfl
  rw [hsmul, applyFn_smul]
  rfl

/-- Pointwise form of `blProjectedMode_eigen`. -/
theorem blProjectedMode_eigen_apply (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) (x : BLState p.N p.m p.r) :
    applyFn (blExchangeKernel p) (blProjectedMode p j hj hjN) x =
      blEigenvalue p.N p.m p.k j * blProjectedMode p j hj hjN x :=
  congrFun (blProjectedMode_eigen p j hj hjN) x

/-- The `j = 0` projected mode is the constant function `1` (the empty signed
mode, averaged over the uniform fibre), matching `blEigenvalue_zero`. -/
theorem blProjectedMode_zero (p : ExchangeAdmissible) :
    blProjectedMode p 0 (Nat.zero_le p.r) (by simpa using p.hrN) = fun _ => 1 := by
  funext x
  simp only [blProjectedMode, applyFn]
  simp only [signedMode_zero]
  have h2 : (∑ S : Membership p.N p.m,
      Dist.mass (uniformCountFiberMembership p x) S * 1) =
      ∑ S : Membership p.N p.m, Dist.mass (uniformCountFiberMembership p x) S := by
    apply Finset.sum_congr rfl
    intro S _
    ring
  rw [h2]
  exact Dist.sum_mass _

/-! ### Cardinality of the macrostate interval -/

/-- **Cardinality of the macrostate space** (guide §4): the admissible
special-card counts form the integer interval `blLo .. blHi`, whose length
is the projected degree `min (min m (N - m)) (min r (N - r))`.  This
identifies the dimension of the function space
`BLState N m r → Rat` with the number `d + 1` of projected modes, the
prerequisite for the eigenbasis theorem (`blProjectedMode_basis`). -/
theorem blState_card (N m r : Nat) (hm : m ≤ N) (hr : r ≤ N) :
    Fintype.card (BLState N m r) = min (min m (N - m)) (min r (N - r)) + 1 := by
  have hcard : Fintype.card (BLState N m r) =
      (Finset.Icc (blLo N m r) (blHi N m r)).card :=
    Fintype.card_ofFinset (Finset.Icc (blLo N m r) (blHi N m r))
      (fun x => by simp only [Finset.mem_Icc, Set.mem_Icc])
  rw [hcard, Nat.card_Icc, blHi_def, blLo_def]
  omega

/-- Admissible form of `blState_card`. -/
theorem blState_card_adm (p : ExchangeAdmissible) :
    Fintype.card (BLState p.N p.m p.r) =
      min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1 :=
  blState_card p.N p.m p.r (Nat.le_of_lt p.hmn) p.hrN

/-! ### Orthogonality of projected modes under detailed balance (guide §2.2) -/

/-- **Orthogonality identity**: the projected modes are eigenfunctions of the
exchange kernel (`blProjectedMode_eigen`), and the kernel is self-adjoint in
the stationary-weighted bilinear form (`selfAdjoint_of_detailedBalance` +
`blDetailedBalance`).  Comparing the two evaluations of
`weightedInner π f_i (P f_j)` gives `(λ_i - λ_j) · ⟨f_i, f_j⟩_π = 0`. -/
theorem weightedInner_blProjectedMode_sub_mul (p : ExchangeAdmissible) (i j : Nat)
    (hi : i ≤ p.r) (hiN : p.r + i ≤ p.N) (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) :
    (blEigenvalue p.N p.m p.k i - blEigenvalue p.N p.m p.k j) *
      weightedInner (blStationaryDist p)
        (blProjectedMode p i hi hiN) (blProjectedMode p j hj hjN) = 0 := by
  have hadj :
      weightedInner (blStationaryDist p) (blProjectedMode p i hi hiN)
          (applyFn (blExchangeKernel p) (blProjectedMode p j hj hjN)) =
        weightedInner (blStationaryDist p) (blProjectedMode p j hj hjN)
          (applyFn (blExchangeKernel p) (blProjectedMode p i hi hiN)) :=
    selfAdjoint_of_detailedBalance (blStationaryDist p) (blExchangeKernel p)
      (blDetailedBalance p) (blProjectedMode p i hi hiN) (blProjectedMode p j hj hjN)
  have heig_j :
      applyFn (blExchangeKernel p) (blProjectedMode p j hj hjN) =
        blEigenvalue p.N p.m p.k j • blProjectedMode p j hj hjN := by
    funext x
    rw [blProjectedMode_eigen_apply p j hj hjN x]
    simp [Pi.smul_apply, smul_eq_mul]
  have heig_i :
      applyFn (blExchangeKernel p) (blProjectedMode p i hi hiN) =
        blEigenvalue p.N p.m p.k i • blProjectedMode p i hi hiN := by
    funext x
    rw [blProjectedMode_eigen_apply p i hi hiN x]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [heig_j, weightedInner_smul_right, heig_i, weightedInner_smul_right] at hadj
  have hsymm :
      weightedInner (blStationaryDist p) (blProjectedMode p j hj hjN)
          (blProjectedMode p i hi hiN) =
        weightedInner (blStationaryDist p) (blProjectedMode p i hi hiN)
          (blProjectedMode p j hj hjN) :=
    weightedInner_comm (blStationaryDist p) (blProjectedMode p j hj hjN)
      (blProjectedMode p i hi hiN)
  rw [hsymm] at hadj
  have key :
      (blEigenvalue p.N p.m p.k i - blEigenvalue p.N p.m p.k j) *
          weightedInner (blStationaryDist p) (blProjectedMode p i hi hiN)
            (blProjectedMode p j hj hjN) =
        blEigenvalue p.N p.m p.k i *
            weightedInner (blStationaryDist p) (blProjectedMode p i hi hiN)
              (blProjectedMode p j hj hjN)
          - blEigenvalue p.N p.m p.k j *
            weightedInner (blStationaryDist p) (blProjectedMode p i hi hiN)
              (blProjectedMode p j hj hjN) := by ring
  rw [key, hadj]
  ring

/-- **Distinct eigenvalues force orthogonal modes**: the degenerate case of
`weightedInner_blProjectedMode_sub_mul` when `λ_i ≠ λ_j`. -/
theorem weightedInner_blProjectedMode_eq_zero_of_ne (p : ExchangeAdmissible)
    (i j : Nat) (hi : i ≤ p.r) (hiN : p.r + i ≤ p.N)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N)
    (hne : blEigenvalue p.N p.m p.k i ≠ blEigenvalue p.N p.m p.k j) :
    weightedInner (blStationaryDist p)
      (blProjectedMode p i hi hiN) (blProjectedMode p j hj hjN) = 0 :=
  (mul_eq_zero.mp (weightedInner_blProjectedMode_sub_mul p i j hi hiN hj hjN)).resolve_left
    (sub_ne_zero.mpr hne)

end FiniteDeck
end Shufflemath