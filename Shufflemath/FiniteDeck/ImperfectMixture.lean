module

public import Shufflemath.FiniteDeck.SignedPairEigenfunction
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open BernoulliLaplaceGeneral

/-! # Imperfect-shuffle robustness: the lazy mixture model (goal §6)

The integration guide (`docs/planning/proof-strategies/
2026-12-05-tauceti-integration.md`, §6) designates the genuine mixture
`Q = (1-η)·P + η·I`, `0 ≤ η ≤ 1`, on the Bernoulli–Laplace state space as the
concrete first consumer of the perturbation-robustness program: it is
reversible with the same stationary measure, its eigenvalues are
`(1-η)·λ_j + η`, and the guide's conservative Weyl route bounds the
symmetrized operator distance by `2η`.  This module proves the *exact*
eigenvalue relation for the mixture on the signed-pair modes — simpler and
sharper than the imported Davis–Kahan machinery, per the guide's preference
for direct bounds when they suffice — together with the robustness estimate
`|(1-η)λ + η| ≤ η + (1-η)|λ|`.

The mixture is built with the `StdSimplex` convex-space structure
(`Convexity.convexCombPair`), so every kernel row is automatically a valid
distribution: no separate nonnegativity/normalization proof obligations. -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The lazy (imperfect) mixture kernel `Q = (1-η)·P + η·I`: with probability
`1-η` run the exchange `P`, with probability `η` stay put. -/
noncomputable def lazyMixtureKernel (η : Rat) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (P : FiniteKernel α α) : FiniteKernel α α :=
  fun x => Convexity.convexCombPair (1 - η) η (by linarith) hη0 (by linarith)
    (P x) (Dist.pointMass x)

theorem mass_lazyMixtureKernel (η : Rat) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (P : FiniteKernel α α) (x y : α) :
    Dist.mass (lazyMixtureKernel η hη0 hη1 P x) y =
      (1 - η) * Dist.mass (P x) y + η * Dist.mass (Dist.pointMass x) y := by
  have h := Convexity.StdSimplex.weights_convexCombPair (P x) (Dist.pointMass x)
    (1 - η) η (by linarith) hη0 (by linarith)
  simp only [lazyMixtureKernel, Dist.mass]
  rw [h, Dist.pointMass, Convexity.StdSimplex.weights_single]
  simp [Finsupp.single_apply]

/-- The row expectation of the lazy mixture is the convex combination of the
row expectations: `applyFn Q f x = (1-η)·applyFn P f x + η·f x`. -/
theorem applyFn_lazyMixtureKernel (η : Rat) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (P : FiniteKernel α α) (f : α → Rat) (x : α) :
    applyFn (lazyMixtureKernel η hη0 hη1 P) f x =
      (1 - η) * applyFn P f x + η * f x := by
  simp only [applyFn, mass_lazyMixtureKernel η hη0 hη1 P, Dist.mass_pointMass]
  have hdistrib (y : α) :
      ((1 - η) * Dist.mass (P x) y + η * (if y = x then 1 else 0)) * f y =
        (1 - η) * (Dist.mass (P x) y * f y) + η * ((if y = x then 1 else 0) * f y) := by
    ring
  rw [Finset.sum_congr rfl (fun y _ => hdistrib y), Finset.sum_add_distrib,
    ← Finset.mul_sum, add_right_inj]
  have hpt2 (y : α) : (if y = x then 1 else 0) * f y = (if y = x then f y else 0) := by
    split <;> ring
  rw [← Finset.mul_sum, Finset.sum_congr rfl (fun y _ => hpt2 y),
    Finset.sum_ite_eq']
  simp

/-- **Exact eigenvalue relation for the lazy mixture.**  The signed-pair mode
`F_j` is an eigenfunction of the imperfect mixture `Q = (1-η)·P + η·I` with
eigenvalue `(1-η)·λ_j + η`, where `λ_j = blEigenvalue N m k j` is the exact
eigenvalue of `P` (`applyFn_signedMode_eq_blEigenvalue_mul`).  This is the
guide §6 "concrete first consumer": the robustness statement is exact, not a
conservative Weyl estimate. -/
theorem applyFn_signedMode_lazyMixtureKernel
    (p : ExchangeAdmissible) (j : Nat) (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N)
    (η : Rat) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (S : Membership p.N p.m) :
    applyFn (lazyMixtureKernel η hη0 hη1 (subsetExchangeMembershipKernel p))
      (fun T => signedMode p.N p.r j p.hrN hj hjN T.1) S =
      ((1 - η) * blEigenvalue p.N p.m p.k j + η) *
        signedMode p.N p.r j p.hrN hj hjN S.1 := by
  rw [applyFn_lazyMixtureKernel η hη0 hη1 (subsetExchangeMembershipKernel p),
    applyFn_signedMode_eq_blEigenvalue_mul p j hj hjN S]
  ring

/-- **Robustness estimate for the mixture factor.**  For `0 ≤ η ≤ 1`,
`|(1-η)·λ + η| ≤ η + (1-η)·|λ|`: the imperfect-model contraction factor is
bounded by the ideal factor inflated by the noise level. -/
theorem abs_lazyMixture_factor_le (η lam : Rat) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    |(1 - η) * lam + η| ≤ η + (1 - η) * |lam| := by
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  rw [abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_left (neg_le_abs lam) h1η
    rw [mul_neg] at h
    linarith
  · have h := mul_le_mul_of_nonneg_left (le_abs_self lam) h1η
    linarith

/-- The mixture factor bounded through any majorant `ρ` of `|λ|` (e.g. a
spectral-radius bound): `|(1-η)·λ + η| ≤ η + (1-η)·ρ`. -/
theorem abs_lazyMixture_factor_le_of_abs_le (η lam rho : Rat) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hlam : |lam| ≤ rho) :
    |(1 - η) * lam + η| ≤ η + (1 - η) * rho := by
  calc |(1 - η) * lam + η| ≤ η + (1 - η) * |lam| :=
        abs_lazyMixture_factor_le η lam hη0 hη1
    _ ≤ η + (1 - η) * rho :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hlam (sub_nonneg.mpr hη1))

/-- **Concrete robustness corollary.**  The row expectation of the imperfect
mixture mode is bounded by the noise-inflated ideal factor:
`|applyFn Q F_j S| ≤ (η + (1-η)·|λ_j|)·|F_j S|`. -/
theorem abs_applyFn_signedMode_lazyMixtureKernel_le
    (p : ExchangeAdmissible) (j : Nat) (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N)
    (η : Rat) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (S : Membership p.N p.m) :
    |applyFn (lazyMixtureKernel η hη0 hη1 (subsetExchangeMembershipKernel p))
      (fun T => signedMode p.N p.r j p.hrN hj hjN T.1) S| ≤
      (η + (1 - η) * |blEigenvalue p.N p.m p.k j|) *
        |signedMode p.N p.r j p.hrN hj hjN S.1| := by
  rw [applyFn_signedMode_lazyMixtureKernel p j hj hjN η hη0 hη1 S]
  calc |((1 - η) * blEigenvalue p.N p.m p.k j + η) *
        signedMode p.N p.r j p.hrN hj hjN S.1|
      = |(1 - η) * blEigenvalue p.N p.m p.k j + η| *
          |signedMode p.N p.r j p.hrN hj hjN S.1| := abs_mul _ _
    _ ≤ (η + (1 - η) * |blEigenvalue p.N p.m p.k j|) *
          |signedMode p.N p.r j p.hrN hj hjN S.1| :=
        mul_le_mul_of_nonneg_right
          (abs_lazyMixture_factor_le_of_abs_le η (blEigenvalue p.N p.m p.k j)
            (abs (blEigenvalue p.N p.m p.k j)) hη0 hη1 (le_rfl))
          (abs_nonneg _)

end FiniteDeck
end Shufflemath
