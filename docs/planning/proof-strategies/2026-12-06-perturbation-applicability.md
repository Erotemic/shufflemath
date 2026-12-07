# Operator perturbation applicability for imperfect-shuffle models (goal §6)

Date: 2026-12-06.  Scope: the investigation demanded by goal §6 — applicability
of Tau Ceti's finite-dimensional operator theory (the contributed Davis–Kahan
and Yu–Wang–Samworth results) to Shufflemath's imperfect-shuffle models — plus
the guide §6 "concrete first consumer" (the lazy mixture model), implemented in
`Shufflemath/FiniteDeck/ImperfectMixture.lean` (commit `f83b4d9`).

## 1. What Tau Ceti actually offers (statements inspected)

* `TauCeti/Analysis/InnerProductSpace/DavisEigenvalueChange.lean`,
  `le_sum_sq_eigenvalues_sub` — Davis's eigenvalue-change lower bound.
  Hypotheses: `T S : E →ₗ[𝕜] E` symmetric (`IsSymmetric`), `FiniteDimensional 𝕜 E`
  with `finrank 𝕜 E = n`, `𝕜` RCLike (ℝ or ℂ), an eigenbasis of `T`, the
  eigenvalues `μᵢ` of `S` pairwise separated by `γ ≥ 0`, and the diagonal
  perturbation bound `∑ᵢ hᵢ² ≤ (γ/√2)²`.  Conclusion: a lower bound for
  `∑ᵢ (μᵢ - λᵢ)²` in terms of the diagonal/off-diagonal parts of `S - T`.
* `TauCeti/Analysis/InnerProductSpace/YuWangSamworth/SinTheta.lean`,
  `sinThetaFrobenius_orderedEigenframe_le` — population-gap sine theorem for
  arbitrary ordered eigenframes.  Hypotheses: `A`, `B` symmetric, ordered
  eigenframes `u`, `v` selecting the same sorted indices `e : ι ↪ Fin n`, and a
  positive population gap `δ` separating the selected eigenvalues from all
  unselected ones.  Conclusion:
  `sinThetaFrobenius(U, V) ≤ 2 * min(√|ι| · ‖B - A‖, ‖B - A‖_F) / δ`.
* `TauCeti/Analysis/InnerProductSpace/YuWangSamworth/SingularVectors.lean` —
  the singular-vector branch, the route for **non-symmetric** perturbations.

Both headline theorems live over a finite-dimensional RCLike inner-product
space with symmetric linear endomorphisms and real-valued spectral data.

## 2. Why the symmetrization route is not instantiated in Lean today

The guide §6 route for a reversible imperfect exchange model with the same
positive stationary measure `π` is the symmetrization
`A = D^(1/2) P D^(-1/2)`, `B = D^(1/2) Q D^(-1/2)` and then
`ρ(Q) ≤ ρ(P) + ‖B - A‖₂` on the common mean-zero space.  Instantiating it on
the production Bernoulli–Laplace state space would require:

1. a real inner-product space of functions on `Membership N m` (or the
   macrostate interval) carrying the stationary-weighted inner product,
2. the kernel as a real linear endomorphism with a proof of symmetry under
   that inner product (reversibility transport),
3. square-root and inverse square-root operators `D^(±1/2)` and their
   composition laws,
4. the eigenframe/eigenbasis machinery (`finrank`, sorted spectra, population
   gaps) transported through the symmetrization.

`Shufflemath/Markov.lean` already states the exact boundary: the rational
weighted form `weightedInner` is degenerate at support-zero states and
"the real spectral statement (orthogonal eigenbasis in the stationary-weighted
form) requires moving to ℝ and handling support/positivity, which is out of
scope for this file".  Building that infrastructure is a substantial program of
its own; the guide correspondingly designates the **concrete first consumer**
below as the immediate deliverable and warns against adding unrelated research
scope.

## 3. The concrete first consumer — implemented (exact, not conservative)

Guide §6: "the genuine mixture `Q = (1-η)P + η I`, `0 ≤ η ≤ 1`, on the BL state
space. It is reversible with the same π, its eigenvalues are
`(1-η)*lambda_j + eta`, and `‖B-A‖₂ ≤ 2*eta`. Prove a selected bound for this
model with the exact mixture definition."

`Shufflemath/FiniteDeck/ImperfectMixture.lean` (aggregator-wired, standard
axioms) proves, for the exact mixture definition built with the `StdSimplex`
convex-space structure (`Convexity.convexCombPair`, so kernel rows are valid
distributions by construction):

* `applyFn_lazyMixtureKernel`: `applyFn Q f x = (1-η)·applyFn P f x + η·f x`.
* `applyFn_signedMode_lazyMixtureKernel` — the **exact eigenvalue relation**
  `applyFn Q F_j S = ((1-η)·blEigenvalue N m k j + η)·F_j S` on the signed-pair
  modes, where `λ_j = blEigenvalue N m k j` is the exact eigenvalue of `P`
  (`applyFn_signedMode_eq_blEigenvalue_mul`, `4f80ffe`).  This is sharper than
  the guide's conservative Weyl estimate `ρ(Q) ≤ ρ(P) + 2η`: the mixture
  eigenvalues are computed exactly, and the noise enters affinely.
* `abs_lazyMixture_factor_le`: `|(1-η)λ + η| ≤ η + (1-η)|λ|` — the
  noise-inflated ideal factor, valid for every `0 ≤ η ≤ 1` and every `λ`
  (hence for every ladder mode and every spectral-radius majorant).
* `abs_applyFn_signedMode_lazyMixtureKernel_le`: the concrete corollary
  `|applyFn Q F_j S| ≤ (η + (1-η)|λ_j|)·|F_j S|`.

Per the guide's own preference — "Prefer simpler direct probabilistic bounds
when they suffice" — the exact relation makes the imported Davis–Kahan
machinery unnecessary for this model; the Weyl route would only re-derive a
weaker bound.

## 4. Caveats recorded (goal §6)

* **Stationarity does not imply reversibility.**  The common-π symmetrization
  theorem applies only to reversible models with the *same* positive
  stationary measure; preserving a stationary law is not enough.
* **Not all imperfect riffles are reversible.**  For arbitrary nonreversible
  chains, use singular-value/contraction or kernel-perturbation bounds instead
  (Tau Ceti's `YuWangSamworth/SingularVectors.lean` is the applicable branch);
  symmetric-operator results must not be applied directly.
* **If π changes**, the simple common-π theorem no longer applies: first derive
  a comparison of the symmetrized operators and compare stationary vectors.
* **Hypotheses must be explicit**: self-adjointness (reversibility transport),
  the common underlying inner-product space, and spectral separation (the
  population gap `δ`) are all genuine premises of the imported theorems.
* **Operational certificates stay independent**: the mixture robustness result
  is a spectral demonstration only; it does not replace the R3 correlated-source
  and physical-protocol certificates, and allocation/terminal-order errors stay
  in the operational certificates.

## 5. Attributed follow-ups (not in-scope obligations)

* **Commander cluster Davis–Kahan** (guide §6 "useful follow-up"): the two
  equal negative modes at `-1/98` (pinned ladder, `03d78f4`) form a separated
  two-dimensional population; an ordered two-dimensional eigenframe bound would
  demonstrate the general subspace-stability result.  For the lazy mixture the
  subspaces are unchanged (a positive control, not an interesting
  perturbation); a noncommuting reversible perturbation would be needed to
  exercise the general theorem.  Deferred with the ℝ-infrastructure program of
  §2; do not identify individual vectors inside the repeated eigenvalue.
* **Weyl/gap comparison for general reversible perturbations**: immediate
  robustness priority *once* the ℝ symmetrization infrastructure of §2 exists;
  until then the exact mixture relation is the landed robustness statement.
