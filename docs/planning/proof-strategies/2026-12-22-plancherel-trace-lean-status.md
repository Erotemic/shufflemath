# Plancherel trace certificate — Lean formalization status

**Date:** 2026-12-22 (increment 1 complete)
**Companion:** ledger addendum 19; guide
[`2026-12-22-plancherel-routing-certificate.md`](2026-12-22-plancherel-routing-certificate.md) §5.5.

## Increment 1 (DONE): `Shufflemath/FiniteDeck/PlancherelTrace.lean`

The final conversion step of the certificate, proved over ℚ with no sqrt in
the algebra:

| Theorem | Statement | Method |
|---|---|---|
| `chi2` | `Σ_x (μ x − ν x)²/ν x` (Rat, Fintype) | definition |
| `chi2_nonneg` | `0 ≤ chi2 μ ν` | `Finset.sum_nonneg` |
| `chi2_eq_zero_iff` | `chi2 = 0 ↔ μ = ν` | `Finset.single_le_sum` term extraction, `sq_eq_zero_iff` |
| `two_tv_sq_le_chi2` | `(2·TV)² ≤ chi2 μ ν` | Engel-form C-S (`Finset.sq_sum_div_le_sum_sq_div`) + `Dist.sum_mass` + `sq_abs` |
| `tv_le_sqrt_chi2_div_two` | `TV ≤ √χ²/2` | `Real.sq_sqrt`, `exact_mod_cast`, `nlinarith` |

Registered in `Shufflemath.lean` (aggregator) and the
`dev/verify_next_phase.sh` targeted-module list. Builds clean; no sorries;
no new warnings from the module.

**Why Engel form:** Mathlib's `sq_sum_div_le_sum_sq_div` is exactly
`(Σf)²/Σg ≤ Σ f²/g` for `g > 0`, proven without square roots
(Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean). With `f = |μ−ν|`,
`g = ν`, `Σg = 1` (`Dist.sum_mass`), and `|d|² = d²` (`sq_abs`), the chain
closes in one `calc`. The naive route (real Cauchy–Schwarz with
`√u_x` weights) needs irrational weights and casting; unnecessary.

## Increment 2 (NEXT): the operator-norm bound

Target: `chi2 (δ_x P^R) U ≤ Σ_{k≤K} C(N,k) h_k^R + tail` for the routing
operator `P`, then feed through `two_tv_sq_le_chi2` and combine with
PileTelescope's flat residual (`pileProtocol_tv_le_telescopeBound` already
takes per-pile pass counts `a : Fin p → Nat`, so the mixed-r vectors from
addendum 18 fit directly).

Per guide §5.5, the pieces:

1. **P commutes with S_N** (deck symmetry of the riffle protocol).
2. **Conditional expectation E[f|S]** for a k-subset S: if f ∈ W_k is a
   P*P-eigenvector, some E[f|S] is a nonzero eigenvector on the k-card
   space with the same eigenvalue → operator bound by h_k.
3. **Injectivity** of f ↦ (E[f|S])_S on W_k → C(N,k) multiplicity.
4. **Tail:** "every nonzero S_N-invariant subspace of W_k has dimension
   ≥ D_k" — elementary proof preferred before Specht theory; the
   hook-length dimension bound (addendum 17) is the Python-side validated
   version.
5. Section 2 of the guide: finite sums only; section 3 needs multiplicity
   of W_k in V_J ≥ C(J,k) times that in V_k.

Existing infrastructure: `Shufflemath/Finite.lean` (Dist, FiniteKernel,
Giry monad), `Shufflemath/TotalVariation.lean` (tv machinery),
`Shufflemath/FiniteDeck/PileTelescope.lean` (flat residual, per-pile
passes), `Shufflemath/FiniteDeck/BLTVBounds.lean` (weighted inner products,
orthogonality). No HS-norm or representation-theory layer exists yet —
increment 2 will need at least a Matrix/Finset-based HS norm on the
permutation action.

## Blockers / stop-list reminders

- `hfix` discharge: STOP list (review 2026-12-22).
- `pileProtocol_tv_le_single_injection`'s `hfix` cannot be discharged
  across a route — do not attempt; the flat residual is the valid path.
- A4 riffle-convention bridge still owed before the general two-pile
  theorem.

**Goal status: NOT COMPLETE.** L side remains the main gap (N=500 ε=1/1000
[228, 5041] ≈ 22.1x). B2 ingredient (adjacent-pair survival = 1/2 + 2^-s,
structural proof) landed the same day; see ledger addendum 19.