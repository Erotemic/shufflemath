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

## Increment 2, layer 1 (DONE): `Shufflemath/FiniteDeck/PlancherelSymmetry.lean`

The start-independence step, finite sums only, no representation theory:

| Theorem | Statement | Method |
|---|---|---|
| `chi2_kernel_row` | `chi2 (K x) U = N * Σ_y K(x,y)² − 1` | per-term expansion (`mass_uniformDist`, `field_simp`), `Dist.sum_mass`, `Finset.sum_const` |
| `rowSq_const_of_equivariant` | kernel commuting with a transitive action has constant `Σ_z K(x,z)²` | carry `x ↦ y` by `g`, mass-form commutation, `Finset.sum_bij` reindex `z ↦ g⁻¹ • z` |
| `chi2_kernel_row_eq_hs_sum` | `chi2 (K x) U = Σ_{a,b} K(a,b)² − 1` when row sums of squares are constant | `chi2_kernel_row` + reindexing |
| `chi2_kernel_row_const_of_transitive` | `chi2 (K x) U` start-independent under transitive symmetry | combination of the above |

Exact-rational throughout (no square roots); the HS identity is the Lean
form of the certificate's `chi2(delta_x P, U) = ||P||_HS² − 1` reduction.
The mass-form commutation hypothesis `mass (K (g•x)) z = mass (K x) (g⁻¹•z)`
is what the reindexing needs; the kernel-level form
`K (g•x) = (K x).map (MulAction.toPerm g)` implies it via the pushforward
mass formula (not yet needed — deferred to the instantiation layer).
Registered in the aggregator and the gate's targeted-module list.

## Increment 2, layer 2 (DONE): `Shufflemath/FiniteDeck/PlancherelRelabel.lean`

The permutation action on the allocation space and its transitivity — the
hypotheses `rowSq_const_of_equivariant` / `chi2_kernel_row_const_of_transitive`
need:

| Declaration | Statement | Method |
|---|---|---|
| `Allocation.relabelSMul` | `g • A := A.val ∘ g⁻¹` is again an allocation with profile `n` | filter-image bijection `x ↦ g x`, `Finset.card_image_of_injective` |
| `instMulActionPerm` | `MulAction (Equiv.Perm (Fin N)) (Allocation N p n)` | `one_smul`/`mul_smul` pointwise (`inv_def`, `mul_inv_rev`) |
| `fiber` / `card_fiber` | `fiber A i = {x // A.val x = i}` has card `n i` | `Fintype.card_of_subtype` + `A.property i` |
| `exists_perm_comp` | `∃ g : Perm (Fin N), A.val ∘ g = B.val` | fiberwise `Fintype.equivOfCardEq`, glued via `Equiv.sigmaFiberEquiv` / `Equiv.sigmaCongrRight` |
| `perm_smul_transitive` | `∃ g, g • A = B` (the action is transitive) | witness `g0⁻¹` from `exists_perm_comp`, `inv_inv` |

Registered in the aggregator and the gate's targeted-module list. Builds
clean; no sorries.

**Elaboration lesson (recorded for the next layers):** `⁻¹` must never sit
under `Function.comp` — `A.val ∘ g⁻¹` makes the elaborator re-solve `Inv.inv`
at the *function* type and fail with "no instance `Inv (Fin N → Fin N)`".
Application form `fun x => A.val (g⁻¹ x)` elaborates fine; likewise use
`funext` + application-form `show` instead of function-equality `show`
before rewriting inverses. The sigma-glue design (rather than pointwise
fiber gluing) was essential: pointwise `e (B.val x)` vs `e (B.val y)` are
different equivalences requiring dependent transport, while the sigma route
makes `A.val (g x) = B.val x` definitional.

**Next layer (increment 2, layer 2b):** instantiate the symmetry for the
routing protocol — the deck-relabelling action above against the actual
routing kernel `P`, prove the mass-form commutation
`mass (P (g•x)) z = mass (P x) (g⁻¹•z)`, and conclude start-independence.
Existing pieces to reuse: `PositionAction.lean` (`act(p, d) = p.trans d`,
`*`-vs-`trans` orientation settled), `RelabelInvariance.lean`
(`map_bijection_inverse`, `tv_bijective_invariance`, `relabel_equiv`),
`AllocationProjection.lean` (`obsAlloc`).  Then the degree-split pieces
(W_k conditional expectation, C(N,k) multiplicity, hook-length tail) per
the plan below.

## Increment 2 (full): the operator-norm bound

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