# Double-coset / coset-intersection spectrum: verified reduction, mixing detection, and the scaling obstruction (2026-12-17)

Research increment for **operator direction 1** (multi-macro contraction),
picking up the spectral probe's "next step 1" and the chi2 probe's leading
route. Tool: `dev/human_shuffle_planner/double_coset_probe.py` (pure Python,
exact rational arithmetic; the four-check probe runs in ~25 s, the c-sweep in
~2 s). The object is the ideal alternating-projection operator

```
K = P_A P_B P_A
```

for the pile partition `A` (position blocks) and `B = T(A)` (the route-transported
blocks), where `P_A`, `P_B` are the within-pile uniform-averaging orthogonal
projections onto the right-coset indicator spaces `V_A`, `V_B` of the Young
subgroups `H_A = prod_i S_{s_i}`, `H_B`.

## The reduction (verified — checks (1)-(4), N <= 6)

Index the cosets `S_N/H_A`, `S_N/H_B` by the `m = N!/prod_i s_i!` card-to-pile
**membership patterns** (Diaconis-Simper: the double cosets of Young subgroups
are contingency tables). The **normalized coset-intersection (cross-Gram)
matrix**

```
M[a][b] = |x_a H_A cap y_b H_B| / sqrt(|H_A| |H_B|)
```

computes the whole spectrum without touching `S_N`:

* **(1)** `eig(P_A P_B P_A) = {sigma_i(M)^2} u {0^(N!-m)}` — the cross-Gram
  principal-angle reduction (`P_B P_A = W W^T U`-style factorization). Verified.
* **(2) Combinatorial entry formula.** With `d_{IJ} = |A_I cap B_J|` (the
  route-overlap matrix, itself a contingency table with margins = sizes) and
  `n_{IJ} = #{cards with A-label I, B-label J}` (read off the two patterns),
  a card's position must lie in `A_{labA(c)} cap B_{labB(c)}`, cards cannot
  leave their cell, and bijections within cells give
  `M[a][b] = prod_{I,J} d_{IJ}! / |H|` if `n_{IJ} = d_{IJ}` for every cell,
  and `0` otherwise. **Verified** for all tested configs (the earlier
  `val = 1` initialization bug — incompatible pairs scoring 1 instead of 0 —
  is fixed).
* **(3)** `dim(V_A cap V_B) = N!/|<H_A, H_B>|` = multiplicity of eigenvalue 1
  of `K`. Verified.
* **(4) Alternating-projection law.** `||(P_B P_A)^t - P_U||_2 = c^(2t-1)`
  with `c = sigma_2(M)` the Friedrichs cosine. Verified **exactly**:
  N=4 (2,2) dense `c = 1/2` (1/2, 1/8, 1/32); N=5 (2,3) `[[1,1],[1,2]]`
  `c = 1/3` (1/3, 1/27, 1/243); N=5 (2,3) `[[0,2],[2,1]]` `c = 2/3`
  (2/3, 8/27, 32/243).

## The mixing dichotomy (verified across all 33 small tables)

`M = v * J` with `J[a][b] = [n(a,b) = d]` and `v = prod d! / |H|`: the
normalized matrix is (a scalar times) the **transition matrix of the
"compatibility walk"** on membership patterns — from a pattern `a`, the next
pattern `b` is uniform on the fiber `{b : n(a,b) = d}`. It is row- and
column-stochastic with uniform stationary law, and `c = sigma_2(M)` is its
second singular value.

By (1) and (3), `dim(V_A cap V_B)` equals the number of singular values of `M`
equal to 1. So:

* a route is **mixing** iff `dim(V_A cap V_B) = 1` (`<H_A,H_B> = S_N`), iff
  exactly one singular value is 1 (the constants), and then `c < 1`;
* a **non-mixing** route (`<H_A,H_B>` a proper subgroup) has `dim > 1` and
  `c = 1` **exactly** — the idealized operator does not contract.

The c-sweep confirms the dichotomy on every table: diagonal / block-swap /
partial-block routes (e.g. (2,2,2) `[[0,0,2],[1,1,0],[1,1,0]]`,
`dim = 15`; `[[0,0,2],[2,0,0],[0,2,0]]`, `dim = 90`) give `c = 1`; the mixing
routes give `c in {1/4, 1/3, 1/2, 2/3}`. A striking regularity: every (2,2,2)
*cyclic* table gives `c = 1/2`, as does the (2,2) dense table and the (2,4)
`[[0,2],[2,2]]` table.

## Isotypic structure (structural observation, not a theorem yet)

`M` commutes with the diagonal `S_N` action (permuting card labels preserves
the contingency table `n(a,b)`), so the spectrum organizes into `S_N`-isotypic
components of `L^2(pats) = Ind_{H}^{S_N} 1`; the observed eigenvalue
multiplicities match irreducible dimensions in the tested cases. The
**card-level** pile-transition matrix `Q[I][J] = d_{IJ}/s_I` governs the
`M`-action on single-card-label observables: measured `c >= |eig_2(Q)|` in
every mixing family, with equality in 4 of 6 (e.g. (3,3) `[[1,2],[2,1]]`,
(2,4) `[[1,1],[1,3]]`), and `c` exceeding it in 2 — e.g. (2,3) `[[1,1],[1,2]]`
has `c = 1/3` from the `S^{(3,2)}` isotypic while `|eig_2(Q)| = 1/6`. So `c`
is the **max over isotypic eigenvalues**, and the standard isotypic
`S^{(N-1,1)}` need not be the maximizer.

## The scaling obstruction (the open problem)

At the reference scale `p = 10`, `n = 50` (piles of 5) the coset space has

```
m = 50! / (5!^10) ~ 5 * 10^43
```

elements (`m ~ 10^489` at `n = 500, p = 10`). Full enumeration of `M` is
infeasible, so the exact reduction — though verified — does not yet compute
`c` at realistic scale. A scalable route would evaluate the **isotypic
eigenvalues** `lambda_lambda(d)` directly (Hecke-algebra / spherical-function
theory for the Gelfand pair `(S_N, Young subgroup)`), giving
`c = max` over non-trivial isotypics without ever listing the coset space. No
closed formula for `lambda_lambda(d)` is established, and isotypics of
multiplicity > 1 (Kostka number > 1) would require matrix computations on the
multiplicity space. **This is the obstruction to turning the reduction into a
certificate**, and it is the leading open problem for direction 1.

## What this does and does not establish

*Verified (exact rational arithmetic, N <= 6):* the coset-intersection
reduction (1), the combinatorial entry formula (2), the intersection-dimension
identity (3), the alternating-projection law (4), and the mixing dichotomy
(`c = 1` iff `<H_A,H_B> != S_N`).
*Structure, not proof:* the isotypic organization and the card-level `Q`
bound `c >= |eig_2(Q)|`.
*Open:* a scalable computation of `c` (isotypic eigenvalues) — without it the
reduction yields no number at `p = 10, n = 50`.
*Unchanged:* every incumbent and bound in the H2/H3 ledger rows; the
deterministic all-pairs 121476 s incumbent remains the leading
DP-verified conjectural certificate (the proven certified upper bound is the
chained 230496 s; see the ledger's epistemic-status entry). No Lean changes in this increment.

## Next steps

1. **Isotypic / Hecke eigenvalue computation** for `lambda_lambda(d)` — the
   concrete route to `c` at scale (direction 1's "attempt the p=10, n=50
   table families" step).
2. **Direction 2 (lower bounds):** entropy-knapsack relaxation and
   redistribution-information accounting (assignment entropy
   `log2(n_i!/prod c_ij!)` per route; conditional-entropy / support-accounting
   theorem for legal cut-and-route schedules).

All numbers are synthetic-model computations on the ideal model; none is a
human-time claim or a Lean-certified theorem.