# Sharper ideal-chain bound (2026-12-24)

Code: `experiments/human_shuffle/plancherel.py`, tests
`tests/test_plancherel_routing_bound.py`. Status: paper proof + Python, no Lean, no
independent review. It replaces the last step of the
[trace certificate](2026-12-22-plancherel-routing-certificate.md); the trace bounds
`h_k` and `T_N` are unchanged.

Notation: `A_lam` is one ideal round `e T e` on the irreducible `S^lam`,
`H_lam = ||A_lam||_HS^2`, `d_lam = dim S^lam`, `k = N - lam_1`, and `mu` is `lam`
without its first row. For every start deck

    chi2(R) = sum_{lam != (N)} d_lam ||A_lam^R||_HS^2 <= sum d_lam H_lam^R.

**1. No shape count.** `T_N = sum_lam d_lam H_lam` is the full trace. So
`H_lam <= T_N / d_lam`, and for any set of shapes of dimension at least `D`

    sum d_lam H_lam^R <= (T_N / D)^(R-1) sum d_lam H_lam <= T_N (T_N / D)^(R-1).

The old bound multiplied by the number of shapes, about 10^40 at N=1000, p=20.

**2. Middle degrees.** `d_lam <= C(N,k) f^mu` and `sum_mu f^mu H_lam <= h_k` give
`sum_{degree k} d_lam H_lam <= C(N,k) h_k`, and each `H_lam <= min(h_k, T_N/d_k)`
with `d_k` the least dimension in degree k. Degree k adds at most
`C(N,k) h_k min(h_k, T_N/d_k)^(R-1)`.

**3. Degree 1 is exact.** On `S^(N-1,1)` the round is the matrix
`m_ij / sqrt(s_i s_j)` minus its trivial part, so the term is
`(N-1)(tr((D^-1 m)^R (D^-1 m^T)^R) - 1)`. Balanced tables with cells 2 and 3 are far
better than `h_1^R` suggests: at N=1000, p=20 the matrix is nilpotent.

**4. Least dimensions.** Let `a = lam_1` and let `mu'_j` be the column lengths of
`mu`. The hook formula gives

    d_lam = C(N,k) f^mu prod_{j<=a} c_j / (c_j + mu'_j),   c_j = a - j + 1.

All of `mu` lies in the first `w = min(a,k)` columns. `g(x) = sum -log(1 + x_j/c_j)`
is convex, and at the constant point `t = k/w` its gradient `-1/(c_j + t)` decreases
in j. As `mu'_j` is nonincreasing with mean t, Chebyshev's sum inequality gives
`g(mu') >= g(t)`. So the product is at least
`Gamma(a+1) Gamma(a-w+1+t) / (Gamma(a-w+1) Gamma(a+1+t))`, with equality for two
rows. Recursing on `mu` gives `log_min_dims` in O(N^2). Tested against every shape
with at most p rows, for N up to 25.

## Effect

| | routes before | routes now | U before | U now |
|---|---|---|---|---|
| N=1000, 1/1000 | 7 | 5 | 22147 | 16534 |
| N=1000, 1/100 | 6 | 5 | 18316 | 15325 |
| N=503 size-dep., 1/1000 | 4 | 4 | 8462 | 7866 |
| N=503 size-dep., 1/100 | 3 | 3 | 6491 | 5984 |
| N=200, 1/1000 | 3 | 3 | 915 | 885 |

## What blocks fewer routes

- N=1000, R=4: shapes with k between about 270 and 340 and `mu` close to one row.
  There `T_N/d_lam` is too large and `h_k` is dominated by shapes with large `f^mu`.
  A trace on k-subsets instead of k marked cards would isolate them.
- N=500, R=3 at 1/1000: `c_3 = 0.00109` comes from one true mode, "two cards in the
  same pile", with eigenvalue 4/49 - 1/10. It needs a different table in one route.
- Sparser tables (tried circulants with q of p nonzero cells) lose more routes than
  they save: N=1000 with q=19 needs 7 routes, and N=500 with q=9 needs 7.
