# Sharper ideal-chain bound (2026-12-24)

Code: `experiments/human_shuffle/plancherel.py`, tests
`tests/test_plancherel_routing_bound.py`. Status: paper proof + Python, no Lean, no
independent review. It replaces the last step of the
[trace certificate](2026-12-22-plancherel-routing-certificate.md); the trace bounds
`h_k` and `T_N` are unchanged.

Extended the same day by [swap routes](2026-12-24-swap-routes.md); the last two sections
below describe the state before that.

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

**3. Degrees 1 and 2 are exact.** They are the chains followed by one and two marked
cards. `sum_{degree k} f^mu ||A_lam^R||_HS^2` is an alternating sum of the traces of
the R-step chains, computed in integers (`low_degrees`). This is far below `h_k^R`:
at N=1000, p=20 the one-card matrix is nilpotent. For `k >= 3` the known degrees are
also subtracted first: `h_k <= (T_J - 1 - J h_1 - C(J,2) h_2) / C(J,k)`, `J <= N-k`.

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

**5. Rounding.** `T_J / J!` is about `1/J!`, so the old fixed-point sums were pure
rounding error beyond J = 350 at N=1000. Scaling the polynomial variable by N/e fixes
this, and `T_N` now agrees with its exact value.

## Effect

| | routes before | routes now | U before | U now |
|---|---|---|---|---|
| N=1000, 1/1000 | 7 | 4 | 22147 | 13441 |
| N=1000, 1/100 | 6 | 4 | 18316 | 12391 |
| N=503 size-dep., 1/1000 | 4 | 4 | 8462 | 7738 |
| N=503 size-dep., 1/100 | 3 | 3 | 6491 | 5873 |
| N=200, 1/1000 | 3 | 3 | 915 | 879 |

## What blocks fewer routes

- N=500, R=3 at 1/1000: `c_3 = 0.00109` comes from one true mode, "two cards in the
  same pile", with eigenvalue 4/49 - 1/10. It needs a different table in one route.
- Sparser tables (tried circulants with q of p nonzero cells) lose more routes than
  they save: N=1000 with q=19 needs 7 routes, and N=500 with q=9 needs 7.
- N=500 tables `5 + E` with `E^2 = 0` in a 5 x 5 block reach `c_3 = 0.00091`, but the
  plan costs 3756 s against 3688 s: without the exact cancellation of a constant
  table the riffles need more passes.

## An argument that does not work

The first-order riffle error is a sum of antisymmetric two-card functions, on which g
routes act as `Lambda^2` of the one-card matrix. It is tempting to conclude that g+1
ideal phases damp it by `||B^g||`; that would give N=1000 in 12148 s and N=99 in
313 s. The operator norm lives in L2(all decks), but the error starts on a single
coset (fixed pile contents), where its L2 norm is larger by the square root of the
number of cosets. The resulting bound held in 80 brute-force cases with N <= 9, but
it is **not proved** and not used.
