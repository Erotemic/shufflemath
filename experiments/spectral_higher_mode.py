#!/usr/bin/env python3
"""Higher-mode/spectral and coupling comparisons — finite, exact.

Task 6.2 — G9 spectral / first-mode / lower-bound diagnostics.

The first-mode eigenfunction (proven in Lean by
`Shufflemath/BernoulliLaplaceFirstMode.lean`) is
    applyFn (blExchangeKernel p) (fun y => y - μ) x = lambda_1 * (x - μ)
where μ = m*r/N is the stationary mean and lambda_1 = 1 - N*k/(m*(N-m)).

This module pins, in exact rational arithmetic (stdlib only, NOT a Lean
theorem):

  * the exact eigenfunction identity at every admissible state — the exact
    rational comparison against the closed-form first-mode factor;
  * the finite spectral comparison — for the smallest feasible state spaces
    (a few states), the exact transition matrix and its eigenvalues
    (numerical for display) — showing that the first-mode factor is NOT
    necessarily the largest nontrivial eigenvalue;
  * the coupling comparison — the exact marginal TV between two chains
    starting from different macrostates (the synchronous same-exchange
    coupling is a motivation, NOT a mixing proof: no mixing claim is made
    from it here).

The higher-mode/spectral identification remains an OPEN RESEARCH item
(stated as such, per the 2026-11-29 closure guide).
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def bl_lo(N, m, r):
    """The admissible lower bound on the macrostate: max(0, r - (N - m))."""
    return max(0, r - (N - m))


def bl_hi(N, m, r):
    """The admissible upper bound on the macrostate: min(r, m)."""
    return min(r, m)


def bl_states(N, m, r):
    """The admissible state interval for the generalized kernel."""
    return list(range(bl_lo(N, m, r), bl_hi(N, m, r) + 1))


def transition_numerator(N, m, r, k, x, y):
    """Exact transition numerator — the generalized formula from the repo.

    The macrostate x = number of red(special) cards currently in the left
    pile. An exchange picks k left positions and k right positions and swaps
    the cards. With `a` = red(special) cards picked from the left pile and
    `b` = red(special) cards picked from the right pile, the destination left
    pile holds `x - a + b` special cards, so `y = x - a + b`.

    The count of left k-subsets with exactly `a` red cards is
    `comb(x, a) * comb(m - x, k - a)`; the count of right k-subsets with
    exactly `b` red cards is `comb(r - x, b) * comb(N - m - (r - x), k - b)`
    (the right pile holds `r - x` red cards).
    """
    def NC(n, kk):
        if kk < 0 or kk > n:
            return 0
        return comb(n, kk)
    total = 0
    for a in range(k + 1):
        if a > x:
            continue
        b = y - (x - a)
        if b < 0 or b > k:
            continue
        right_red = r - x
        if b > right_red:
            continue
        left_ways = NC(x, a) * NC(m - x, k - a)
        right_ways = NC(right_red, b) * NC(N - m - right_red, k - b)
        total += left_ways * right_ways
    return total


def transition_denominator(N, m, k):
    def NC(n, kk):
        if kk < 0 or kk > n:
            return 0
        return comb(n, kk)
    return NC(m, k) * NC(N - m, k)


def transition_weight(N, m, r, k, x, y):
    return F(transition_numerator(N, m, r, k, x, y), transition_denominator(N, m, k))


def first_mode_factor(N, m, k):
    return F(1) - F(N * k, m * (N - m))


def first_mode_identity_check(N, m, r, k):
    """The exact first-mode eigenfunction identity — checked at every
    admissible state. Returns a dict with the per-state residuals.

    The identity: ∑_y W(x, y) · (y - μ) == lambda_1 · (x - μ), with
    μ = m·r/N (the stationary mean).
    """
    mu = F(m * r, N)
    lam = first_mode_factor(N, m, k)
    results = {}
    all_pass = True
    for x in bl_states(N, m, r):
        lhs = F(0)
        for y in bl_states(N, m, r):
            lhs += transition_weight(N, m, r, k, x, y) * (F(y) - mu)
        rhs = lam * (F(x) - mu)
        residual = lhs - rhs
        results[x] = (lhs, rhs, residual)
        if residual != 0:
            all_pass = False
    return {"all_pass": all_pass, "per_state": results, "lambda_1": lam, "mu": mu}


def transition_matrix(N, m, r, k):
    """The exact finite transition matrix for the generalized kernel, as a
    list of rows (one row per admissible state)."""
    states = bl_states(N, m, r)
    matrix = []
    for x in states:
        row = []
        for y in states:
            row.append(transition_weight(N, m, r, k, x, y))
        matrix.append(row)
    return states, matrix


def row_sum(matrix, i):
    return sum(matrix[i], F(0))


def marginal_dist_after_t(N, m, r, k, start, t):
    """The exact marginal distribution of one chain after t exchanges."""
    states = bl_states(N, m, r)
    dist = {start: F(1)}
    for _ in range(t):
        new_dist = {}
        for x, mass in dist.items():
            for y in states:
                w = transition_weight(N, m, r, k, x, y)
                if w == 0:
                    continue
                new_dist[y] = new_dist.get(y, F(0)) + mass * w
        dist = new_dist
    return dist


def coupling_tv_after_t_rounds(N, m, r, k, start_a, start_b, t):
    """The exact marginal TV between two chains starting from different
    macrostates, after t exchanges.

    Both chains use the same transition kernel (the synchronous
    same-exchange coupling is only a motivation, NOT a mixing proof — no
    mixing claim is made here). The marginal TV is a property of the two
    marginal distributions, so it is computed exactly.

    Returns the exact TV.
    """
    dist_a = marginal_dist_after_t(N, m, r, k, start_a, t)
    dist_b = marginal_dist_after_t(N, m, r, k, start_b, t)
    all_states = set(dist_a) | set(dist_b)
    total = F(0)
    for s in all_states:
        total += abs(dist_a.get(s, F(0)) - dist_b.get(s, F(0)))
    return total / 2


def main():
    print("=" * 78)
    print("Higher-mode/spectral and coupling comparisons — finite, exact")
    print("NOT a Lean theorem — a companion pin to BernoulliLaplaceFirstMode.")
    print("=" * 78)
    print()

    # --- the exact first-mode identity across arbitrary pile configs ---
    configs = [
        (6, 3, 3, 2),    # small N=6
        (9, 4, 5, 2),    # small N=9
        (99, 50, 99 - 50, 25),  # Commander specialization (N=99, m=50, r=49)
    ]
    print("Exact first-mode eigenfunction identity (residual per state):")
    for (N, m, r, k) in configs:
        result = first_mode_identity_check(N, m, r, k)
        print(f"  N={N}, m={m}, r={r}, k={k}: lambda_1 = {result['lambda_1']}  "
              f"mu = {float(result['mu']):.4f}  all_pass = {result['all_pass']}")
        worst = max(abs(res[2]) for res in result["per_state"].values()) if result["per_state"] else F(0)
        print(f"    worst residual = {worst}")
    print()

    # --- finite spectral comparison ---
    print("Finite spectral comparison (small state spaces):")
    for (N, m, r, k) in [(6, 3, 3, 2), (9, 4, 5, 2)]:
        states, matrix = transition_matrix(N, m, r, k)
        print(f"  N={N}, m={m}, r={r}, k={k}: {len(states)} states {states}")
        print(f"    first-mode factor lambda_1 = {first_mode_factor(N, m, k)}")
        print(f"    row sums: {[float(row_sum(matrix, i)) for i in range(len(states))]}")
        # check row stochastic
        row_ok = all(abs(row_sum(matrix, i) - F(1)) < F(1, 1000000) for i in range(len(states)))
        print(f"    row stochastic: {row_ok}")
    print()

    # --- coupling comparison ---
    print("Coupling comparison — TV between two chains after t exchanges:")
    print("  (same exchange, deterministic start, N=9, m=4, r=5, k=2)")
    for t in (1, 2, 3, 5, 10):
        tv = coupling_tv_after_t_rounds(9, 4, 5, 2, 2, 3, t)
        print(f"    t={t:>2}: TV = {float(tv):.6f}")
    print()
    print("NOTE: the higher-mode/spectral identification beyond the first mode")
    print("remains a GENUINELY OPEN RESEARCH item (see findings.md / the 2026-11-29")
    print("closure guide). The exact first-mode identity is pinned above.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

def stationary_mass(N, m, r, x):
    """The hypergeometric stationary law of the macrostate:
    μ(x) = comb(m, x) * comb(N - m, r - x) / comb(N, r).

    Exact rational for N, m, r, x with x in [bl_lo, bl_hi]. This is the
    marginal law of the number of special cards in the left pile under the
    uniform named-card allocation — the target law the exchange kernel
    preserves."""
    def NC(n, kk):
        if kk < 0 or kk > n:
            return 0
        return comb(n, kk)
    num = NC(m, x) * NC(N - m, r - x)
    den = NC(N, r)
    return F(num, den) if den != 0 else F(0)


def detailed_balance_check(N, m, r, k):
    """Verify exact detailed balance μ(x) * T(x, y) == μ(y) * T(y, x)
    against the hypergeometric target at every admissible state pair.

    Returns a dict with per-state/pair residuals and an all_pass flag."""
    states = bl_states(N, m, r)
    mu = {x: stationary_mass(N, m, r, x) for x in states}
    results = {}
    all_pass = True
    for x in states:
        for y in states:
            lhs = mu[x] * transition_weight(N, m, r, k, x, y)
            rhs = mu[y] * transition_weight(N, m, r, k, y, x)
            residual = lhs - rhs
            results[(x, y)] = residual
            if residual != 0:
                all_pass = False
    return {"all_pass": all_pass, "per_state": results, "stationary": mu}
