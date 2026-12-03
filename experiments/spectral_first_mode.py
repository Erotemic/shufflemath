#!/usr/bin/env python3
"""First-mode lower bounds for arbitrary pile configs — exact rational pin.

Task 6.1 — G9 spectral / first-mode / lower-bound diagnostics.

The exchange kernel is affine on the macrostate: `E[y | x] = x - a*mean + b*mean`
with the first-mode (first centered linear mode) eigenvalue

    lambda_1(N, m, k) = 1 - N*k / (m*(N - m))

(the exact factorization is proved in
`Shufflemath/BernoulliLaplaceFirstMode.lean`; the Python pin here matches the
Lean closed form). This module:

  1. recomputes lambda_1 exactly for arbitrary (N, m, k) — not just the
     Commander split;
  2. tabulates the absolute value |lambda_1| over exchange counts 1..49
     (the range the Lean minimization theorem covers) — a per-exchange
     lower-bound view;
  3. finds the minimizing exchange count k for arbitrary pile configs
     (N, m) — generalizing the Commander-specialized result
     (`k=25` minimizes |lambda_1| in [1, 49]);
  4. derives the exact worst-case lower bound on the macrostate TV —
     the first-mode component of the error — for the minimizing k.

Everything is exact rational arithmetic. NOT a Lean theorem — a companion pin.
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def first_mode_factor(N, m, k):
    """Exact first-mode factor λ_1 = 1 - N*k / (m*(N-m)) — the eigenvalue of the
    first centered linear mode (exact rational)."""
    return F(1) - F(N * k, m * (N - m))


def first_mode_abs_per_exchange(N, m, exchanges=range(1, 50)):
    """The absolute first-mode factor over a range of exchange counts.

    Returns {k: (lambda_1, |lambda_1|)} for each exchange count k in
    ``exchanges``.
    """
    return {k: (first_mode_factor(N, m, k), abs(first_mode_factor(N, m, k)))
            for k in exchanges if 1 <= k <= m}


def minimizing_k(N, m, exchanges=range(1, 50)):
    """The exchange count k that minimizes |lambda_1| — the first-mode
    lower-bound minimizer. Returns the (k, |lambda_1|) pair.

    Exact: we tabulate over the legal range 1..min(m, N-m) and pick the
    minimum. If multiple k tie, the lower k wins (a monotone tiebreak).
    """
    legal = [k for k in exchanges if 1 <= k <= min(m, N - m)]
    best = None
    best_abs = None
    for k in legal:
        lam = first_mode_factor(N, m, k)
        a = abs(lam)
        if best_abs is None or a < best_abs:
            best = k
            best_abs = a
    return best, best_abs


def worst_case_lower_bound(N, m, k_min, t):
    """The exact worst-case first-mode lower bound on the macrostate TV —
    |lambda_1|^t × (mass of the initial first-mode component).

    The first-mode contraction factor is lambda_1; after t rounds the
    first-mode component of the error contracts by |lambda_1|^t. The
    initial first-mode component of a point-mass start is the maximal
    centered linear deviation — bounded by 1 (the TV is bounded by 1), so
    the conservative lower bound on TV is |lambda_1|^t.

    Returns the exact lower bound.
    """
    lam = first_mode_factor(N, m, k_min)
    return abs(lam) ** t


def commander_check():
    """Recompute the Commander-specialized first-mode factors (N=99, m=50):
    k=24, 25, 26 — must match the findings.md pin."""
    checks = {}
    for k in (24, 25, 26):
        checks[k] = first_mode_factor(99, 50, k)
    return checks


def main():
    print("=" * 78)
    print("First-mode lower bounds — arbitrary pile configs (exact rational)")
    print("NOT a Lean theorem — a companion pin to")
    print("Shufflemath/BernoulliLaplaceFirstMode.lean")
    print("=" * 78)
    print()

    # --- Commander check (the Lean theorem's specialization) ---
    print("Commander specialization (N=99, m=50) — the Lean theorem's pin:")
    commander = commander_check()
    for k, lam in commander.items():
        print(f"  k={k}: lambda_1 = {lam}  (~= {float(lam):.7f})")
    print()

    # --- arbitrary pile configs ---
    configs = [
        (99, 50),    # the Commander split
        (100, 50),   # round 100-card even split
        (99, 40),    # asymmetric split
        (64, 32),    # 64-card half split
        (50, 25),    # 50-card half split
        (12, 6),     # small split
    ]
    print("Arbitrary pile configs — minimizing exchange count k:")
    print(f"{'N':>4} {'m':>3} {'k_min':>5} {'|lambda_1|':>14} {'lambda_1':>20}")
    for (N, m) in configs:
        k_min, best_abs = minimizing_k(N, m)
        lam = first_mode_factor(N, m, k_min)
        print(f"{N:>4} {m:>3} {k_min:>5} {float(best_abs):>14.8f} {str(lam):>20}")
    print()

    # --- lower bound table for the Commander split ---
    print("Commander lower bound (N=99, m=50, k=25) — |lambda_1|^t over t rounds:")
    print(f"{'t':>4} {'|lambda_1|^t':>18}")
    lam = first_mode_factor(99, 50, 25)
    for t in (1, 2, 3, 5, 10, 20):
        print(f"{t:>4} {float(abs(lam) ** t):>18.10f}")
    print()

    # --- worst-case lower bound via the per-exchange factor ---
    print("Per-exchange factor table (N=99, m=50, exchanges 1..49, every 5th):")
    per_ex = first_mode_abs_per_exchange(99, 50, range(1, 50))
    print(f"{'k':>4} {'lambda_1':>22} {'|lambda_1|':>14}")
    for k in (1, 5, 10, 15, 20, 24, 25, 26, 30, 40, 49):
        lam, ab = per_ex[k]
        print(f"{k:>4} {str(lam):>22} {float(ab):>14.8f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
