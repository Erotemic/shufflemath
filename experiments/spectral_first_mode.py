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


def _validate_int(value, name):
    """Validate that ``value`` is an exact integer count.

    Accepts ``int``, integer-valued ``Fraction`` (denominator 1), and
    finite integer-valued ``float``.  Rejects fractional values (no
    ``int(0.5)``-style truncation), non-finite floats, and everything
    else with ``ValueError``.  Returns the exact integer.
    """
    if isinstance(value, bool):
        raise ValueError(f"{name}={value!r} must be an integer count")
    if isinstance(value, int):
        return value
    if isinstance(value, F):
        if value.denominator != 1:
            raise ValueError(f"{name}={value!r} must be an integer count")
        return value.numerator
    if isinstance(value, float):
        if value != value or value in (float("inf"), float("-inf")):
            raise ValueError(f"{name}={value!r} must be a finite integer count")
        if not value.is_integer():
            raise ValueError(f"{name}={value!r} must be an integer count")
        return int(value)
    raise ValueError(f"{name}={value!r} must be an integer count")


def _validate_pile_config(N, m):
    """Both piles non-empty: 1 <= m <= N-1 (so N >= 2), integer counts."""
    N = _validate_int(N, "N")
    m = _validate_int(m, "m")
    if N < 2 or not (1 <= m <= N - 1):
        raise ValueError(
            f"pile config (N={N}, m={m}) requires 1 <= m <= N-1 "
            f"(both piles non-empty)")
    return N, m


def _validate_exchange_count(N, m, k):
    """Integer exchange count in the admissible range 0..min(m, N-m).

    The k=0 identity (no exchange, factor 1) is mathematically legitimate
    for the direct factor API; positive-k wrappers may retain their own
    narrower documented domain.
    """
    k = _validate_int(k, "k")
    if not (0 <= k <= min(m, N - m)):
        raise ValueError(
            f"exchange count k={k} outside the admissible range "
            f"0..{min(m, N - m)} for piles (N={N}, m={m})")
    return k


def first_mode_factor(N, m, k):
    """Exact first-mode factor λ_1 = 1 - N*k / (m*(N-m)) — the eigenvalue of the
    first centered linear mode (exact rational).

    Validates the discrete domain: integer pile counts with both piles
    non-empty, and an integer exchange count `0 <= k <= min(m, N-m)`.
    Impossible or fractional/negative k raises ``ValueError``; the legal
    zero-exchange identity factor 1 is preserved.
    """
    N, m = _validate_pile_config(N, m)
    k = _validate_exchange_count(N, m, k)
    return F(1) - F(N * k, m * (N - m))


def first_mode_abs_per_exchange(N, m, exchanges=range(1, 50)):
    """The absolute first-mode factor over a range of exchange counts.

    Returns {k: (lambda_1, |lambda_1|)} for each exchange count k in
    ``exchanges``.  Only the admissible exchange range `1 <= k <= min(m, N-m)`
    is tabulated (consistent with `minimizing_k`): exchanging k cards
    simultaneously requires k cards in EACH pile.
    """
    _validate_pile_config(N, m)
    return {k: (first_mode_factor(N, m, k), abs(first_mode_factor(N, m, k)))
            for k in exchanges if 1 <= k <= min(m, N - m)}


def minimizing_k(N, m, exchanges=range(1, 50)):
    """The exchange count k that minimizes |lambda_1| — the first-mode
    lower-bound minimizer. Returns the (k, |lambda_1|) pair.

    Exact: we tabulate over the legal range 1..min(m, N-m) and pick the
    minimum. If multiple k tie, the lower k wins — the tiebreak compares
    ``(abs(lambda), k)``, so the result is independent of the input order.
    """
    _validate_pile_config(N, m)
    legal = [k for k in exchanges if 1 <= k <= min(m, N - m)]
    best = None
    best_key = None
    for k in legal:
        lam = first_mode_factor(N, m, k)
        key = (abs(lam), k)
        if best_key is None or key < best_key:
            best = k
            best_key = key
    return best, (best_key[0] if best_key is not None else None)


def worst_case_lower_bound(N, m, k, t, r=None):
    """The exact worst-case first-mode lower bound on the macrostate TV.

    For original-owner colors (`r = m`, the default) the macrostate is the
    original-owner count `x` in the left pile, ranging over
    `a = max(0, m + r - N) .. b = min(m, r)`.  With the centered linear mode
    `f(x) = x - m*r/N`, the stationary mean of `f` is zero, and the
    expectation inequality `|E_mu f - E_pi f| <= (b - a) * TV(mu, pi)` gives,
    for a start `x` and the first-mode contraction identity
    `E[K^t(x)] f = lambda_1^t * f(x)`:

        TV(K^t(x, .), pi) >= |lambda_1|^t * |x - m*r/N| / (b - a).

    The worst-start bound maximizes the numerator over the legal endpoints
    `x = a, b` (the numerator is convex in `x`).  If `a = b` the macrostate
    is trivial and the bound is 0.  `k` is checked against the admissible
    range of both piles (`1 <= k <= min(m, N - m)`).

    This is a lower bound on TV only: the first eigenmode does not control
    the upper bound, and `lambda_1 = 0` does not imply one-step mixing.

    Returns the exact rational lower bound.
    """
    if r is None:
        r = m
    N, m = _validate_pile_config(N, m)
    r = _validate_int(r, "r")
    if not (0 <= r <= N):
        raise ValueError(f"marked count r={r} outside 0..{N} for N={N}")
    k = _validate_int(k, "k")
    if not (1 <= k <= min(m, N - m)):
        raise ValueError(
            f"exchange count k={k} outside the admissible range "
            f"1..{min(m, N - m)} for piles (N={N}, m={m}, r={r})")
    t = _validate_int(t, "t")
    if t < 0:
        raise ValueError(f"round count t={t} must be nonnegative")
    lam = first_mode_factor(N, m, k)
    a = max(0, m + r - N)
    b = min(m, r)
    if a >= b:
        return F(0)
    mean = F(m * r, N)
    worst_deviation = max(abs(a - mean), abs(b - mean))
    return abs(lam) ** t * worst_deviation / (b - a)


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

    # --- first-mode eigenvalue power (NOT a TV bound by itself) ---
    print("First-mode eigenvalue power (N=99, m=50, k=25): |lambda_1|^t")
    print("The bare eigenvalue power is NOT a TV lower bound; the TV bound")
    print("requires endpoint normalization (worst_case_lower_bound below).")
    print(f"{'t':>4} {'|lambda_1|^t':>18}")
    lam = first_mode_factor(99, 50, 25)
    for t in (1, 2, 3, 5, 10, 20):
        print(f"{t:>4} {float(abs(lam) ** t):>18.10f}")
    print()

    # --- worst-case TV lower bound with endpoint normalization ---
    print("Worst-case TV lower bound (N=99, m=50, r=m=50, k=25):")
    print(f"{'t':>4} {'TV lower bound':>18}")
    for t in (1, 2, 3, 5, 10, 20):
        b = worst_case_lower_bound(99, 50, 25, t)
        print(f"{t:>4} {float(b):>18.10f}")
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
