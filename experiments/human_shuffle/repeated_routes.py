"""Rational bounds for repeated fixed tables between perfectly shuffled piles.

The table may be asymmetric. Its row and column margins must agree.
See docs/planning/proof-strategies/2026-12-27-repeated-routes.md.
"""
from __future__ import annotations

from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial

from .observations import Table, table_probability
from .plancherel import ONE, h1_exact, h2_exact, h_exact, trace_upper, up


def _row_cap(n: int, piles: int, cap: int) -> F:
    """Dimension floor when the diagram fits in piles rows of length <= cap."""
    full, last = divmod(n, cap)
    return F(factorial(n) * factorial(piles - 1)**(full + 1),
             factorial(cap + piles - 1)**full * factorial(last + piles - 1))


@lru_cache(maxsize=128)
def _short_rows(n: int, piles: int) -> F:
    # At or below half the deck, use crude hooks up to 2n/5 and
    # the first-row product with mean leg length <= 2 above that.
    cap = 2 * n // 5
    return min(_row_cap(n, piles, cap), F(comb(n, cap), comb(n // 2 + 2, 2)))


def dimension_floor(n: int, piles: int, k: int) -> F:
    """Lower bound for f^lambda with at most piles rows and first row <= n-k."""
    if n < 4 or piles < 1 or not 1 <= k <= n // 2:
        raise ValueError("need at least four cards, positive pile count and 1 <= k <= n/2")
    # Longer than n/2, the mean leg length in row one is at most one.
    long = F(comb(n, k), n - k + 1)
    return max(_row_cap(n, piles, n-k), min(long, _short_rows(n, piles)))


@lru_cache(maxsize=32)
def _traces(table: Table):
    total = 1 / table_probability(table)
    sizes = tuple(map(sum, table))
    n, p = sum(sizes), len(sizes)
    if n < 4 or min(sizes) < 1 or sizes != tuple(map(sum, zip(*table))):
        raise ValueError("need at least four cards and matching positive margins")
    if all(m == table[0][0] for row in table for m in row):
        known = h_exact(p, table[0][0], table[0][0], min(10, n // 2))
    else:
        known = (F(1), h1_exact(sizes, table), h2_exact(sizes, table))
    # Degree-one and degree-two multiplicities are exact for j <= n-2.
    residual = tuple(t - 1 - j * known[1] - comb(j, 2) * known[2]
                     for j, t in enumerate(trace_upper(sizes, table, n - 2)))
    return n, total, known, residual


@lru_cache(maxsize=8192)
def _degree(table: Table, k: int) -> F:
    n, _, known, residual = _traces(table)
    if k < len(known):
        return known[k]
    # Every candidate is a bound. Sampling fewer traces at high degrees
    # avoids a quadratic number of large binomial coefficients.
    return min(residual[j] / comb(j, k) for j in range(k, n-k+1, max(1, k//4)))


@lru_cache(maxsize=128)
def repeated_chi2(table: Table, routes: int, *, higher_only: bool = False) -> F:
    """Upper bound on ideal chi-square for repeated routing from any starting deck.

    With higher_only, omit degrees 1 and 2 for callers treating them separately.
    Use only integer arithmetic and upward rounding in units of 2^-400.
    """
    if routes < 1:
        raise ValueError("need a positive number of routes")
    n, total, _, _ = _traces(table)
    if routes == 1 and not higher_only:
        return total - 1
    best, partial = up(total - 1), 0
    for k in range(3 if higher_only else 1, n // 2 + 1):
        dim = dimension_floor(n, len(table), k)
        # All remaining multiplicity spaces have H <= total / dim.
        if total < dim:
            tail = total * (total / dim)**(routes - 1)
            best = min(best, partial + up(tail))
        partial += up(comb(n, k) * _degree(table, k)**routes)
        if partial >= best:
            break
    return F(best, ONE)
