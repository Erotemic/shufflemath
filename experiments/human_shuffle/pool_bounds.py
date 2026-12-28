"""Ordered draws through a tree of shuffled packets, independent of prices.

Paper proof and exact arithmetic. See
docs/planning/proof-strategies/2026-12-27-recursive-pools.md.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import count
from math import comb, prod
from typing import Sequence, Tuple

from .probability import chi2_feasible, local_chi2, sqrt_upper


def split_mass(left: int, right: int, draws: int, j: int) -> F:
    """Probability that j of the draws come from the left pile."""
    return F(comb(left, j) * comb(right, draws - j), comb(left + right, draws))


def merge_seconds(a: int, b: int, u: int, v: int, left: Sequence[F], right: Sequence[F],
                  limit: int) -> Tuple[F, ...]:
    """Second moments of likelihood ratios for 0 through limit ordered draws.

    Populations a and b supply packets of sizes u and v. Each input row
    starts at moment 1 for no draws and covers the needed packet sizes.
    """
    if not (1 <= u <= a and 1 <= v <= b and 0 <= limit <= u + v):
        raise ValueError("invalid populations, packet sizes or draw limit")
    if len(left) <= min(u, limit) or len(right) <= min(v, limit):
        raise ValueError("missing input moments")
    return tuple(sum(split_mass(u, v, d, j)**2 / split_mass(a, b, d, j)
                     * left[j] * right[d-j]
                     for j in range(max(0, d-v), min(d, u)+1))
                 for d in range(limit+1))


def queried_pass_bound(levels: Sequence[Sequence[int]], draws: int, ideal: F, eps: F
                       ) -> Tuple[int, F]:
    """Charge at most one visited pile per draw per level.

    The next visited nodes can depend on all previously revealed shuffles.
    Use the largest possible product of local second moments per level.
    """
    if (draws < 1 or not 0 <= ideal < eps <= 1 or not levels or
            any(not row or min(row) < 1 for row in levels)):
        raise ValueError("need valid levels, positive draws and 0 <= ideal TV < epsilon <= 1")
    for r in count(1):
        noise = prod(1 + x for row in levels for x in
                     sorted((local_chi2(s, r) for s in row), reverse=True)[:draws]) - 1
        if chi2_feasible(noise, eps - ideal):
            return r, min(eps, ideal + sqrt_upper(noise) / 2)


def pocket_passes(n: int) -> int:
    """Fixed recipe with hands of 50, for seven draws at 1/10 or 25 at 1/3."""
    if n < 1:
        raise ValueError("need a nonempty deck")
    if n == 1:
        return 0
    levels = 1
    while n > 50:
        n = (n + 1) // 2
        levels += 1
    r, budget = 14, 8
    while levels > budget:
        r, budget = r + 1, budget * 4
    return r
