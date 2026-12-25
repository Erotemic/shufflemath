"""Riffles that sometimes fail: a pass does nothing with probability ``fault``.

It takes its time all the same.  ``r`` passes over a pile are then the average, over the
binomial number k of passes that work, of k ideal ones; everything here averages ideal
laws.  Lean semantics and the one-pile theorems: ``Shufflemath/HumanTime/Faulty.lean``.
With ``fault = 0`` every function gives the ideal value.

If failures are noticed and repeated, nothing here is needed: the ideal plan is run, and
a pass costs ``1 / (1 - fault)`` times as much on average.
"""
from __future__ import annotations

import math
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
from typing import Optional, Tuple

from ..literature_model_checks import likelihoods


@lru_cache(maxsize=None)
def working(r: int, fault: F, least: int = 0) -> Tuple[F, Tuple[Tuple[int, F], ...]]:
    """(P(k < least), law of k given k >= least) for the passes k of r that work."""
    if not fault:
        return F(0), ((r, F(1)),)
    law = [comb(r, k) * (1 - fault) ** k * fault ** (r - k) for k in range(r + 1)]
    missed = sum(law[:least], F(0))
    return missed, tuple((k, law[k] / (1 - missed)) for k in range(least, r + 1))


@lru_cache(maxsize=None)
def average_likelihoods(s: int, r: int, fault: F, least: int = 0):
    """As ``likelihoods``: (number of orders, likelihood ratio) by descents."""
    laws = [(w, likelihoods(s, k)) for k, w in working(r, fault, least)[1]]
    return tuple((laws[0][1][i][0], sum(w * law[i][1] for w, law in laws)) for i in range(s))


@lru_cache(maxsize=None)
def cutoff(s: int, r: int, fault: F) -> int:
    """How many working passes to count on.

    A few failures more are likely than chi^2 can bear: fault^r s! is huge.  So fewer working
    passes than this are charged with their probability instead.
    """
    def price(least):
        missed, _ = working(r, fault, least)
        chi2 = sum(c * (x - 1) ** 2 for c, x in average_likelihoods(s, r, fault, least))
        return missed + F(math.sqrt(chi2 / factorial(s))) / 2
    return min(range(r + 1), key=price) if fault else 0


@lru_cache(maxsize=None)
def pile_tv(s: int, r: int, fault: F = F(0), least: int = 0) -> F:
    """Exact TV of r passes over s cards from uniform, given ``least`` working ones."""
    return sum(c * abs(x - 1) for c, x in average_likelihoods(s, r, fault, least)) / (2 * factorial(s))


def fewest_passes(n: int, eps: F, fault: F, r_max: int = 400) -> Optional[Tuple[int, F]]:
    """Fewest passes over one pile with TV <= eps, and that TV."""
    return next(((r, tv) for r in range(r_max + 1) if (tv := pile_tv(n, r, fault)) <= eps), None)
