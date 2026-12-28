"""What a fixed script can achieve with very few physical cuts.

See docs/planning/proof-strategies/2026-12-27-cut-obstructions.md.
The count bounds allow arbitrary within-hand permutations. The endpoint
calculation additionally needs independent forward GSR riffles.
"""
from __future__ import annotations

from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, factorial, perm

from .probability import position_counts


def terminal_orders(n: int, cap: int, draws: int) -> int:
    """Largest possible number of ordered draws from known sets in hand-sized piles.

    Each pile of size s offers the successive factors s, s-1, ..., 1.
    Concentrate sizes at the cap, then take the largest draws factors.
    """
    if not 1 <= draws <= n or cap < 1:
        raise ValueError("need positive capacity and 1 <= draws <= deck size")
    cap = min(cap, n)
    full, rest = divmod(n, cap)
    if draws == n:
        return factorial(cap)**full * factorial(rest)
    orders = 1
    for j in range(cap, 0, -1):
        used = min(draws, full + int(j <= rest))
        orders *= j**used
        draws -= used
        if not draws:
            break
    return orders


def allocation_splits(n: int, cap: int, draws: int, target: int) -> int:
    """Least reverse splits whose allocation count can supply target orders."""
    if not 2 <= cap <= n or not 1 <= draws <= n or target < 0:
        raise ValueError("need 2 <= capacity <= deck size, valid draws and nonnegative target")
    choices = min(1 << draws, comb(cap, cap // 2))
    orders = terminal_orders(n, cap, draws)
    splits = 0
    while orders < target:
        orders *= choices
        splits += 1
    return splits


@lru_cache(maxsize=512)
def allocation_cuts(n: int, cap: int, draws: int, eps: F) -> int:
    """Necessary cuts for any fixed script, even with perfect mixers.

    Trace marked output places backwards. The initial packets cost cuts
    to form. Every subsequent split creates at most C(cap, floor(cap/2))
    possible allocations and adds at most one packet to a single path.
    """
    eps = F(eps)
    if not 1 <= draws <= n or cap < 1 or not 0 <= eps <= 1:
        raise ValueError("invalid deck size, draw count, capacity or TV threshold")
    if cap >= n or cap == 1 or eps >= 1 - F(1, n):
        return 0
    # All observed positions must be touched. At least lo cards must
    # have been touched or a uniform draw too often reaches outside.
    target = ceil((1 - eps) * perm(n, draws))
    lo, hi = draws, n
    while lo < hi:
        mid = (lo + hi) // 2
        if perm(mid, draws) < target:
            lo = mid + 1
        else:
            hi = mid
    # Either all cards are touched, or at least one more initial
    # packet holds untouched cards. Count backwards from the output.
    setup = min((n - 1) // cap, (lo + cap - 1) // cap)
    reach = (ceil((1 - eps) * n) - 1) // cap
    splits = allocation_splits(n, cap, draws, target)
    return setup + max(reach, splits)


def _count_floor(n: int, b: int, smallest: int, width: int) -> F:
    """Uniform probability outside any interval of the given width.

    Between b and n-b marked cards, between smallest and n-smallest
    distinguished places. Complement either set to halve each range.
    """
    if width >= min(b, smallest):
        return F(0)
    worst = F(0)
    for e in range(smallest, n // 2 + 1):
        den = comb(n, e)
        for k in range(b, n // 2 + 1):
            # Hypergeometric weights are unimodal. Grow an optimal window
            # from a mode, taking the larger neighbouring mass each time.
            left = right = (k + 1) * (e + 1) // (n + 2)
            lo = hi = weight = comb(k, left) * comb(n-k, e-left)
            for _ in range(width):
                prev = lo * left * (n-k-e+left) // ((k-left+1) * (e-left+1))
                nxt = hi * (k-right) * (e-right) // ((right+1) * (n-k-e+right+1))
                if prev > nxt:
                    left -= 1
                    lo = prev
                    weight += prev
                else:
                    right += 1
                    hi = nxt
                    weight += nxt
            worst = max(worst, F(weight, den))
    return 1 - worst


@lru_cache(maxsize=128)
def three_cut_tv_floor(n: int, cap: int) -> F:
    """A fixed count can vary by at most the spare room in two hands."""
    if n < 1 or cap < 1:
        raise ValueError("deck and hand sizes must be positive")
    b = min(n // 2, n-cap)
    if b <= 0:
        return F(0)
    return min(F(b, n), _count_floor(n, b, b, n-2*b))


@lru_cache(maxsize=128)
def four_cut_tv_floor(n: int, cap: int) -> F:
    """Lower bound on TV for any law of in-hand shuffles with at most four cuts.

    Enlarge a smaller hand to half the deck. Count how many cards of a
    fixed group can reach a fixed set of places, in either time direction.
    """
    if n < 1 or cap < 1:
        raise ValueError("deck and hand sizes must be positive")
    b = min(n // 2, n - cap)
    if b <= 0:
        return F(0)
    m, d, half = n-b, n-2*b, (b+1)//2
    if d >= half or 2*d >= b:
        return F(0)
    # With two groups on both ends and one intermediate join then split,
    # at least half the bypassed cards go directly between two groups.
    direct = F(sum(comb(m, j) * comb(b, m-j) for j in range(half)), comb(n, m))
    return min(F(b, n), direct, _count_floor(n, b, half, d), _count_floor(n, b, b, 2*d))


@lru_cache(maxsize=2048)
def _end_counts(size: int, passes: int, count: int, forward: bool):
    """Integer histogram from a uniformly selected end card or end place."""
    matrix = position_counts(size, passes)
    rows = matrix if forward else zip(*matrix)
    return tuple(sum(row[:count]) for row in rows)


def _endpoint_overlap(n: int, x: int, z: int, first: int, last: int, averaged: bool) -> F:
    """Overlap of two independent endpoint tests with uniform on the avoidance event."""
    s, t = n-x, n-z
    u, v = (x, z) if averaged else (1, 1)
    a = _end_counts(s, first, v, False)
    b = _end_counts(t, last, u, True)
    # Avoidance has probability C(s,z)/C(n,z). Conditional on it, the
    # two uniform observations are independent on s and t possibilities.
    num, den = comb(s, z), comb(n, z) * s * t
    units = (u * v) << (s * first + t * last)
    clip = num * units
    overlap = sum(min(i * j * den, clip) for i in a for j in b)
    return F(overlap, units * den)


@lru_cache(maxsize=128)
def two_cut_pass_floor(n: int, cap: int, passes: int) -> F:
    """TV floor for at most two cuts and at most this many independent GSR passes.

    If both hands overlap, track a card entering the last hand and a
    place leaving the first. Spending a pass outside the hands forces
    a shorter main budget, but then we average over the whole end packet.
    """
    if not 1 <= cap < n or passes < 0:
        raise ValueError("need a deck larger than the hand and a nonnegative budget")
    # Disjoint groups force a fixed proper subset into a fixed set of places.
    best = F(1, n)
    for x in range(n-cap, cap):
        for z in range(n-cap, n-x):
            if F(comb(n-x, z), comb(n, z)) <= best:
                break
            for averaged in (False, True):
                main = passes - int(averaged)
                for first in range(main + 1):
                    best = max(best, _endpoint_overlap(n, x, z, first, main-first, averaged))
    return 1 - best
