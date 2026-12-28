"""Exact GSR moments after a cut, using runs of packet labels.

See docs/planning/proof-strategies/2026-12-27-packet-moments.md.
No assumptions about prices, subsequent exchanges or deck size.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from math import comb, factorial
from typing import Tuple

from .probability import eulerian, gsr_weights


@lru_cache(maxsize=128)
def _runs(n: int, bits: int, shared: bool = False) -> Tuple[Tuple[int, ...], ...]:
    """Count pairs of internal orders for each number of runs of one color.

    Entry [h][i] is a polynomial in the second descent count evaluated
    at 2**bits. The h runs have total length n and the first order has
    i descents inside them. All run lengths are positive.
    """
    if not n:
        return ((1,),)
    rows = [[]] + [[0] * (n-h+1) for h in range(1, n+1)]
    for length in range(1, n+1):
        # When the packet is ordered the two positions and internal
        # permutations coincide. Its descent count enters both degrees.
        e = eulerian(length)
        column = comb(n, length)
        if not shared:
            column *= column * sum(x << (bits*j) for j, x in enumerate(e))
        for h, smaller in enumerate(_runs(n-length, bits, shared)):
            for i, count in enumerate(smaller):
                weighted = count * column
                for j, x in enumerate(e):
                    rows[h+1][i+j] += (weighted * x) << (bits*j if shared else 0)
    return tuple(map(tuple, rows))


@lru_cache(maxsize=64)
def packet_pair_counts(size: int, take: int, *, ordered=False) -> Tuple[Tuple[int, ...], ...]:
    """Pairs sharing the top set or ordered prefix, by inverse descents."""
    if not 0 <= take <= size or size < 1:
        raise ValueError("need a nonempty pile and a cut inside it")
    # Each coefficient counts at most 2**size words and size! choices
    # twice. Round the digit width up for cache sharing between sizes.
    bits = 1 << (size + 2 * factorial(size).bit_length()).bit_length()
    first, second = _runs(take, bits, ordered), _runs(size-take, bits)
    totals = [0] * size
    for h, left in enumerate(first):
        for k in range(max(0, h-1), min(h+2, len(second))):
            # Different run counts force the starting color. Equal counts
            # admit either start, with h or h-1 downward transitions.
            down = min(h, k)
            for i, x in enumerate(left):
                for j, y in enumerate(second[k]):
                    mass = x*y
                    totals[i+j+down] += mass << (bits*down)
                    if h == k:
                        totals[i+j+down-1] += mass << (bits*(down-1))
    mask = (1 << bits) - 1
    return tuple(tuple((row >> (bits*j)) & mask for j in range(size)) for row in totals)


@lru_cache(maxsize=512)
def packet_moment(size: int, take: int, passes: int, *, ordered=False) -> Fraction:
    """One plus chi-square of the top set or ordered prefix against uniform."""
    counts = packet_pair_counts(size, take, ordered=ordered)
    weights = [w for _, w in gsr_weights(size, passes)]
    same = sum(w * sum(c*v for c, v in zip(row, weights)) for row, w in zip(counts, weights))
    outcomes = comb(size, take) * (factorial(take) if ordered else 1)
    return Fraction(outcomes * same, 1 << (2*size*passes))
