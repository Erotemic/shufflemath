"""Joint prefix and tagged position counts for forward GSR riffles.

See docs/planning/proof-strategies/2026-12-27-two-swap-floor.md.
NumPy is used only to store arrays of Python integers.
"""
from __future__ import annotations

from functools import lru_cache

import numpy as np

from .probability import choose, position_counts, prefix_hits, summation_weights


def _ranks(left, right, d, base):
    """Packed stable rank counts among all marks other than the pivot.

    The first left slots allow digits through d, the last right through
    d-1. A smaller digit precedes our slot, and so does an earlier tie.
    Coefficient j counts words giving the slot rank j, starting at zero.
    """
    sizes = [d+1]*left + [d]*right
    n = len(sizes)
    packed = [0]*n
    if d == 0 and right:
        return packed
    for x in range(d+1):
        suffix = [1]*(n+1)
        for i in reversed(range(n)):
            suffix[i] = (sizes[i] - x + x*base)*suffix[i+1]
        prefix = 1
        for i, size in enumerate(sizes):
            if x >= size:
                break
            packed[i] += prefix*suffix[i+1]
            prefix *= size - (x+1) + (x+1)*base
    return packed


@lru_cache(maxsize=4096)
def _locations(length, count):
    """At a slot i, how many subsets of given size have their j-th hit there?"""
    return [[choose(i, j)*choose(length-i-1, count-j-1) for j in range(count)]
            for i in range(length)]


def _marked(size, marked, take, passes):
    """Packed ranks of the marked inputs, indexed by hit count and output slot."""
    alphabet = 1 << passes
    weights = summation_weights(size, alphabet)
    bits = size*passes + 1
    base = 1 << bits
    out = [[0]*size for _ in range(take+1)]
    for left in range(marked):
        right = marked-1-left
        # The pivot is the last marked input. Its rank never varies.
        tables = []
        for d in range(len(weights)):
            ranks = _ranks(left, right, d, base)
            ranks.insert(left, (d+1)**left * d**right * base**(marked-1))
            tables.append(ranks)
        for before in range(size-marked+1):
            pivot = before + left
            after = size-marked-before
            factors = [w * (alphabet-d-1)**before * (alphabet-d)**after
                       for d, w in enumerate(weights)]
            values = [sum(v*f for v, f in zip(row, factors)) for row in zip(*tables)]
            if not any(values):
                continue
            for hits, dest in enumerate(out):
                if pivot < take:
                    segments = [(0, pivot, left), (pivot+1, take-pivot-1, hits-left-1),
                                (take, size-take, marked-hits)]
                else:
                    segments = [(0, take, hits), (take, pivot-take, left-hits),
                                (pivot+1, size-pivot-1, right)]
                ways = [choose(length, count) for _, length, count in segments]
                total = ways[0]*ways[1]*ways[2]
                if not total:
                    continue
                dest[pivot] += total*values[left]
                for (start, length, count), choices in zip(segments, ways):
                    if not count:
                        continue
                    preceding = (0 if start == 0 else
                                 left+1 if start == pivot+1 else hits)
                    ranks = values[preceding:preceding+count]
                    for i, counts in enumerate(_locations(length, count)):
                        dest[start+i] += (total//choices)*sum(v*c for v, c in zip(ranks, counts))
    mask = base-1
    return [[[v >> (j*bits) & mask for j in range(marked)]
             for v in row] for row in out]


@lru_cache(maxsize=16)
def prefix_position_counts(size, marked, take, passes):
    """Word counts by (prefix hits, output slot, input name) for one pile."""
    if size < 1:
        raise ValueError("need a nonempty pile")
    hits = prefix_hits(size, marked, take, passes)
    counts = np.empty((take+1, size, size), dtype=object)
    counts.fill(0)
    if marked in (0, size) or take in (0, size) or not passes:
        counts[min(marked, take)] = position_counts(size, passes)
    else:
        counts[:, :, :marked] = _marked(size, marked, take, passes)
        # Complement both prefixes and reverse the digits and order.
        other = _marked(size, size-marked, size-take, passes)
        for c, mass in enumerate(hits):
            if mass:
                counts[c, :, marked:] = np.array(other[size-marked-take+c], dtype=object)[::-1, ::-1]
    if (np.any(counts < 0) or not np.array_equal(counts.sum(axis=0), position_counts(size, passes))
            or any(list(row.sum(axis=0)) != [v]*size or list(row.sum(axis=1)) != [v]*size
                   for row, v in zip(counts, hits))):
        raise ArithmeticError("incorrect prefix or position marginal")
    counts.flags.writeable = False
    return counts
