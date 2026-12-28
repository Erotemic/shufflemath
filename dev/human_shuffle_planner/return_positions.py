"""Count returning cards and a named card's position jointly after two swaps.

All probabilities use integer numerators. See the two-swap proof note.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from math import comb, factorial

import numpy as np

from dev.human_shuffle_planner.middle_batches import return_counts
from experiments.human_shuffle.prefix_positions import prefix_position_counts
from experiments.human_shuffle.probability import choose, position_counts, prefix_hits


def _layer(sizes, batches):
    n = sum(sizes)
    out = np.zeros((n, n), dtype=object)
    offset = 0
    for size, r in zip(sizes, batches):
        sl = slice(offset, offset+size)
        out[sl, sl] = np.array(position_counts(size, r), dtype=object) << (
            sum(s*t for s, t in zip(sizes, batches))-size*r)
        offset += size
    return out


@lru_cache(maxsize=8)
def _middle(n, take, left, right):
    m = 2*take
    blocks = [prefix_position_counts(s, take, take, r) for s, r in ((m, left), (n-m, right))]
    other = [prefix_hits(s, take, take, r) for s, r in ((n-m, right), (m, left))]
    out = np.zeros((m+1, n, n), dtype=object)
    for sl, block, law in zip((slice(m), slice(m, n)), blocks, other):
        for i, weight in enumerate(law):
            if weight:
                out[i:i+take+1, sl, sl] += block*weight
    swap = np.r_[0:take, m:3*take, take:m, 3*take:n]
    return out[:, swap][:, :, swap]


def joint_positions(n, take, batches):
    """Return the integer tensor [returns, slot, name] and its denominator."""
    if not 0 < 3*take <= n or len(batches) != 6 or min(batches) < 0:
        raise ValueError("need two legal swaps and six nonnegative batch lengths")
    sizes = (2*take, n-2*take)
    first, last = _layer(sizes, batches[:2]), _layer(sizes, batches[4:])
    inner = _middle(n, take, *batches[2:4])
    result = np.zeros_like(inner)
    for c, v in enumerate(return_counts(n, take, *batches[2:4])):
        if v:
            result[c] = last @ inner[c] @ first
    return result, 1 << sum(s*r for s, r in zip(sizes*3, batches))


def adaptive_tv(n, take, batches):
    """After observing the return count, choose one slot or one name to inspect."""
    counts, total = joint_positions(n, take, batches)
    m = 2*take
    den = factorial(n)
    best = named = fixed = 0
    for c, block in enumerate(counts):
        if not block.any():
            continue
        mass = comb(m, c)*choose(n-m, m-c)*factorial(m)*factorial(n-m)
        fair = np.zeros_like(block)
        fair[:m, :m] = mass*c//(m*m)
        fair[:m, m:] = fair[m:, :m] = mass*(m-c)//(m*(n-m))
        fair[m:, m:] = mass*(n-2*m+c)//((n-m)**2)
        excess = np.maximum(0, block*den - fair*total)
        slot = max(excess.sum(axis=1))
        card = max(excess.sum(axis=0))
        fixed += slot
        named += card
        best += max(slot, card)
    return tuple(Fraction(v, den*total) for v in (fixed, named, best))


if __name__ == "__main__":
    for size in (99, 100):
        for steps in ((2, 2, 3, 3, 1, 2), (4, 4, 5, 5, 1, 1)):
            bounds = adaptive_tv(size, 25, steps)
            print(size, steps, "TV in millionths, slot, name, either",
                  [int(v*10**6) for v in bounds], flush=True)
