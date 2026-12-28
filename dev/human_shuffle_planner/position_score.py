"""Lower bounds on full-deck TV from integer scores for colours at positions.

See docs/planning/proof-strategies/2026-12-27-two-swap-floor.md.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product
from math import comb, prod
from operator import index

import numpy as np

from dev.human_shuffle_planner.two_swap_floor import UNIT, PairRows, TwoSwapRows


def uniform_scores(sizes, weights):
    """Histogram of S = sum_i weights[i, colour at i] at uniformity.

    Multiply one polynomial per position. A state records how often each
    colour except the most frequent one has been used. Pack the score
    polynomial in base 2**bits. Any partial word with admissible counts
    extends injectively to a full word, so coefficients cannot carry.
    """
    sizes = tuple(map(index, sizes))
    n, k = sum(sizes), len(sizes)
    if not k or min(sizes) < 1 or np.shape(weights) != (n, k):
        raise ValueError("need a positive size per colour and a score per position and colour")
    order = sorted(range(k), key=sizes.__getitem__)
    limits = tuple(sizes[j] for j in order)
    words, left = 1, n
    for size in limits:
        words *= comb(left, size)
        left -= size
    bits = words.bit_length()
    rows = [tuple(index(row[j]) for j in order) for row in weights]
    offset = sum(min(row) for row in rows)
    # Deal with narrow ranges first to keep the intermediate integers small.
    rows.sort(key=lambda row: max(row) - min(row))
    strides = [prod(v+1 for v in limits[:j]) for j in range(k)]
    layers = [[] for _ in range(n+1)]
    for counts in product(*(range(v+1) for v in limits[:-1])):
        pos = sum(a*b for a, b in zip(counts, strides))
        parents = [(j, pos-strides[j]) for j, a in enumerate(counts) if a]
        layers[sum(counts)].append((pos, parents))
    dp = [0] * strides[-1]
    dp[0] = 1
    for i, row in enumerate(rows, start=1):
        shifts = [(value-min(row))*bits for value in row]
        # Descend so that each parent still represents i-1 positions.
        for used in range(min(i, n-limits[-1]), max(0, i-limits[-1])-1, -1):
            for pos, parents in layers[used]:
                value = dp[pos] << shifts[-1] if used < i else 0
                for j, prev in parents:
                    value += dp[prev] << shifts[j]
                dp[pos] = value
    packed, mask = dp[-1], (1 << bits)-1
    counts = {}
    while packed:
        if packed & mask:
            counts[offset] = packed & mask
        packed >>= bits
        offset += 1
    if sum(counts.values()) != words:
        raise ArithmeticError("lost uniform colourings")
    return counts


def colour_pairs(pairs, batches, groups):
    """Lower joint masses indexed by (place, colour, place, colour)."""
    n, k = pairs.model.n, len(groups)
    if sorted(i for group in groups for i in group) != list(range(n)) or not all(map(len, groups)):
        raise ValueError("need a partition of the deck")
    out = np.zeros((n, k, n, k), dtype=np.int64)
    single = pairs.model.rows(batches, range(n))
    for a, group in enumerate(groups):
        for b in range(a+1):
            row = pairs.event(batches, group, groups[b], reverse=True)
            if a == b:
                np.fill_diagonal(row, single[:, group].sum(axis=1))
            out[:, a, :, b] = row
            if a != b:
                out[:, b, :, a] = row.T
    return out


def square_upper(masses, weights, center):
    """Upper bound on E[(S-center)**2] from lower joint masses."""
    n, k = weights.shape
    if masses.shape != (n, k, n, k) or weights.dtype != np.int64 or masses.dtype != np.int64:
        raise ValueError("need int64 weights and colour masses of matching shape")
    if n > 124 or not 0 < k <= n or np.any(masses < 0) or np.any(masses > UNIT):
        raise ValueError("invalid deck or masses")
    q, r = divmod(index(center), n)
    if abs(q) > 512 or np.any(weights < -512) or np.any(weights > 512):
        raise ValueError("scores too large")
    w = weights - q
    w[:r] -= 1
    if np.max(np.abs(w)) > 512:
        raise ValueError("centred scores too large")
    # Each missing bit of probability costs at most max|w_i| max|w_j|.
    # Even the absolute sum fits in 124**2 * 512**2 * UNIT < 2**63.
    missing = UNIT - masses.sum(axis=(1, 3))
    if np.any(missing < 0):
        raise ArithmeticError("excess joint mass")
    bound = np.max(np.abs(w), axis=1)
    kept = w.ravel() @ masses.reshape(n*k, n*k) @ w.ravel()
    return Fraction(int(kept + bound @ missing @ bound), UNIT)


def score_bound(masses, sizes, weights, center, radius):
    """Test max(0, 1-((S-center)/radius)**2) against uniform."""
    center, radius = index(center), index(radius)
    if radius <= 0:
        raise ValueError("need a positive radius")
    square = square_upper(masses, weights, center)
    fair = uniform_scores(sizes, weights)
    area = sum(num*min(radius**2, (value-center)**2) for value, num in fair.items())
    return (Fraction(area, sum(fair.values())) - square) / radius**2


def propose_groups(model, batches, k):
    """Group names with similar position profiles. Only a search heuristic."""
    rows = model.rows(batches, range(model.n)).T / UNIT - 1/model.n
    centers = [rows[np.argmax((rows**2).sum(axis=1))]]

    def distances():
        return np.stack([((rows-c)**2).sum(axis=1) for c in centers])

    for _ in range(k-1):
        centers.append(rows[np.argmax(distances().min(axis=0))])
    for _ in range(10):
        labels = distances().argmin(axis=0)
        groups = [np.flatnonzero(labels == j) for j in range(k)]
        if any(not len(group) for group in groups):
            raise ValueError("too many colours for the position profiles")
        centers = [rows[group].mean(axis=0) for group in groups]
    return groups


def propose_score(masses, sizes, scale=20):
    """Use a regularized covariance matrix for a proposal, never for a bound."""
    n, k = sum(sizes), len(sizes)
    p = np.diag(masses.reshape(n*k, n*k)) / UNIT
    q = np.array(sizes) / n
    cov = masses.reshape(n*k, n*k)/UNIT - np.outer(p, p)
    fair = np.kron((np.eye(n)*n-1)/(n-1), np.diag(q)-np.outer(q, q))
    diff = p - np.tile(q, n)
    w = np.linalg.solve(cov + .35*fair + .0001*np.eye(n*k), diff)
    w = w.reshape(n, k)
    w -= w.mean(axis=0)
    w -= (w @ q)[:, None]
    w *= scale/np.sqrt(w.ravel() @ fair @ w.ravel())
    weights = np.rint(w).astype(np.int64)
    center = round((weights @ q).sum() + scale*2.2)
    return weights, center


def witness(pairs, batches, k, radius, *, scale=20):
    """Choose an integer test, then check it with integer arithmetic."""
    groups = propose_groups(pairs.model, batches, k)
    sizes = list(map(len, groups))
    masses = colour_pairs(pairs, batches, groups)
    weights, center = propose_score(masses, sizes, scale)
    return score_bound(masses, sizes, weights, center, radius)


def exclude_twelve(n):
    """Check all 6,188 allocations at 1/3. Fail on any survivor."""
    from dev.human_shuffle_planner.middle_batches import remaining_allocations

    target = Fraction(1, 3)
    pairs, counts, remaining = remaining_allocations(n, 12, target)
    weakest = Fraction(1)
    for batches in remaining:
        k = 6 if batches == (2, 2, 3, 3, 1, 1) else 5
        bound = witness(pairs, batches, k, 52)
        if bound <= target:
            raise ArithmeticError(f"cannot exclude {batches} at {target}")
        weakest = min(weakest, bound)
    return [*counts, len(remaining)], weakest


if __name__ == "__main__":
    for n in (99, 100):
        counts, weakest = exclude_twelve(n)
        print(n, "exclusions by count, singles, pairs, scores", counts,
              "weakest score in millionths", int(10**6*weakest), flush=True)
        obstacle = witness(PairRows(TwoSwapRows(n, 25, 5)), (2, 2, 5, 5, 2, 3), 5, 68)
        if obstacle <= Fraction(1, 10):
            raise ArithmeticError("19-pass example survived")
        print(n, "2/2, 5/5, 2/3 in millionths", int(10**6*obstacle), flush=True)
