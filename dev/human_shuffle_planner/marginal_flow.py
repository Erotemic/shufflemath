"""Which TV lower bounds follow from two separate marginal laws?

Combine the number of cards returning to pile A with positions of
specified names. Only the lower endpoint bounds the physical script.
The upper endpoint is an obstruction to proofs using these data alone.
See docs/planning/proof-strategies/2026-12-27-two-swap-floor.md.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product
from math import ceil, floor, perm
from operator import index

import numpy as np

from dev.human_shuffle_planner.middle_batches import return_counts
from dev.human_shuffle_planner.triple_positions import MASS, TripleRows
from dev.human_shuffle_planner.two_swap_floor import TwoSwapRows
from experiments.human_shuffle.probability import choose


def position_groups(n, cut, names, lower, scale, bins):
    """Group distinct tuples by side of the cut and lower likelihood.

    Yield multiplicity, minimum lower mass, total lower mass and
    the conditional return histogram under a uniform permutation.
    Histograms and masses are integer numerators.
    """
    n, cut, scale, bins = map(index, (n, cut, scale, bins))
    names = tuple(map(index, names))
    d = len(names)
    if not 1 <= d <= n or len(set(names)) != d or not 0 <= min(names) <= max(names) < n:
        raise ValueError("need distinct names in the deck")
    if not 0 < cut < n or lower.shape != (n,)*d or lower.dtype != np.int64:
        raise ValueError("need a cut and one axis of int64 masses per name")
    if not 1 <= scale <= 2**62 or not 1 <= bins <= 65536 or np.any(lower < 0):
        raise ValueError("invalid mass or likelihood scale")
    # Exclude repeated positions even when their masses are zero.
    valid = np.ones_like(lower, dtype=bool)
    for i in range(d):
        for j in range(i):
            np.moveaxis(valid, (i, j), (0, 1))[np.diag_indices(n)] = False
    if lower[~valid].any() or sum(map(int, lower.flat)) > scale:
        raise ValueError("mass on coincident positions or excess total mass")
    step = 1 + (scale-1)//(perm(n, d)*bins)
    remaining = cut - sum(card < cut for card in names)
    sides = slice(cut), slice(cut, n)
    for pattern in product((0, 1), repeat=d):
        block = tuple(sides[p] for p in pattern)
        values = lower[block][valid[block]]
        if not values.size:
            continue
        # Choose the remaining original A names' slots from the unused slots.
        hits = sum(card < cut and p == 0 for card, p in zip(names, pattern))
        free = cut - pattern.count(0)
        counts = tuple(choose(free, c-hits)*choose(n-d-free, remaining-c+hits)
                       for c in range(cut+1))
        order = np.sort(values)
        labels = np.minimum(order//step, bins)
        ends = np.flatnonzero(np.diff(labels)) + 1
        for group in np.split(order, ends):
            yield len(group), int(group[0]), int(group.sum()), counts


def _overlap(rows, cells, columns):
    """Propose flow and cut. Check the common mass by integer inequalities."""
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import breadth_first_order, maximum_flow

    m, n = cells.shape
    mid = m + 1
    size = m + n + 2
    i, j = np.nonzero(cells)
    x = np.r_[np.zeros(m, dtype=int), i+1, np.arange(n)+mid]
    y = np.r_[np.arange(m)+1, j+mid, np.full(n, size-1)]
    graph = csr_matrix((np.r_[rows, cells[i, j], columns], (x, y)), shape=(size, size))
    flow = maximum_flow(graph, 0, size-1).flow
    kept = flow[1:mid, mid:-1].toarray().astype(np.int64)
    if (np.any(kept < 0) or np.any(kept > cells) or
            np.any(kept.sum(axis=1) > rows) or np.any(kept.sum(axis=0) > columns)):
        raise ArithmeticError("invalid common mass")
    # Any subset of rows gives a valid lower bound. A residual cut
    # is useful when it identifies a large deficit.
    residual = graph - flow
    residual.eliminate_zeros()
    reach = breadth_first_order(residual, 0, return_predecessors=False)
    return int(kept.sum()), {int(v)-1 for v in reach if 1 <= v <= m}


def marginal_interval(counts, groups, scale):
    """Bracket the least TV of any deck law matching both exact marginals.

    A group contains equally likely uniform outcomes with the same
    conditional histogram. Each outcome has at least the minimum given
    mass. The totals may be tighter lower estimates. All probabilities
    in the second marginal have common denominator scale.
    """
    counts = tuple(map(index, counts))
    scale = index(scale)
    groups = [(index(k), index(low), index(mass), tuple(map(index, hist)))
              for k, low, mass, hist in groups]
    if not counts or min(counts) < 0 or sum(counts) <= 0 or not groups or scale < 1:
        raise ValueError("need two nonempty marginals")
    m, n = len(counts), len(groups)
    total = sum(counts)
    outcomes = sum(g[0] for g in groups)
    if any(k <= 0 or low < 0 or k*low > mass or len(hist) != m or min(hist) < 0 or
           not sum(hist) for k, low, mass, hist in groups) or sum(g[2] for g in groups) > scale:
        raise ValueError("invalid group counts")
    # Ignore rows in which some outcome is impossible. Preserve the
    # actual joint law there, charging its mass for any column excess.
    safe = [all(hist[i] for _, _, _, hist in groups) for i in range(m)]
    tail = sum(x for x, ok in zip(counts, safe) if not ok)
    unit = 1 << 30
    rows = np.array([unit*x//total if ok else 0 for x, ok in zip(counts, safe)], dtype=np.int64)
    columns = np.empty(n, dtype=np.int64)
    cells = np.empty((m, n), dtype=np.int64)
    for j, (k, low, _, hist) in enumerate(groups):
        columns[j] = unit*k*low//scale
        denom = outcomes*sum(hist)
        cells[:, j] = [unit*k*v//denom for v in hist]
    kept, selected = _overlap(rows, cells, columns)
    upper = min(Fraction(1), 1 - Fraction(kept, unit) + Fraction(tail, total))

    def lower(chosen):
        # Test the intersection of chosen rows with those columns
        # whose available mass exceeds their uniform mass on these rows.
        result = Fraction(sum(counts[i] for i in chosen), total) - 1
        for k, _, mass, hist in groups:
            fair = Fraction(k*sum(hist[i] for i in chosen), outcomes*sum(hist))
            result += max(0, Fraction(mass, scale) - fair)
        return result

    return max(Fraction(0), lower(selected), lower(range(m))), upper


def count_and_triple(n, take, batches, names, bins=1024):
    """Use the exact return law and lower masses for one ordered triple."""
    model = TwoSwapRows(n, take, max(batches))
    row = TripleRows(model).row(batches, names)
    groups = position_groups(n, model.cut, names, row, MASS, bins)
    return marginal_interval(return_counts(n, take, *batches[2:4]), groups, MASS)


if __name__ == "__main__":
    for size in (99, 100):
        for passes, target in [((2, 2, 3, 3, 1, 2), 3), ((4, 4, 5, 5, 1, 1), 10)]:
            lo, hi = count_and_triple(size, 25, passes, (0, 49, size-1))
            print(size, passes, "least TV in millionths", floor(lo*10**6), ceil(hi*10**6), flush=True)
            if not 0 <= lo <= hi < Fraction(1, target):
                raise ArithmeticError("failed to certify a limit of the marginal test")
