"""Combine overlapping three-card observations into one bounded test.

Run with PYTHONPATH=. python3 dev/human_shuffle_planner/triple_cover.py
SciPy proposes weights. Only exact integer checks certify a TV bound.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction

import numpy as np

from dev.human_shuffle_planner.middle_batches import remaining_allocations
from dev.human_shuffle_planner.position_score import witness as score_witness
from dev.human_shuffle_planner.triple_positions import MASS, TripleRows
from dev.human_shuffle_planner.two_swap_floor import UNIT


def position_bins(model, batches, names, k):
    """Search for bins with similar single-card likelihoods for each name."""
    rows = model.rows(batches, names, reverse=True) / UNIT
    centers = np.array([np.linspace(r.min(), r.max(), k) for r in rows])
    for _ in range(15):
        labels = abs(rows[:, None, :]-centers[:, :, None]).argmin(axis=1)
        for j, row in enumerate(rows):
            for v in range(k):
                group = row[labels[j] == v]
                if len(group):
                    centers[j, v] = group.mean()
    return labels


def bin_triples(triples, batches, names, labels, k):
    """Count each triple by its bins, omitting name j in row j."""
    n = triples.model.n
    if len(set(names)) != 4 or len(names) != 4 or labels.shape != (4, n):
        raise ValueError("need four distinct cards with one bin per position")
    if labels.dtype != np.int64 or not 1 <= k <= n or labels.min() < 0 or labels.max() >= k:
        raise ValueError("invalid bins")
    valid = np.ones((n, n, n), dtype=bool)
    for u, v in ((0, 1), (0, 2), (1, 2)):
        np.moveaxis(valid, (u, v), (0, 1))[np.diag_indices(n)] = False
    mass = np.zeros((4, k**3), dtype=np.int64)
    count = np.zeros_like(mass)
    for j in range(4):
        x, y, z = np.delete(labels, j, axis=0)
        ids = x[:, None, None]*k*k + y[None, :, None]*k + z[None, None, :]
        row = triples.row(batches, names[:j]+names[j+1:])
        np.add.at(mass[j], ids.ravel(), row.ravel())
        count[j] = np.bincount(ids[valid], minlength=k**3)
    return mass, count


def propose_tables(mass, count, k):
    """A bounded sum of four tables, each seeing three axes."""
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix, vstack

    ids = np.arange(k**3).reshape((k,)*3)
    cols = np.stack([np.broadcast_to(np.expand_dims(ids, j), (k,)*4).ravel()+j*k**3
                     for j in range(4)])
    rows = np.tile(np.arange(k**4), 4)
    matrix = csr_matrix((np.ones(cols.size), (rows, cols.ravel())), shape=(k**4, 4*k**3))
    diff = mass/MASS - count/int(count[0].sum())
    result = linprog(-diff.ravel(), A_ub=vstack([matrix, -matrix]),
                     b_ub=np.repeat([1., 0.], k**4), bounds=(-1, 1), method="highs-ipm")
    if not result.success:
        raise ArithmeticError(result.message)
    return np.rint(result.x.reshape(4, k, k, k)*10**6).astype(np.int64)


def combined_lower(mass, count, tables):
    """Certify the rounded integer test even if the proposed range was wrong."""
    k = tables.shape[-1]
    if tables.shape != (4, k, k, k) or tables.dtype != np.int64 or not k:
        raise ValueError("need four integer tables on triples of bins")
    if mass.shape != (4, k**3) or count.shape != mass.shape or k > 124:
        raise ValueError("need matching triple histograms")
    if any(a.dtype != np.int64 or np.any(a < 0) for a in (mass, count)):
        raise ValueError("need nonnegative integer histograms")
    totals = [sum(map(int, row)) for row in count]
    if min(totals) <= 0 or max(totals) != min(totals):
        raise ValueError("unequal or empty uniform triple counts")
    if any(sum(map(int, row)) > MASS for row in mass):
        raise ValueError("excess mass in triple observation")
    if np.any(tables < -10**9) or np.any(tables > 10**9):
        raise ValueError("table entries too large")
    # Subtract a constant from each table so lower masses are safe.
    # Range is computed across all four-bin tuples, even impossible ones.
    weights = tables - tables.min(axis=(1, 2, 3), keepdims=True)
    test = sum(np.expand_dims(table, j) for j, table in enumerate(weights))
    width = int(test.max() - test.min())
    if not width:
        return Fraction(0)
    def dot(hist):
        return sum(int(a)*int(b) for a, b in zip(weights.flat, hist.flat))
    return (Fraction(dot(mass), MASS)-Fraction(dot(count), totals[0])) / width


def nineteen_witness(pairs, batches):
    """Check progressively more expensive tests. Stop on the first strict bound."""
    n = pairs.model.n
    target = Fraction(1, 10)
    if batches[:2] == (3, 3) and batches[4:] == (2, 2) and n == 99:
        bound = score_witness(pairs, batches, 7, 154, scale=44)
    else:
        bound = score_witness(pairs, batches, 5, 68)
    if bound > target:
        return "score", bound
    triples = TripleRows(pairs.model)
    for middle in (49, 50):
        bound = triples.witness(batches, (0, middle, n-1))
        if bound > target:
            return "triple", bound
    names = (0, 49, 50, n-1)
    k = 8
    labels = position_bins(pairs.model, batches, names, k)
    mass, count = bin_triples(triples, batches, names, labels, k)
    tables = propose_tables(mass, count, k)
    bound = combined_lower(mass, count, tables)
    if bound <= target:
        raise ArithmeticError(f"cannot exclude {batches} at {target}")
    return "combined", bound


def exclude_nineteen(n):
    """Check every allocation of nineteen passes at 1/10."""
    pairs, counts, remaining = remaining_allocations(n, 19, Fraction(1, 10))
    answers = [nineteen_witness(pairs, batches) for batches in remaining]
    return counts, Counter(kind for kind, _ in answers), min(bound for _, bound in answers)


if __name__ == "__main__":
    for n in (99, 100):
        counts, totals, weakest = exclude_nineteen(n)
        print(n, "count, singles, pairs", counts, totals,
              "weakest final bound in millionths", int(10**6*weakest), flush=True)
