"""Pass lower bounds for two fixed exchanges, from one- and two-card events.

Run with PYTHONPATH=. python3 dev/human_shuffle_planner/two_swap_floor.py
Requires NumPy. SciPy is optional for faster sparse products.
All arithmetic in the certificate is integer and one-sided.
See docs/planning/proof-strategies/2026-12-27-two-swap-floor.md.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from math import comb

import numpy as np

from experiments.human_shuffle.projection import riffle_position_kernel


UNIT = 1 << 30


def projected_tv(row, outcomes, scale):
    """Enclose TV of one observation given integer lower masses.

    All valid outcomes are equiprobable at uniformity. Padding entries
    (e.g. coincident positions) must be zero. Only the lower endpoint
    transfers to the full deck. Each row sum must fit in int64.
    """
    if outcomes <= 0 or scale <= 0 or np.any(row < 0):
        raise ValueError("need positive outcomes and scale and nonnegative masses")
    missing = scale - int(row.sum())
    if missing < 0 or np.count_nonzero(row) > outcomes:
        raise ValueError("invalid subprobability row")
    hit = row > scale // outcomes
    lower = Fraction(int(row[hit].sum()), scale) - Fraction(int(hit.sum()), outcomes)
    return lower, min(1-Fraction(1, outcomes), lower + Fraction(missing, scale))


def _multiply(left, right):
    # A kernel has row and column sums <= UNIT. The field it acts
    # on has entries <= UNIT, so every dot product fits in 2**60.
    return (left @ right) // UNIT


def _powers(size, budget):
    # K[x, y] = probability output place x receives input card y.
    kernel = np.array([[int(q * UNIT) for q in row]
                       for row in riffle_position_kernel(size)], dtype=np.int64)
    powers = [np.eye(size, dtype=np.int64) * UNIT]
    for _ in range(budget):
        powers.append(_multiply(powers[-1], kernel))
    return powers


def _splits(total, parts):
    if parts == 1:
        yield (total,)
    else:
        for i in range(total + 1):
            for rest in _splits(total-i, parts-1):
                yield (i, *rest)


class TwoSwapRows:
    """Two equal-size top packets make A. In both piles A's cards come first.

    An exchange keeps the pile sizes fixed at 2*take and n-2*take.
    The rows in either direction are componentwise lower bounds.
    """

    def __init__(self, n: int, take: int, budget: int):
        if not (0 < 3*take <= n <= 1000) or budget < 0:
            raise ValueError("need 0 < 3*take <= n <= 1000 and nonnegative budget")
        self.n, self.cut = n, 2*take
        self.swap = np.r_[0:take, 2*take:3*take, take:2*take, 3*take:n]
        self.piles = (_powers(self.cut, budget), _powers(n-self.cut, budget))

    def check(self, batches):
        if len(batches) != 6 or min(batches) < 0 or max(batches) >= len(self.piles[0]):
            raise ValueError("need six batch lengths in the precomputed range")

    def rows(self, batches, places, reverse=False):
        """Trace from output positions to names or, in reverse, names to positions."""
        self.check(batches)
        if any(not 0 <= i < self.n for i in places):
            raise ValueError("place outside the deck")
        first, middle, last = batches[:2], batches[2:4], batches[4:]
        if not reverse:
            first, last = last, first

        def layers(pair):
            a, b = (powers[r] for powers, r in zip(self.piles, pair))
            return (a.T, b.T) if reverse else (a, b)

        m = self.cut
        p, q = layers(first)
        out = np.zeros((len(places), self.n), dtype=np.int64)
        for k, place in enumerate(places):
            if place < m:
                out[k, :m] = p[place]
            else:
                out[k, m:] = q[place-m]
        for phase in (middle, last):
            p, q = layers(phase)
            split = out[:, self.swap]
            out[:, :m] = _multiply(split[:, :m], p)
            out[:, m:] = _multiply(split[:, m:], q)
        return out

    def witness(self, batches, target: Fraction) -> Fraction:
        """Stop at the first strict exclusion, otherwise check every row both ways."""
        ends = sorted({0, self.cut-1, self.cut, self.n-1})
        interior = [i for i in range(self.n) if i not in ends]
        best = 0
        for places in (ends, interior):
            if not places:
                continue
            for reverse in (False, True):
                rows = self.rows(batches, places, reverse)
                excess = np.maximum(self.n * rows - UNIT, 0).sum(axis=1)
                best = max(best, int(excess.max()))
                if best * target.denominator > target.numerator * self.n * UNIT:
                    return Fraction(best, self.n * UNIT)
        return Fraction(best, self.n * UNIT)

    def exclude(self, budget, target, *, pairs=False):
        """Check every allocation of exactly budget passes. Fail on any survivor."""
        if not 0 <= budget < len(self.piles[0]) or not 0 < target < 1:
            raise ValueError("need a precomputed budget and a threshold strictly between 0 and 1")
        tested, weakest = 0, Fraction(1)
        joint = PairRows(self) if pairs else None
        for batches in _splits(budget, 6):
            bound = self.witness(batches, target)
            if joint is not None and bound <= target:
                bound = max(bound, joint.witness(batches, target))
            if bound <= target:
                raise ValueError(f"cannot exclude {batches} at {target}, witness {bound}")
            weakest = min(weakest, bound)
            tested += 1
        if tested != comb(budget+5, 5):
            raise ArithmeticError("incomplete pass allocation count")
        return tested, weakest


@lru_cache(maxsize=4)
def _pair_kernel(size):
    from dev.human_shuffle_planner.few_card_distance import one_pass

    _, counts = one_pass(size, counts=True)
    if size >= 30:
        counts //= 1 << (size-30)
    else:
        counts *= UNIT >> size
    try:
        from scipy.sparse import csr_matrix
    except ImportError:
        counts.setflags(write=False)
        return counts
    return csr_matrix(counts)


class PairRows:
    """Track a specified ordered pair through the same six batches."""

    def __init__(self, model):
        if min(model.cut, model.n-model.cut) < 2:
            raise ValueError("pair tests require both piles to have at least two positions")
        self.model = model
        self.kernels = [_pair_kernel(s) for s in (model.cut, model.n-model.cut)]
        self.mask = [np.where(~np.eye(s, dtype=bool))
                     for s in (model.cut, model.n-model.cut)]

    def row(self, batches, pair, reverse=False):
        n = self.model.n
        if pair[0] == pair[1] or not all(0 <= z < n for z in pair):
            raise ValueError("need two distinct places in the deck")
        out = np.zeros((n, n), dtype=np.int64)
        out[pair] = UNIT
        return self._transport(batches, out, reverse)

    def event(self, batches, first, second, reverse=False):
        """Sum rows over a rectangle of distinct pairs, rounding down.

        With reverse=True the two sets specify input names. Entry (i, j)
        bounds the chance that positions i and j receive those colours.
        As with row(), entries on the diagonal are zero.
        """
        n = self.model.n
        if any(not 0 <= z < n for group in (first, second) for z in group):
            raise ValueError("event outside the deck")
        out = np.zeros((n, n), dtype=np.int64)
        out[np.ix_(first, second)] = UNIT
        np.fill_diagonal(out, 0)
        return self._transport(batches, out, reverse)

    def _transport(self, batches, out, reverse):
        model, m = self.model, self.model.cut
        A, B = slice(0, m), slice(m, model.n)
        model.check(batches)
        for phase, offset in enumerate((0, 2, 4) if reverse else (4, 2, 0)):
            block = batches[offset:offset+2]
            one = []
            for h, side in enumerate((A, B)):
                local = out[side, side]
                v = local[self.mask[h]]
                kernel = self.kernels[h]
                if v.any():
                    for _ in range(block[h]):
                        v = _multiply(kernel.T if reverse else kernel, v)
                    local[self.mask[h]] = v
                K = model.piles[h][block[h]]
                one.append(K.T if reverse else K)
            for i, (left, right) in enumerate(((A, B), (B, A))):
                out[left, right] = _multiply(_multiply(one[i].T, out[left, right]), one[1-i])
            if phase < 2:
                out = out[np.ix_(model.swap, model.swap)]
        return out

    def edge_pairs(self):
        n, m = self.model.n, self.model.cut
        return ((0, 1), (n-2, n-1), (m, m+1), (m-2, m-1), (0, n-1), (0, m), (m-1, m))

    def witness(self, batches, target):
        n = self.model.n
        count = n*(n-1)
        best = 0
        for pair in self.edge_pairs():
            for reverse in (True, False):
                row = self.row(batches, pair, reverse)
                best = max(best, int(np.maximum(count*row - UNIT, 0).sum()))
                if best * target.denominator > target.numerator * count * UNIT:
                    return Fraction(best, count * UNIT)
        return Fraction(best, count * UNIT)

    def conditional(self, batches, anchor, partners, reverse=True):
        """Union of two shortfall events chosen for each value of the anchor.

        Each pair row is rounded down. Charge the missing probability in
        *both* rows via the common marginal of the anchor, which sums to 1.
        The two partners must be different for the uniform intersection count.
        """
        n = self.model.n
        if anchor in partners or len(set(partners)) != len(partners) or len(partners) < 2:
            raise ValueError("need an anchor and at least two distinct partners")
        count = n*(n-1)
        scores = []
        for partner in partners:
            row = self.row(batches, (anchor, partner), reverse)
            deficit = UNIT-count*row
            np.fill_diagonal(deficit, 0)
            scores.append((deficit, row.sum(axis=1)))
        # All values before summing over x fit in 4*n*(n-1)*(n-2)*UNIT.
        # The pair kernel caps n at 124, so even n times this fits in int64.
        best = np.zeros(n, dtype=np.int64)
        for h in (0, 1, 3, 5, 8, 11, 14, 17, 20, 23, 26, 30, 35):
            for d, p in scores:
                chosen = (d > h*UNIT//100).astype(np.int64)
                first = (d*chosen).sum(axis=1)*(n-2)
                # When the other partner is at z, only the chosen positions
                # different from z contribute to the intersection.
                overlap = (chosen.sum(axis=1, keepdims=True)-chosen)*UNIT
                for e, q in scores:
                    if d is e:
                        continue
                    gain = np.maximum(e*(n-2)-overlap, 0).sum(axis=1)
                    best = np.maximum(best, first+gain+count*(n-2)*(p+q))
        return Fraction(int(best.sum()), UNIT*count*(n-2))-2


def check_seventeen(size):
    """List what remains at seventeen after singles, pairs and unions."""
    eps = Fraction(1, 10)
    model = TwoSwapRows(size, 25, 17)
    joint = PairRows(model)
    tested, after_one, after_two, survivors = 0, 0, 0, []
    for batches in _splits(17, 6):
        tested += 1
        if model.witness(batches, eps) > eps:
            continue
        after_one += 1
        if joint.witness(batches, eps) > eps:
            continue
        after_two += 1
        edges = [0, 1, 48, 49, 50, 51, size-2, size-1]
        if all(joint.conditional(batches, a, [i for i in edges if i != a]) <= eps
               for a in (0, size-1, 49, 50)):
            survivors.append(batches)
    if tested != comb(22, 5):
        raise ArithmeticError("incomplete pass allocation count")
    return after_one, after_two, survivors


if __name__ == "__main__":
    for size in (99, 100):
        model = TwoSwapRows(size, 25, 17)
        for passes, eps in ((11, Fraction(1, 3)), (15, Fraction(1, 10)),
                            (16 if size == 99 else 17, Fraction(1, 10))):
            count, lower = model.exclude(passes, eps, pairs=passes > 15)
            print(f"{size} cards, TV {eps}, {count} allocations of {passes} passes, "
                  f"every witness >= {lower} > {eps}", flush=True)
    print("99 cards at 17 passes, survivors after singles, pairs and unions",
          check_seventeen(99))
