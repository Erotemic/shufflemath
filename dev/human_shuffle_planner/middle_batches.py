"""Count original A cards returning to A after two fixed packet exchanges.

PYTHONPATH=. python3 dev/human_shuffle_planner/middle_batches.py
The middle-batch test uses only the standard library. The final full
allocation check uses the position tests with NumPy and optionally SciPy.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from math import comb

from experiments.human_shuffle.probability import choose, joint_tv, prefix_hits


def _fair_counts(n, marked, take):
    return tuple(choose(marked, k) * choose(n-marked, take-k) for k in range(take+1))


@lru_cache(maxsize=1024)
def return_counts(n, take, left, right):
    """Word counts by number of returning cards. None denotes local uniform order.

    Start with piles 2*take and n-2*take. On each swap the new A
    contains the first take cards from each pile, A's packet first.
    """
    if not 0 < 3*take <= n:
        raise ValueError("both piles must be able to supply a packet")
    def counts(s, r):
        return _fair_counts(s, take, take) if r is None else prefix_hits(s, take, take, r)

    a, b = counts(2*take, left), counts(n-2*take, right)
    actual = [0] * (2*take+1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            actual[i+j] += x*y
    return tuple(actual)


@lru_cache(maxsize=1024)
def return_tv(n, take, left, right):
    """Exact TV of the return count. None denotes local uniform order."""
    actual = return_counts(n, take, left, right)
    fair = _fair_counts(n, 2*take, 2*take)
    m, d = sum(actual), sum(fair)
    return Fraction(sum(abs(d*x-m*y) for x, y in zip(actual, fair)), 2*m*d)


def middle_limits(n):
    """Check both necessary conditions for every possible middle batch length."""
    if n not in (99, 100):
        raise ValueError("these numerical limits are specific to 99 and 100 cards")
    def short_side(t, other, reverse):
        return return_tv(n, 25, other, t) if reverse else return_tv(n, 25, t, other)

    def lower(shortest):
        for reverse in (False, True):
            other_size = 50 if reverse else n-50
            # Beyond eleven passes replace the other pile by a uniform
            # one, charging the exact local error at twelve passes.
            error = joint_tv(other_size, 0, 12, 0)
            for t in range(shortest):
                for other in range(12):
                    yield short_side(t, other, reverse)
                yield short_side(t, None, reverse) - error

    third = min(*lower(1), return_tv(n, 25, 1, 2), return_tv(n, 25, 2, 1),
                return_tv(n, 25, 1, 1))
    tenth = min(*lower(4), return_tv(n, 25, 4, 4))
    if third <= Fraction(1, 3) or tenth <= Fraction(1, 10):
        raise ArithmeticError("middle batch lower bound failed")
    return third, tenth


def remaining_allocations(n, budget, target):
    """Return a pair model, exclusion counts and survivors after the cheap tests."""
    from dev.human_shuffle_planner.two_swap_floor import PairRows, TwoSwapRows, _splits

    middle_limits(n)
    if target == Fraction(1, 10):
        shortest, total = 4, 9
    elif target == Fraction(1, 3):
        shortest, total = 1, 4
    else:
        raise ValueError("no middle limits for this threshold")
    model = TwoSwapRows(n, 25, budget)
    pairs = PairRows(model)
    counts, remaining = [0] * 3, []
    for batches in _splits(budget, 6):
        left, right = batches[2:4]
        if min(left, right) < shortest or left+right < total:
            counts[0] += 1
        elif model.witness(batches, target) > target:
            counts[1] += 1
        elif pairs.witness(batches, target) > target:
            counts[2] += 1
        else:
            remaining.append(batches)
    if sum(counts)+len(remaining) != comb(budget+5, 5):
        raise ArithmeticError("incomplete pass allocation count")
    return pairs, counts, remaining


def exclude_eighteen(n):
    """Check every allocation at 1/10, stopping on a missing witness."""
    from dev.human_shuffle_planner.triple_positions import TripleRows

    target = Fraction(1, 10)
    pairs, counts, remaining = remaining_allocations(n, 18, target)
    triples = TripleRows(pairs.model)
    weakest = Fraction(1)
    for batches in remaining:
        bound = triples.witness(batches, (0, 49, n-1))
        if bound <= target:
            raise ArithmeticError(f"cannot exclude {batches} at {target}")
        weakest = min(weakest, bound)
    return [*counts, len(remaining)], weakest


def observation_ceilings(n, batches):
    """Upper bounds for the individual observations in exclude_eighteen.

    These demonstrate a limit on this particular exclusion procedure.
    They cannot certify a full-deck shuffle.
    """
    from dev.human_shuffle_planner.two_swap_floor import UNIT, PairRows, TwoSwapRows, projected_tv
    from dev.human_shuffle_planner.triple_positions import MASS, TripleRows

    if n not in (99, 100):
        raise ValueError("need one of the two Commander sizes")
    model = TwoSwapRows(n, 25, max(batches))
    pairs = PairRows(model)
    one = max(projected_tv(row, n, UNIT)[1] for rev in (False, True)
              for row in model.rows(batches, range(n), rev))
    two = max(projected_tv(pairs.row(batches, pair, rev), n*(n-1), UNIT)[1]
              for pair in pairs.edge_pairs() for rev in (False, True))
    row = TripleRows(model).row(batches, (0, 49, n-1))
    three = projected_tv(row, n*(n-1)*(n-2), MASS)[1]
    return return_tv(n, 25, *batches[2:4]), one, two, three


if __name__ == "__main__":
    for size in (99, 100):
        print(size, "middle limits, TV floors in millionths",
              [int(10**6*x) for x in middle_limits(size)], flush=True)
    for size in (99, 100):
        counts, bound = exclude_eighteen(size)
        print(size, "exclusions by count, singles, pairs, triples", counts,
              "weakest triple bound", bound, flush=True)
