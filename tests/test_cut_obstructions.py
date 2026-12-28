"""Few-cut bounds against exact permutation supports, GSR laws and physical prices."""
from dataclasses import replace
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import comb, factorial, perm
from pathlib import Path
import unittest

from experiments.human_shuffle.bounds import charged_cuts_time_lower_bound, min_cuts
from experiments.human_shuffle.cut_obstructions import (
    _count_floor, allocation_cuts, allocation_splits, four_cut_tv_floor, terminal_orders,
    three_cut_tv_floor, two_cut_pass_floor)
from experiments.human_shuffle.profile import load_profile
from experiments.human_shuffle.tv import point_mass, riffle_steps, tv


REF = load_profile(Path(__file__).resolve().parents[1] / "examples/profiles/reference_constant_time.json")


def largest_support(n, cap, limit):
    """Try all physical cuts and ordered stacks. Allow every permutation in hand.

    Each state is a set of possible tuples of ordered piles. Moves can be
    skipped since every ordered pair is available to stack.
    """
    @lru_cache(None)
    def mix(pile):
        return tuple(permutations(pile)) if len(pile) <= cap else (pile,)

    start = frozenset([(tuple(range(n)),)])
    pending, seen, best = [(start, 0)], set(), [0] * (n + 1)
    while pending:
        state, cuts = pending.pop()
        if (state, cuts) in seen:
            continue
        seen.add((state, cuts))
        piles = next(iter(state))
        if len(piles) == 1:
            for draws in range(1, n+1):
                best[draws] = max(best[draws], len({d[0][:draws] for d in state}))
        for i, pile in enumerate(piles):
            if cuts < limit:
                for k in range(1, len(pile)):
                    nxt = frozenset(d[:i] + d[i+1:] + (a, b) for d in state
                                    for a in mix(d[i][:k]) for b in mix(d[i][k:]))
                    pending.append((nxt, cuts+1))
            for j in range(len(piles)):
                if i == j:
                    continue
                rest = tuple(k for k in range(len(piles)) if k not in (i, j))
                nxt = frozenset(tuple(d[k] for k in rest) + (a,) for d in state
                                for a in mix(d[i] + d[j]))
                pending.append((nxt, cuts))
    return best


class TestCutObstructions(unittest.TestCase):
    def test_interval_maximum(self):
        for n in range(4, 17):
            for b in range(1, n//2+1):
                smallest = (b+1)//2
                for width in range(smallest+1):
                    most = max(F(sum(comb(k, j)*comb(n-k, e-j)
                                     for j in range(lo, min(lo+width, e)+1)), comb(n, e))
                               for e in range(smallest, n-smallest+1)
                               for k in range(b, n-b+1) for lo in range(e+1))
                    self.assertEqual(_count_floor(n, b, smallest, width), 1-most)

    def test_all_handling_scripts(self):
        for n, cap in ((4, 2), (5, 3), (6, 3)):
            for cuts, floor in ((3, three_cut_tv_floor), (4, four_cut_tv_floor)):
                best = largest_support(n, cap, cuts)
                self.assertLessEqual(floor(n, cap), 1-F(best[n], factorial(n)))
                for k in range(1, n+1):
                    # Any successful support test must allow equality. The
                    # law need not be uniform on the attainable prefix set.
                    eps = 1-F(best[k], perm(n, k))
                    self.assertLessEqual(allocation_cuts(n, cap, k, eps), cuts)

    def test_two_cut_endpoints_against_literal_riffles(self):
        # Layout X | YZ then XY | Z. Leave Z alone or riffle it once.
        for n, cap in ((4, 3), (5, 4), (6, 4)):
            for x in range(n-cap, cap):
                for z in range(n-cap, n-x):
                    for first, last, extra in product(range(3), range(3), range(2)):
                        law = point_mass(tuple(range(n)))
                        law = riffle_steps(law, x, n-x, first)
                        if extra:
                            law = riffle_steps(law, n-z, z, 1)
                        law = riffle_steps(law, 0, n-z, last)
                        floor = two_cut_pass_floor(n, cap, first + last + extra)
                        self.assertLessEqual(floor, tv(law, n))

    def test_order_capacity(self):
        # Independent maximization over all terminal pile sizes and
        # numbers of observed slots, without sorting the offered factors.
        @lru_cache(None)
        def best(n, m, k):
            if not n:
                return 1
            return max(perm(s, t) * best(n-s, m, k-t)
                       for s in range(1, min(n, m)+1)
                       for t in range(max(0, k+s-n), min(k, s)+1))
        for n in range(2, 16):
            for m in range(1, n+1):
                for k in range(1, n+1):
                    self.assertEqual(terminal_orders(n, m, k), best(n, m, k))
        self.assertEqual(allocation_cuts(1000, 50, 1000, F(1, 3)), 110)
        self.assertEqual(allocation_cuts(500, 50, 500, F(1, 10)), 44)

    def test_hundred_draws(self):
        # The Lean threshold d=41 pays for ten draws per hand. The
        # allocation test needs eight joins, then the marginal overtakes it.
        orders = perm(50, 10) ** 10
        self.assertEqual(terminal_orders(500, 50, 100), orders)
        boundary = orders * comb(50, 25) ** 7
        self.assertEqual(allocation_splits(500, 50, 100, boundary), 7)
        self.assertEqual(allocation_splits(500, 50, 100, boundary + 1), 8)
        for denominator, cuts in [(3, 17), (10, 17), (100, 18), (1000, 18)]:
            self.assertEqual(allocation_cuts(500, 50, 100, F(1, denominator)), cuts)
        with self.assertRaises(ValueError):
            allocation_splits(500, 1, 100, 2)

    def test_thresholds_and_models(self):
        for n in (99, 100):
            floor = four_cut_tv_floor(n, 50)
            self.assertGreater(floor, F(1, 3))
            self.assertEqual(min_cuts(n, 50, floor), 4)
            self.assertEqual(min_cuts(n, 50, floor - F(1, 10**20)), 5)
            for denom in (3, 10):
                for opts in ({}, {"fault": F(1, 20)}, {"stay": F(3, 5)}):
                    self.assertGreaterEqual(charged_cuts_time_lower_bound(REF, n, F(1, denom), **opts)[0], 53)
        self.assertGreater(three_cut_tv_floor(97, 50), F(1, 3))
        self.assertGreater(two_cut_pass_floor(52, 50, 6), F(1, 3))
        self.assertLessEqual(two_cut_pass_floor(52, 50, 7), F(1, 3))
        for denom in (3, 10):
            self.assertEqual(charged_cuts_time_lower_bound(REF, 52, F(1, denom))[0], 27)
        slow = replace(REF, costs_constant={**REF.costs_constant, "cut": F(7)})
        self.assertEqual(charged_cuts_time_lower_bound(slow, 52, F(1, 3))[0], 39)


if __name__ == "__main__":
    unittest.main()
