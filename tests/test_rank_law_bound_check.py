"""Regression tests for the L5 rank-law bound — exact-computation pin.

The general per-pile rank-law bound `TV(biasedRankLaw p, gsrPermutationLaw n)
<= n*pmax/4` is NOT yet compiled in Lean (the fiber-sum argument over the
sorted-key permutation fiber is not landed). These tests pin the
exact-computation fact that the bound is TRUE across a grid of (n, a, p)
cases — including the degenerate point-mass worst case, mild bias, mild
uniform-ish bias and the uniform anchor.
"""
import sys
from fractions import Fraction as F
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from rank_law_bound_check import row, rank_tv  # noqa: E402


class TestRankLawBound(unittest.TestCase):
    def test_all_grid_points_hold(self):
        cases = [
            (3, 2, [F(1), F(0)]),
            (3, 2, [F(9, 10), F(1, 10)]),
            (4, 3, [F(7, 10), F(2, 10), F(1, 10)]),
            (5, 2, [F(3, 5), F(2, 5)]),
            (3, 3, [F(1, 3), F(1, 3), F(1, 3)]),
            (4, 2, [F(4, 5), F(1, 5)]),
        ]
        for n, a, p in cases:
            p = [F(x) for x in p]
            r = row(n, a, p)
            self.assertTrue(r["holds"],
                            f"n={n} a={a} p={p}: TV={float(r['tv'])} > bound={float(r['bound'])}")

    def test_uniform_anchor_is_zero(self):
        # the uniform label law is identical to the uniform rank law: TV = 0
        for n, a in [(2, 2), (3, 2), (3, 3), (4, 2), (5, 2)]:
            tv = rank_tv([F(1, a)] * a, n, a)
            self.assertEqual(tv, F(0), f"n={n} a={a}: uniform TV != 0")

    def test_degenerate_point_mass_matches_companion_formula(self):
        # the point-mass case: TV = 1 - choose(a + n - 1, n) / a^n
        from math import comb
        n, a = 3, 2
        tv = rank_tv([F(1), F(0)], n, a)
        expected = F(1) - F(comb(a + n - 1, n), a**n)
        self.assertEqual(tv, expected)

    def test_bound_is_tightest_at_degenerate_worst_case(self):
        # the degenerate point-mass case must be the tightest (largest TV)
        # case in the grid.
        degenerate = row(3, 2, [F(1), F(0)])["tv"]
        others = [
            row(3, 2, [F(9, 10), F(1, 10)])["tv"],
            row(4, 3, [F(7, 10), F(2, 10), F(1, 10)])["tv"],
            row(5, 2, [F(3, 5), F(2, 5)])["tv"],
            row(4, 2, [F(4, 5), F(1, 5)])["tv"],
        ]
        for t in others:
            self.assertGreater(degenerate, t)


if __name__ == "__main__":
    unittest.main()
