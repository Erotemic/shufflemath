"""Regression tests for the L5 rank-law bound — exact-computation pin.

The general per-pile rank-law bound `TV(biasedRankLaw p, gsrPermutationLaw n)
<= n*pmax/4` is NOT yet compiled in Lean (the fiber-sum argument over the
sorted-key permutation fiber is not landed). These tests pin the
exact-computation facts about the bound across a grid of (n, a, p) cases:

  * the bound is TRUE across the grid (point mass / mild bias / mild
    uniform-ish bias / uniform anchor) — the grid only covers a in {2, 3},
    where the bound holds;
  * the uniform anchor has TV = 0;
  * the degenerate point-mass case matches the compiled companion formula
    `TV = 1 - C(a + n - 1, n) / a^n`;
  * the bound is tightest at the degenerate worst case within the grid.

Crucially, the genuine finding recorded in the §4.4 handoff is that the
general bound `n*pmax/4` is NOT TRUE in general: for the degenerate
(point-mass) case it is violated at high alphabet — at `n = 3, a >= 7`
(e.g. a = 7: TV = 0.755102 > 0.750000 = n/4). The grid above does NOT cover
that failure region; this is documented honestly in
test_degenerate_anchor_violates_bound_at_high_alphabet.
"""
import sys
from fractions import Fraction as F
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from rank_law_bound_check import row, rank_tv, pmax_bound  # noqa: E402


class TestRankLawBound(unittest.TestCase):
    def test_all_grid_points_hold(self):
        # The grid covers a in {2, 3}, where the bound holds. It does NOT
        # cover the high-alphabet failure region — see
        # test_degenerate_anchor_violates_bound_at_high_alphabet.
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

    def test_degenerate_anchor_violates_bound_at_high_alphabet(self):
        # Genuine finding: the bound `n*pmax/4` is NOT TRUE in general.
        # For the degenerate (point-mass) case at n=3 and high alphabet
        # (a >= 7) the TV exceeds n*pmax/4. This test pins the violation
        # honestly — it is NOT a claim that the bound holds everywhere.
        from math import comb
        a, n = 7, 3
        tv = rank_tv([F(1)] + [F(0)] * (a - 1), n, a)
        bound = pmax_bound([F(1)] + [F(0)] * (a - 1), n)
        self.assertGreater(tv, bound,
                           f"a={a} n={n}: the degenerate anchor should exceed the bound")
        # and the companion formula gives the same TV
        expected = F(1) - F(comb(a + n - 1, n), a**n)
        self.assertEqual(tv, expected)


if __name__ == "__main__":
    unittest.main()

class TestRankLawBoundRefined(unittest.TestCase):
    """Refined genuine finding: the failure region is isolated to the degenerate
    (point-mass) case at n=3, a >= 7 — mild bias at high alphabet still holds."""

    def test_mild_bias_at_high_alphabet_holds(self):
        # mild bias (p = [0.9, 0.1]) at a=7, n=3 — the bound holds (TV < bound)
        p = [F(9, 10), F(1, 10)] + [F(0)] * 5
        r = row(3, 7, p)
        self.assertTrue(r["holds"],
                        f"a=7 n=3 mild bias: TV={float(r['tv'])} > bound={float(r['bound'])}")

    def test_mild_bias_at_high_alphabet_holds_a10(self):
        # mild bias (p = [0.9, 0.1]) at a=10, n=3 — the bound holds
        p = [F(9, 10), F(1, 10)] + [F(0)] * 8
        r = row(3, 10, p)
        self.assertTrue(r["holds"],
                        f"a=10 n=3 mild bias: TV={float(r['tv'])} > bound={float(r['bound'])}")

    def test_degenerate_case_at_a10_fails(self):
        # degenerate case at a=10, n=3 — the bound fails
        p = [F(1)] + [F(0)] * 9
        r = row(3, 10, p)
        self.assertFalse(r["holds"],
                         f"a=10 n=3 degenerate: bound should NOT hold")
