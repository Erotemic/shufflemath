"""Regression tests for the L5 biased-scenario sensitivity analysis.

Independent exact-rational checks of the structural contracts for the biased
sensitivity sweep: law normalization, 36-deck ideal fiber, projected <= full
for every bias point in the grid, and the both-pile sensitivity point.
"""
import sys
from fractions import Fraction as F
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from projected_precut_sensitivity import finite_law, ideal_support, tv, coarse_law  # noqa: E402


def bias_point(num):
    return [F(num, 10), F(10 - num, 10)]


class TestProjectedPrecutSensitivity(unittest.TestCase):
    def test_grid_normalization_and_contract(self):
        for num in [5, 6, 7, 8, 9]:
            fin = finite_law(2, bias_point(num), None)
            self.assertEqual(sum(fin.values()), F(1), f"p={num}/10 not normalized")
            ideal, fiber_size = ideal_support()
            self.assertEqual(fiber_size, 36)
            full = tv(fin, ideal)
            proj = tv(coarse_law(fin), coarse_law(ideal))
            self.assertLessEqual(proj, full, f"p={num}/10: projected > full")

    def test_grid_projected_positive(self):
        for num in [5, 6, 7, 8, 9]:
            fin = finite_law(2, bias_point(num), None)
            ideal, _ = ideal_support()
            self.assertGreater(tv(fin, ideal), F(0))

    def test_uniform_bias_equals_scenario_1_full(self):
        fin = finite_law(2, [F(5, 10), F(5, 10)], None)
        ideal, _ = ideal_support()
        # uniform biased rank law (0.5, 0.5) should be at full == 1/2 vs ideal
        self.assertEqual(tv(fin, ideal), F(1, 2))

    def test_both_pile_sensitivity(self):
        fin = finite_law(2, [F(8, 10), F(2, 10)], [F(4, 10), F(6, 10)])
        ideal, fiber_size = ideal_support()
        self.assertEqual(sum(fin.values()), F(1))
        self.assertEqual(fiber_size, 36)
        full = tv(fin, ideal)
        proj = tv(coarse_law(fin), coarse_law(ideal))
        self.assertLessEqual(proj, full)

    def test_ratio_decreases_with_bias(self):
        # the first several bias points show the projected error growing
        # more slowly than the full error (ratio shrinks)
        ratios = []
        for num in [5, 6, 7, 8]:
            fin = finite_law(2, bias_point(num), None)
            ideal, _ = ideal_support()
            full = tv(fin, ideal)
            proj = tv(coarse_law(fin), coarse_law(ideal))
            ratios.append(proj / full)
        self.assertLess(ratios[-1], ratios[0])


if __name__ == "__main__":
    unittest.main()
