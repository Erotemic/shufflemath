"""Independent exact-rational brute-force checks of the general-c
histogram-level exchange kernel (`MultivariateVandermonde.lean`).

The semantics mirrored here are independent of the Lean definitions — a
naive exhaustive-enumeration implementation over the valid carriers — so
the check is a genuine second witness of the three landed facts:

- row-sum 1 (`histogramTransitionC_rowSum`),
- πK = π (`histogramTransitionC_stationary`),
- total mass = 1 (`validHistPiC_mass`).
"""
import importlib.util
from itertools import product
from math import comb
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
PATH = ROOT / "experiments" / "general_c_histogram_kernel.py"
SPEC = importlib.util.spec_from_file_location("general_c_histogram_kernel", PATH)
MOD = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(MOD)


class TestGeneralCHistogramKernel(unittest.TestCase):
    LEGAL_CASES = [
        (2, 2, [2, 2], 1),
        (2, 2, [2, 2], 2),
        (2, 3, [3, 3], 1),
        (2, 3, [3, 3], 2),
        (3, 2, [2, 1, 1], 1),
        (3, 2, [2, 1, 1], 2),
        (3, 3, [2, 1, 1], 1),
        (4, 3, [2, 1, 1, 1], 2),
        (3, 2, [3, 3, 2], 1),
        (3, 2, [2, 2, 2], 1),
        (3, 4, [3, 3, 2], 2),
        (3, 3, [3, 3, 2], 1),
    ]

    def test_row_sum_is_one_and_projection_mass_is_one(self):
        for c, m, r, k in self.LEGAL_CASES:
            result = MOD.verify(c, m, r, k)
            self.assertEqual(
                result['row_sum_max_drift'], 0,
                f"row-sum drift at c={c} m={m} r={r} k={k}: {result}")
            self.assertEqual(
                result['mass_drift'], 0,
                f"mass drift at c={c} m={m} r={r} k={k}: {result}")

    def test_pi_stationarity(self):
        for c, m, r, k in self.LEGAL_CASES:
            result = MOD.verify(c, m, r, k)
            self.assertEqual(
                result['piK_pi_max_drift'], 0,
                f"piK=pi drift at c={c} m={m} r={r} k={k}: {result}")

    def test_degenerate_right_pile_regime(self):
        # k > Σ r - m (right pile of size 1, so k >= 2 is infeasible): the
        # universal denominator D is 0, every summand is 0 (Lean Rat
        # division by zero is 0), so the kernel is identically 0 — the same
        # semantics as the two-pile kernel, which requires k <= min(m, N - m).
        carrier = MOD.valid_histograms(3, 3, [2, 1, 1])
        for X in carrier:
            for Y in carrier:
                for k in (2, 3):
                    self.assertEqual(
                        MOD.kernel(3, 3, [2, 1, 1], k, X, Y), 0,
                        f"k={k} infeasible regime should be 0")


if __name__ == '__main__':
    unittest.main()
