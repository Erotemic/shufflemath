"""Regression tests for robust finite protocol bounds (task 5.5)."""
import sys
from fractions import Fraction as F
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from robust_bounds import (  # noqa: E402
    protocol_cost, certificate_tv, cost_interval, bound_interval,
    certified_status, mixture_over_params, synthetic_grid,
)


class TestProtocolCost(unittest.TestCase):
    def test_cost_is_linear_in_riffles(self):
        # Cost = r*c_left + s*c_right + c_cut — exact linear.
        c = protocol_cost(50, 25, 0, 10, 10, F(1), F(1), F(1))
        self.assertEqual(c, F(21))

    def test_cost_includes_cut_but_not_k(self):
        # The declared cost model: one sampled cut, cost = c_cut (not k*c_cut)
        c1 = protocol_cost(50, 25, 0, 10, 10, F(1), F(1), F(1))
        c2 = protocol_cost(50, 25, 4, 10, 10, F(1), F(1), F(1))
        self.assertEqual(c1, c2)  # the cut size k does not change the declared cost model

    def test_cost_scales_with_weights(self):
        c = protocol_cost(50, 25, 0, 10, 10, F(2), F(3), F(1))
        self.assertEqual(c, F(2 * 10 + 3 * 10 + 1))


class TestCertificateTV(unittest.TestCase):
    def test_zero_k_matches_two_phase_certificate(self):
        # The zero-cut case is the exact two-phase product bound (the
        # repo's certificate). For (50, 25, 0, 16, 16) the bound must be
        # the exact product_tv — certified in Lean by the two-phase form.
        from literature_model_checks import product_tv
        expected = product_tv(25, 25, 16, 16)
        self.assertEqual(certificate_tv(50, 25, 0, 16, 16), expected)

    def test_certified_status_at_tolerance(self):
        # The certified status at eps=0.01 on the zero-cut parameters:
        # for (50, 25, 0, 20, 20) the bound is small and certified.
        params = [(50, 25, 0, 20, 20)]
        status, max_bound = certified_status(params, F(1, 100))
        self.assertEqual(status, "certified")

    def test_zero_k_small_bound_certifies_at_small_eps(self):
        # A strong-r protocol (large r, s)certifies at a small epsilon.
        params = [(40, 20, 0, 20, 20)]
        status, _ = certified_status(params, F(1, 100))
        self.assertEqual(status, "certified")


class TestCostAndBoundInterval(unittest.TestCase):
    def test_cost_interval_is_ordered(self):
        params = [(50, 25, 0, r, s) for r in (10, 12) for s in (10, 12)]
        lo, hi, _ = cost_interval(params, F(1), F(1), F(1))
        self.assertLessEqual(lo, hi)

    def test_bound_interval_is_ordered(self):
        params = [(40, 20, 0, r, s) for r in (16, 20) for s in (16, 20)]
        lo, hi, _ = bound_interval(params)
        self.assertLessEqual(lo, hi)

    def test_empty_param_set_is_unknown(self):
        status, _ = certified_status([], F(1, 100))
        self.assertEqual(status, "unknown")


class TestMixture(unittest.TestCase):
    def test_uniform_prior_expected_cost(self):
        params = [(40, 20, 0, r, s) for r in (10, 12) for s in (10, 12)]
        priors = {p: F(1, len(params)) for p in params}
        mix = mixture_over_params(params, priors, F(1), F(1), F(1), F(1, 100))
        self.assertGreater(mix["expected_cost"], F(0))
        self.assertGreaterEqual(mix["certified_count"], 0)


class TestSyntheticGrid(unittest.TestCase):
    def test_grid_is_nonempty_and_ordered(self):
        rows = synthetic_grid(40, F(1, 2), 3, (16, 20), (16, 20), F(1, 100))
        self.assertGreater(len(rows), 0)
        for (N, m, k, r, s) in rows:
            self.assertLessEqual(k, m)
            self.assertGreater(r, 0)
            self.assertGreater(s, 0)

    def test_grid_rows_are_unique(self):
        rows = synthetic_grid(40, F(1, 2), 3, (16, 20), (16, 20), F(1, 100))
        self.assertEqual(len(rows), len(set(rows)))


if __name__ == "__main__":
    unittest.main()
