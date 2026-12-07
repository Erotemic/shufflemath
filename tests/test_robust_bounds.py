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
    def test_zero_k_includes_fiber_lower_bound(self):
        # The zero-exchange deterministic-start case (k = 0) must include the
        # fiber lower bound 1 - 1/choose(N, m) irrespective of local riffle
        # counts (the documented operator-owned semantic-acceptance rule for
        # legacy certificate_tv): the law is supported in a single fiber of the
        # two-pile allocation observation, so its TV against the ambient uniform
        # law is at least 1 - 1/choose(N, m). The reported bound is conservative
        # and may be larger than the exact two-phase product bound.
        from math import comb
        lower = F(1) - F(1, comb(50, 25))
        self.assertGreaterEqual(certificate_tv(50, 25, 0, 16, 16), lower)

    def test_zero_k_never_certified_at_small_eps(self):
        # A zero-exchange deterministic-start protocol never certifies at a
        # small tolerance: the reported bound includes the ~1 lower bound.
        params = [(50, 25, 0, 20, 20)]
        status, max_bound = certified_status(params, F(1, 100))
        self.assertEqual(status, "failure")

    def test_zero_k_large_r_s_still_not_certified(self):
        # Even with strong riffle counts the deterministic-start zero-exchange
        # case cannot certify at small epsilon — the fiber lower bound is
        # irrespective of local riffle counts.
        params = [(40, 20, 0, 20, 20)]
        status, _ = certified_status(params, F(1, 100))
        self.assertEqual(status, "failure")

    def test_zero_k_bound_is_valid_conservative_upper_bound(self):
        # The reported k = 0 bound is the valid triangle-inequality upper
        # bound min(1, product_tv + lower): TV(law, uniform) <= TV(law,
        # fiber-uniform) + TV(fiber-uniform, uniform) == product_tv + lower.
        from literature_model_checks import product_tv
        from math import comb
        base = product_tv(25, 25, 16, 16)
        lower = F(1) - F(1, comb(50, 25))
        self.assertEqual(certificate_tv(50, 25, 0, 16, 16),
                         min(F(1), base + lower))
        self.assertGreaterEqual(certificate_tv(50, 25, 0, 16, 16), lower)

    def test_k_positive_uses_allocation_floor_bound(self):
        # k > 0 (one uniformly sampled subset swap): the swap reaches exactly
        # R = C(m,k)*C(N-m,k) distinct left memberships out of M = C(N,m),
        # so the bound is the allocation floor 1 - R/M plus the terminal
        # product-TV bound, clamped to [0, 1] — a valid conservative UPPER
        # bound, not the exact TV.
        from math import comb
        from literature_model_checks import product_tv
        N, m, k, r, s = 50, 25, 1, 16, 16
        R = comb(m, k) * comb(N - m, k)
        M = comb(N, m)
        expected = min(F(1), (F(1) - F(R, M)) + product_tv(m, N - m, r, s))
        bound = certificate_tv(N, m, k, r, s)
        self.assertEqual(bound, expected)
        self.assertGreaterEqual(bound, F(1) - F(R, M))
        self.assertLessEqual(bound, F(1))
        # the deterministic start with one exchange still carries a huge
        # allocation floor — it must not certify at eps = 1/2
        status, _ = certified_status([(N, m, k, r, s)], F(1, 2))
        self.assertEqual(status, "failure")

    def test_out_of_domain_points_rejected(self):
        # k outside 0..min(m, N-m), negative riffle counts, and invalid
        # piles are domain errors — validated before computing.
        for bad in ((50, 25, -1, 16, 16), (50, 25, 26, 16, 16),
                    (50, 25, 0, -1, 16), (50, 25, 0, 16, -1),
                    (4, 5, 0, 4, 4)):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    certificate_tv(*bad)

    def test_mixture_priors_require_exact_sum_and_support(self):
        from robust_bounds import mixture_over_params
        from math import comb
        params = [(40, 20, 0, 16, 16), (40, 20, 0, 20, 20)]
        # sum != 1 -> invalid
        with self.assertRaises(ValueError):
            mixture_over_params(params, {p: F(1, 5) for p in params},
                                F(1), F(1), F(1), F(1, 100))
        # support mismatch -> invalid
        with self.assertRaises(ValueError):
            mixture_over_params(params,
                                {(40, 20, 0, 16, 16): F(1)},
                                F(1), F(1), F(1), F(1, 100))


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
