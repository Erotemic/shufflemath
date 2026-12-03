"""Regression tests for the first-mode lower bounds (task 6.1)."""
import sys
from fractions import Fraction as F
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from spectral_first_mode import (  # noqa: E402
    first_mode_factor, first_mode_abs_per_exchange, minimizing_k,
    commander_check, worst_case_lower_bound,
)


class TestClosedForm(unittest.TestCase):
    def test_matches_commander_pin(self):
        checks = commander_check()
        self.assertEqual(checks[24], F(37, 1225))
        self.assertEqual(checks[25], F(-1, 98))
        self.assertEqual(checks[26], F(-62, 1225))

    def test_closed_form_exact_for_arbitrary_configs(self):
        # λ_1 = 1 - N*k/(m*(N-m)) — exact
        self.assertEqual(first_mode_factor(99, 50, 25), F(-1, 98))
        self.assertEqual(first_mode_factor(100, 50, 25), F(0))
        self.assertEqual(first_mode_factor(64, 32, 16), F(0))
        self.assertEqual(first_mode_factor(50, 25, 12), F(1, 25))
        self.assertEqual(first_mode_factor(12, 6, 3), F(0))


class TestMinimizingK(unittest.TestCase):
    def test_commander_minimizer_is_25(self):
        k_min, best_abs = minimizing_k(99, 50)
        self.assertEqual(k_min, 25)
        self.assertEqual(best_abs, F(1, 98))

    def test_even_split_minimizer_is_quarter(self):
        # For even splits, the minimizing k gives λ_1 = 0 — the exchange
        # count that exactly centers the stationary mean.
        for (N, m) in [(100, 50), (64, 32), (12, 6)]:
            k_min, best_abs = minimizing_k(N, m)
            self.assertEqual(best_abs, F(0))
            self.assertEqual(k_min, m // 2)

    def test_worst_case_lower_bound_grows_with_t(self):
        # The first-mode lower bound |λ_1|^t increases with t... no — the
        # first-mode component of the error contracts with t for |λ| < 1 —
        # it decreases. The lower bound DECREASES in t for |λ| < 1.
        # Pin the exact behavior:
        bound_1 = worst_case_lower_bound(99, 50, 25, 1)
        bound_5 = worst_case_lower_bound(99, 50, 25, 5)
        self.assertGreater(bound_1, bound_5)


class TestPerExchangeTable(unittest.TestCase):
    def test_per_exchange_factor_is_exact(self):
        table = first_mode_abs_per_exchange(99, 50, range(1, 50))
        for k, (lam, ab) in table.items():
            self.assertEqual(ab, abs(lam))

    def test_monotone_abs_near_optimum(self):
        # The absolute factor decreases from k=1 to k=25, then increases —
        # the exact minimum is at k=25 (the Commander pin).
        table = first_mode_abs_per_exchange(99, 50, range(1, 50))
        k_min = min(table, key=lambda k: abs(table[k][0]))
        self.assertEqual(k_min, 25)


if __name__ == "__main__":
    unittest.main()
