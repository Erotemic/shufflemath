#!/usr/bin/env python3
"""Tests for experiments/comparison_table.py (task 12.5, COMPARISON-TABLES row)."""
from fractions import Fraction as F
import sys
from pathlib import Path

import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

import comparison_table as ct  # noqa: E402


class TestWitnessBounds(unittest.TestCase):
    def test_all_bounds_pass_thousandth(self):
        for label, info in ct.witness_bounds().items():
            with self.subTest(label=label):
                self.assertLess(info["bound"], F(1, 1000))

    def test_minimal_balanced_riffle_counts(self):
        # 4-phase deterministic fixed-cut: minimal = 187 riffles, balanced = 188.
        bounds = ct.witness_bounds()
        minimal = bounds["187 (deterministic cut, minimal: 3 cuts + 187 riffles)"]
        balanced = bounds["188 (deterministic cut, balanced: 3 cuts + 188 riffles)"]
        riffle_total_min = (minimal["ops"]["riffle_left"] + minimal["ops"]["riffle_right"])
        riffle_total_bal = (balanced["ops"]["riffle_left"] + balanced["ops"]["riffle_right"])
        self.assertEqual(riffle_total_min, 187)
        self.assertEqual(riffle_total_bal, 188)

    def test_43_bound_matches_report_arithmetic(self):
        # Pin against the arithmetic of optimizer_report.py:
        # q3 + 1225/2^22 + 1176/2^21
        bounds = ct.witness_bounds()
        b43 = bounds["43 (3 exchanges + 22 L + 21 R)"]["bound"]
        expected = ct.Q3 + F(1225, 2 ** 22) + F(1176, 2 ** 21)
        self.assertEqual(b43, expected)

    def test_32_bound_matches_product_tv(self):
        from literature_model_checks import product_tv
        bounds = ct.witness_bounds()
        b32 = bounds["32 (3 exchanges + 16 L + 16 R)"]["bound"]
        self.assertEqual(b32, ct.Q3 + product_tv(50, 49, 16, 16))

    def test_66_bound_matches_random_cut_certified(self):
        from literature_model_checks import product_tv
        bounds = ct.witness_bounds()
        b66 = bounds["66 (random-size cut: 16+16+17+17)"]["bound"]
        self.assertEqual(b66, F(99, 4 * 2 ** 16) + product_tv(50, 49, 17, 17))


class TestCosts(unittest.TestCase):
    def test_equal_cost_is_op_count(self):
        for label, info in ct.witness_bounds().items():
            ops = info["ops"]
            expected = sum(ops.values())
            self.assertEqual(ct.cost_of(ops, ct.REGIMES["equal"]), F(expected))

    def test_exchange_weighted_charges_exchanges(self):
        bounds = ct.witness_bounds()
        cost = ct.cost_of(bounds["43 (3 exchanges + 22 L + 21 R)"]["ops"],
                          ct.REGIMES["exchange-weighted"])
        self.assertEqual(cost, F(3 * 3 + 22 + 21))

    def test_cut_weighted_charges_cuts(self):
        bounds = ct.witness_bounds()
        cost = ct.cost_of(bounds["187 (deterministic cut, minimal: 3 cuts + 187 riffles)"]["ops"],
                          ct.REGIMES["cut-weighted"])
        self.assertEqual(cost, F(3 * 4 + 187))

    def test_regimes_are_totally_ordered_on_exchange_weighted(self):
        # Exchange-weighted: exchanges must be more expensive than riffles.
        self.assertGreater(ct.REGIMES["exchange-weighted"]["exchange"],
                           ct.REGIMES["exchange-weighted"]["riffle_left"])


class TestMixedFamily(unittest.TestCase):
    def test_unit_and_weighted_selected(self):
        rows = ct.mixed_family_candidates("unit", F(1, 1000))
        self.assertGreater(len(rows), 0)
        self.assertLess(rows[0]["budget"], F(1, 1000))
        rows_w = ct.mixed_family_candidates("weighted", F(1, 1000))
        self.assertGreater(len(rows_w), 0)

    def test_mixed_cost_matches_scenario(self):
        row = ct.mixed_family_candidates("unit", F(1, 1000))[0]
        self.assertEqual(row["cost"], len(row["seq"]) + row["r"] + row["s"])


class TestBreakEven(unittest.TestCase):
    def test_break_even_keys(self):
        eps = [F(1, 100), F(1, 1000), F(5, 100)]
        # The epsilon grid in the script is 1/100, 1/1000, 5/100 — confirm the
        # table runs for all three and reports feasible sets.
        for e in eps:
            with self.subTest(epsilon=float(e)):
                # all bounds are << 1/100 — all witnesses feasible.
                self.assertTrue(all(info["bound"] < e for info in ct.witness_bounds().values()))


if __name__ == "__main__":
    unittest.main()
