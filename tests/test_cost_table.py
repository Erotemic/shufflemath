"""Tests for the user-supplied cost-table module (R4, standard §6)."""
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))
from cost_table import (  # noqa: E402
    CostTableError, validate_cost_table, candidate_cost, candidate_cost_interval,
    steps_estimate_seconds,
)


def _table():
    return validate_cost_table({
        "name": "test-costs",
        "unit": "seconds",
        "costs": {
            "setup": 1,
            "exchange": 2,
            "left_riffle": 0.5,
            "right_riffle": 0.5,
            "finish": 1,
            "transition": 0.25,
        },
        "uncertainty": {"exchange": [0.5, 1.5], "setup": [0, 1]},
    })


class TestValidation(unittest.TestCase):
    def test_valid_table(self):
        t = _table()
        self.assertEqual(t["name"], "test-costs")
        self.assertEqual(t["unit"], "seconds")
        self.assertEqual(t["costs"]["exchange"], F(2))

    def test_rejects_unknown_action(self):
        with self.assertRaises(CostTableError):
            validate_cost_table({"name": "x", "unit": "s",
                                 "costs": {"bogus": 1}})

    def test_rejects_missing_name_unit(self):
        with self.assertRaises(CostTableError):
            validate_cost_table({"unit": "s", "costs": {"setup": 1}})
        with self.assertRaises(CostTableError):
            validate_cost_table({"name": "x", "costs": {"setup": 1}})

    def test_rejects_negative_and_empty_costs(self):
        with self.assertRaises(CostTableError):
            validate_cost_table({"name": "x", "unit": "s",
                                 "costs": {"setup": -1}})
        with self.assertRaises(CostTableError):
            validate_cost_table({"name": "x", "unit": "s", "costs": {}})

    def test_rejects_bad_uncertainty(self):
        with self.assertRaises(CostTableError):  # lo > hi
            validate_cost_table({"name": "x", "unit": "s",
                                 "costs": {"exchange": 1},
                                 "uncertainty": {"exchange": [2, 1]}})
        with self.assertRaises(CostTableError):  # unknown action
            validate_cost_table({"name": "x", "unit": "s",
                                 "costs": {"setup": 1},
                                 "uncertainty": {"nope": [0, 1]}})


class TestCostSemantics(unittest.TestCase):
    def test_exact_total(self):
        t = _table()
        # setup 1 + 3 exchanges * 2 + 4 left riffles * 0.5 + 4 right riffles * 0.5
        # + finish 1 + 6 transitions * 0.25
        self.assertEqual(candidate_cost(t, 3, 4, 4, 7),
                         F(1) + 3 * F(2) + 4 * F(1, 2) + 4 * F(1, 2) + F(1) + 6 * F(1, 4))

    def test_interval_propagation(self):
        t = _table()
        lo, hi = candidate_cost_interval(t, 3, 4, 4, 7)
        self.assertEqual(lo, F(8))
        self.assertEqual(hi, F(12))
        self.assertLessEqual(lo, hi)

    def test_per_step_estimates_align_with_steps(self):
        t = _table()
        est = steps_estimate_seconds(t, 2, 3, 3, [
            ("setup", 1), ("exchange", 2), ("left_riffle", 3),
            ("right_riffle", 3), ("finish", 1),
        ])
        self.assertEqual(est[0], ("setup", F(1)))
        self.assertEqual(est[1], ("exchange", F(4)))
        self.assertEqual(est[2], ("left_riffle", F(3, 2)))
        self.assertEqual(est[3], ("right_riffle", F(3, 2)))
        self.assertEqual(est[4], ("finish", F(1)))


if __name__ == "__main__":
    unittest.main()
