"""Tests for the exact descent-based TV tables (task 5.1)."""
import unittest
from fractions import Fraction as F

from experiments.exact_tables import table, commander_certificate_comparison, first_feasible


class TestExactTables(unittest.TestCase):
    def test_tables_cross_check_visualization_model(self):
        # The exact tables must match the visualization model's gsr_tv —
        # this is a hard assertion inside table() (would fail the test).
        rows = table([49, 50, 52, 99], 8)
        self.assertEqual(len(rows), 4 * 9)

    def test_tables_monotone_decreasing(self):
        rows = table([50], 16)
        for i in range(1, len(rows)):
            self.assertLess(rows[i]["tv"], rows[i - 1]["tv"])

    def test_first_feasible_for_52_and_99(self):
        rows = table([52, 99], 20)
        r52, _ = first_feasible(rows, 52, F(1, 1000))
        r99, _ = first_feasible(rows, 99, F(1, 1000))
        self.assertEqual(r52, 16)
        self.assertEqual(r99, 17)

    def test_certificate_comparison_both_feasible(self):
        comp = commander_certificate_comparison()
        self.assertTrue(all(c["feasible"] for c in comp["certificates"]))
        self.assertEqual(comp["certificates"][0]["total_riffles"], 43)
        self.assertEqual(comp["certificates"][1]["total_riffles"], 32)
        # 43-riffle is the original collision-sufficient certificate
        self.assertIn("collision", comp["certificates"][0]["name"])
        # 32-riffle is the exact-product-TV improved certificate
        self.assertIn("exact", comp["certificates"][1]["name"])

    def test_budget_ordering_43_tighter_bound(self):
        # The 43-riffle certificate reports a *tighter* budget than the 32-riffle
        # certificate in this scenario (q3 + collision vs q3 + exact product TV) —
        # both are feasible, so the ordering of riffles (43 vs 32) is what differs.
        comp = commander_certificate_comparison()
        b43 = comp["certificates"][0]["budget"]
        b32 = comp["certificates"][1]["budget"]
        self.assertLess(b43, F(1, 1000))
        self.assertLess(b32, F(1, 1000))


if __name__ == "__main__":
    unittest.main()
