#!/usr/bin/env python3
"""Tests for the production mixed-k search evaluator.

The tests pin the mixed-k domain enumeration (7,744 production candidates /
1,116 non-Commander candidates), the exact selected candidates under the two
cost scenarios, and the scenario-preference flip — the properties the
acceptance matrix requires (enumeration coverage, feasibility, min cost,
Pareto comparison that changes across scenarios).  These are integration
tests of the exact-computation evaluator (NOT Lean theorems); the certified
semantics live in Shufflemath/FiniteDeck/MixedOptimizer.lean and MixedChain.lean.
"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

import optimizer_mixed_search as osm  # noqa: E402
from bernoulli_laplace import protocol_distance  # noqa: E402
from literature_model_checks import fixed_exchange_tv  # noqa: E402


class TestDomainEnumeration(unittest.TestCase):
    def test_production_domain_size(self):
        domain = osm.enumerate_domain((24, 25, 26), 4, 16, 23, 16, 23)
        # 121 ordered sequences (lengths 0..4 over 3 sizes) x 64 rectangle cells
        self.assertEqual(len(domain), 121 * 64)

    def test_small_domain_size(self):
        domain = osm.enumerate_domain((2, 3), 4, 12, 17, 12, 17)
        # 31 ordered sequences x 36 rectangle cells
        self.assertEqual(len(domain), 31 * 36)

    def test_closed_form_product(self):
        seqs = osm.ordered_sequences((24, 25, 26), 4)
        self.assertEqual(len(seqs), 1 + 3 + 9 + 27 + 81)


class TestProductionEvaluation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows_unit, cls.best_unit = osm.evaluate(
            99, 50, (24, 25, 26), 4, 16, 23, 16, 23, "unit")
        cls.rows_weighted, cls.best_weighted = osm.evaluate(
            99, 50, (24, 25, 26), 4, 16, 23, 16, 23, "weighted")

    def test_feasible_set_nonempty(self):
        self.assertGreater(len(self.rows_unit), 0)
        self.assertGreater(len(self.rows_weighted), 0)

    def test_unit_scenario_selection(self):
        self.assertEqual(self.best_unit["seq"], (25, 25, 25))
        self.assertEqual((self.best_unit["r"], self.best_unit["s"]), (16, 16))
        self.assertLess(self.best_unit["budget"], osm.EPS)

    def test_weighted_scenario_selection(self):
        self.assertEqual(self.best_weighted["seq"], (24, 24, 24))
        self.assertEqual((self.best_weighted["r"], self.best_weighted["s"]), (16, 16))
        self.assertLess(self.best_weighted["budget"], osm.EPS)

    def test_scenarios_change_preferred_candidate(self):
        self.assertNotEqual((self.best_unit["seq"], self.best_unit["r"], self.best_unit["s"]),
                            (self.best_weighted["seq"], self.best_weighted["r"], self.best_weighted["s"]))


class TestNonCommanderExample(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows_unit, cls.best_unit = osm.evaluate(
            12, 6, (2, 3), 4, 12, 17, 12, 17, "unit")
        cls.rows_weighted, cls.best_weighted = osm.evaluate(
            12, 6, (2, 3), 4, 12, 17, 12, 17, "weighted")

    def test_feasible_set_nonempty(self):
        self.assertGreater(len(self.rows_unit), 0)
        self.assertGreater(len(self.rows_weighted), 0)

    def test_scenarios_change_preferred_candidate(self):
        self.assertNotEqual((self.best_unit["seq"], self.best_unit["r"], self.best_unit["s"]),
                            (self.best_weighted["seq"], self.best_weighted["r"], self.best_weighted["s"]))


class TestConsistencyWithIndependentOracles(unittest.TestCase):
    def test_chain_distance_matches_fixed_exchange_oracle(self):
        # The state-carrying reduced-chain TV for 3x25 equals the independent
        # oracle (`fixed_exchange_tv`), exactly.
        self.assertEqual(protocol_distance(99, 50, [25, 25, 25]),
                         fixed_exchange_tv(99, 50, 25, 3))

    def test_cost_scenarios_are_defined(self):
        self.assertEqual(
            osm.SCENARIOS["unit"]((24, 25, 26), 16, 16), len((24, 25, 26)) + 32)
        self.assertEqual(
            osm.SCENARIOS["weighted"]((24, 25, 26), 16, 16),
            2 * 3 + (24 + 25 + 26) + 32)


if __name__ == "__main__":
    unittest.main()
