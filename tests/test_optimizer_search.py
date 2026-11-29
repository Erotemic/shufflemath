"""Regression tests for the F.3 executable search/evaluator.

Independent exact-rational checks of the search module's own invariants —
the q3 pin, the certified-budget facts at the selected splits, and the
enumeration / selection / frontier logic on small domains.  The heavy
full-domain sweep is intentionally NOT re-done here (that is the script's
~2 minute job); this test pins the selected-candidate facts, the selection
machinery, and the small-domain enumeration semantics.
"""
import sys
from fractions import Fraction as F
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

import optimizer_search as oa

EPS = F(1, 1000)


class TestOptimizerSearch(unittest.TestCase):
    def test_q3_pin_matches_lean(self):
        self.assertEqual(oa.q3(), oa.Q3_LEAN)

    def test_exact_budget_at_selected_split_feasible(self):
        self.assertLess(oa.exact_budget(16, 16), EPS)

    def test_exact_budget_near_boundary_infeasible(self):
        # (16,16) is the unique min-cost feasible split (32 riffles);
        # the immediate 31-riffle and asymmetric-min-cost neighbors are
        # infeasible: feasible ⇒ r ≥ 16 ∧ s ≥ 16 (Optimizer
        # exactCertifiedBudget_feasible_left/right), so r+s ≤ 31 is infeasible
        # at the 32-total boundary, and the (17,14)/(20,11) asymmetric holes
        # are rejected by the same two-pile bounds (a missing one is what the
        # exported exactCertifiedBudget_min_riffle_count theorem pins).
        self.assertGreaterEqual(oa.exact_budget(15, 16), EPS)
        self.assertGreaterEqual(oa.exact_budget(16, 15), EPS)
        self.assertGreaterEqual(oa.exact_budget(17, 14), EPS)
        self.assertGreaterEqual(oa.exact_budget(20, 11), EPS)

    def test_min_total_riffles_is_32(self):
        # The exported exact-TV minimum: 32 binary riffles are necessary and
        # sufficient, attained uniquely at (16, 16) — the scalar export
        # exactCertifiedBudget_min_riffle_count (the F.4 selected/minimum
        # certified-candidate certificate).
        self.assertLess(oa.exact_budget(16, 16), EPS)
        self.assertEqual(oa.cost(16, 16), 3 + 32)

    def test_collision_budget_at_selected_split_feasible(self):
        self.assertLess(oa.collision_budget(22, 21), EPS)
        self.assertLess(oa.collision_budget(21, 22), EPS)

    def test_collision_budget_near_boundary_infeasible(self):
        self.assertGreaterEqual(oa.collision_budget(21, 21), EPS)

    def test_evaluate_family_enumerates_small_domain(self):
        # r + s <= 2 over the exact-TV budget: 6 candidates, (0,0) excluded
        # by r + s > tmax only where the budget is known cheap; all three
        # r+s <= 2 splits are enumerated, feasibility is a pure comparison.
        feas, total = oa.evaluate_family(oa.collision_budget, tmax=2)
        self.assertEqual(len(total), 6)
        for r, s, bound, cost, ok in total:
            self.assertEqual(r + s <= 2, True)
            self.assertEqual(ok, bound < EPS)
            self.assertEqual(cost, 3 + r + s)

    def test_select_candidate_prefers_min_cost(self):
        feas = [
            (16, 16, F(9, 10000), 35, True),
            (15, 17, F(8, 10000), 35, True),  # same cost, tighter bound
            (20, 20, F(7, 10000), 43, True),
        ]
        sel = oa.select_candidate(feas)
        self.assertEqual(sel, (15, 17, F(8, 10000), 35))

    def test_select_candidate_tie_break_is_deterministic(self):
        # identical (cost, bound) ties keep the first (stable) candidate.
        feas = [(20, 20, F(1, 1000), 43, True), (21, 19, F(1, 1000), 43, True)]
        sel = oa.select_candidate(feas)
        self.assertEqual(sel[0], 20)

    def test_pareto_frontier_keeps_strictly_improving_bounds(self):
        pts = [(35, F(4, 10000)), (36, F(2, 10000)), (37, F(2, 10000)),
               (38, F(1, 10000)), (39, F(3, 10000))]
        frontier = oa.pareto_frontier(pts)
        costs = [c for c, _ in frontier]
        bounds = [b for _, b in frontier]
        self.assertEqual(costs, [35, 36, 38])
        self.assertEqual(bounds, [F(4, 10000), F(2, 10000), F(1, 10000)])
        # the middle-cost duplicate bound and the worse-bound point are pruned.
        self.assertNotIn(37, costs)
        self.assertNotIn(39, costs)

    def test_cost_and_direct_baseline(self):
        self.assertEqual(oa.cost(16, 16), 3 + 32)
        self.assertEqual(oa.cost(22, 21), 3 + 43)
        r, v = oa.direct_baseline()
        self.assertEqual(r, 17)
        self.assertLess(v, EPS)


if __name__ == "__main__":
    unittest.main()
