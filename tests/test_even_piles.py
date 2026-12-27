"""Independent dimension counts, table boundaries, and replay of the no-filler rule."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path
import unittest

from experiments.human_shuffle.actions import PlanError
from experiments.human_shuffle.even_piles import plan_even, simple_rule
from experiments.human_shuffle.profile import load_profile
from experiments.human_shuffle.routing import balanced_overlap, balanced_sizes
from experiments.literature_model_checks import chain
from experiments.human_shuffle.repeated_routes import dimension_floor, repeated_chi2


REF = load_profile(Path(__file__).resolve().parents[1] / "examples/profiles/reference_constant_time.json")


class TestEvenPiles(unittest.TestCase):
    def test_dimension_floor_by_branching(self):
        # Count standard tableaux by adding a final box at every possible corner.
        counts = {(): 1}
        for n in range(1, 22):
            next_counts = Counter()
            for shape, count in counts.items():
                for i, length in enumerate((*shape, 0)):
                    if i == 0 or shape[i-1] > length:
                        next_counts[shape[:i] + (length+1,) + shape[i+1:]] += count
            counts = next_counts
            if n >= 4:
                for shape, count in counts.items():
                    k = min(n // 2, n - shape[0])
                    if k:
                        self.assertLessEqual(dimension_floor(n, len(shape), k), count)

    def test_two_piles_against_exact_exchange(self):
        # Check the regime where the tail and degree bounds beat one deal.
        for n in (52, 99, 100):
            sizes = balanced_sizes(n, 50)
            table = balanced_overlap(sizes)
            tv = chain(n, sizes[0], table[0][1], 4)
            for r in (2, 3, 4):
                chi = repeated_chi2(table, r)
                self.assertLess(chi, F(1, 100))
                self.assertLessEqual(4 * tv[r]**2, chi)

    def test_margins_and_inputs(self):
        for table in (((1, 2), (1, 1)), ((2, 1), (1,)), ((-1, 3), (3, -1)), ((4, 0), (0, 0))):
            with self.assertRaises(ValueError):
                repeated_chi2(table, 2)
        with self.assertRaises(ValueError):
            repeated_chi2(((1, 1), (1, 1)), 0)
        for n in (100, 1001):
            with self.assertRaises(PlanError):
                simple_rule(n, F(1, 10))

    def test_printed_rule(self):
        for n, deals in ((101, 2), (315, 2), (350, 2), (351, 3), (801, 3), (850, 3), (851, 4), (1000, 4)):
            for denom, passes in ((3, 11), (10, 13)):
                plan = simple_rule(n, F(1, denom))
                self.assertEqual((plan.deals, plan.passes), (deals, passes))
                self.assertLessEqual(plan.tv_upper, F(99655 if denom == 10 else 293785, 10**6))
                p = len(plan.sizes)
                self.assertEqual(tuple(map(sum, zip(*plan.table))), plan.sizes)
                self.assertEqual(sum(plan.sizes), n)
                self.assertEqual(p, (n + 49) // 50)
                # The cursor for extra cards carries across rows and restarts on each deal.
                cursor = 0
                for size, row in zip(plan.sizes, plan.table):
                    q, left = divmod(size, p)
                    self.assertEqual(row, tuple(q + ((i-cursor) % p < left) for i in range(p)))
                    cursor = (cursor + left) % p

    def test_search_and_replay(self):
        for n, p, r, d, cost in ((150, 3, 11, 2, 361), (300, 6, 12, 2, 958), (503, 11, 12, 3, 3244)):
            plan, run = plan_even(REF, n, F(1, 10))
            self.assertEqual((len(plan.sizes), plan.passes, plan.deals), (p, r, d))
            self.assertEqual(run.total_seconds, cost)
            self.assertEqual(len(run.stochastic_indices), p*(d+1))
            self.assertEqual(len(run.final_layout[0]), n)
            self.assertEqual(max(len(step.layout_after) for step in run.steps), 2*p)
            self.assertEqual({step.action.kind for step in run.steps}, {"riffle", "stack", "cut"})
            self.assertLessEqual(cost, simple_rule(n, F(1, 10)).play(REF).total_seconds)
            with self.assertRaises(PlanError):
                plan.play(replace(REF, max_storage_piles=2*p-1))
        with self.assertRaises(PlanError):
            plan_even(REF, 150, F(1, 10), max_deals=1)


if __name__ == "__main__":
    unittest.main()
