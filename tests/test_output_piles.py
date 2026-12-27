"""Exhaustive small joint laws, physical routes and the large-deck certificate."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import permutations, product
from math import perm
from pathlib import Path
import unittest

from experiments.human_shuffle.actions import (Action, PlanError, interpret, join_actions, packet_actions,
                                              prefix_actions, split_actions)
from experiments.human_shuffle.observations import sample_table, table_probability
from experiments.human_shuffle.output_piles import project_prefix, sampled_outputs
from experiments.human_shuffle.profile import load_profile

PROFILES = Path(__file__).resolve().parents[1] / "examples/profiles"
REF = load_profile(PROFILES / "reference_constant_time.json")
PRIVATE = load_profile(PROFILES / "private_count_table.json")


class TestOutputs(unittest.TestCase):
    def test_all_draws(self):
        # Two outputs and an unordered reserve. Enumerate all random tickets,
        # including cases in which the first source sends nothing to output 1.
        sizes = (2, 3)
        tables = Counter()
        for tickets in product(range(5), range(4), range(3)):
            it = iter(tickets)
            tables[sample_table(sizes, (2, 1, 2), lambda _: next(it))] += 1
        law = Counter()
        for table, count in tables.items():
            mass = F(count, 60)
            self.assertEqual(table_probability(table), mass)
            run = interpret(REF, split_actions(sizes) + packet_actions(table), 5, expect_final_single_pile=False)
            first, second, reserve = run.final_layout
            self.assertEqual(tuple(map(len, run.final_layout)), (2, 1, 2))
            self.assertEqual(tuple(sum(x < 2 for x in col) for col in (first, second, reserve)), table[0])
            for a, b, order in product(permutations(range(2)), permutations(range(2, 5)), permutations(first)):
                cards = a + b
                law[tuple(cards[i] for i in order + second)] += mass / 24
        self.assertEqual(len(law), perm(5, 3))
        self.assertEqual(set(law.values()), {F(1, perm(5, 3))})

    def test_projection(self):
        # The shuffle of pile 2 matters only through the later shuffle of pile 1.
        steps = split_actions((2, 2, 2, 2))
        steps += [Action("riffle", (1, 7)), Action("riffle", (3, 2)),
                  Action("stack", (0, 1)), Action("riffle", (0, 3))]
        run = interpret(REF, steps + join_actions(3), 8)
        self.assertEqual([a.args for a in prefix_actions(run, 1) if a.kind == "riffle"], [(1, 7), (0, 3)])
        self.assertEqual(prefix_actions(run, 8), tuple(steps + join_actions(3)))

    def test_coalesce_reserve(self):
        table = ((1, 1, 1, 1),) * 4
        steps = split_actions((4,) * 4) + [Action("route_fixed", (table,))]
        steps += [Action("riffle", (i, 2)) for i in range(4)] + join_actions(4)
        run = interpret(REF, steps, 16)
        short = project_prefix(REF, run, 5)
        self.assertEqual(len(short.stochastic_indices), 2)
        self.assertFalse(any(s.action.kind == "route_fixed" for s in short.steps))
        self.assertLess(short.total_seconds, run.total_seconds)
        self.assertEqual(short.final_layout[0][:5], run.final_layout[0][:5])

    def test_500(self):
        result = sampled_outputs(PRIVATE, 500, 100, F(1, 10))
        self.assertEqual(result.passes, 132)
        self.assertLess(result.tv_upper, F(88, 1000))
        self.assertEqual(result.worst_seconds, 546)
        self.assertLessEqual(result.execution.total_seconds, result.worst_seconds)
        self.assertEqual(tuple(map(sum, zip(*result.table))), (50, 50, 400))
        costs = result.execution.breakdown(PRIVATE)
        self.assertEqual(costs['sample'], 5)
        self.assertEqual(sum(costs.values()), result.execution.total_seconds)

    def test_opt_in_and_capacity(self):
        for profile in (REF, replace(PRIVATE, max_storage_piles=12)):
            with self.assertRaises(PlanError):
                sampled_outputs(profile, 500, 100, F(1, 10))
        with self.assertRaises(PlanError):
            interpret(PRIVATE, [Action("sample_counts", ())], 10)
        for n in range(2, 10):
            for k in range(1, n + 1):
                result = sampled_outputs(replace(PRIVATE, max_riffle_cards=2), n, k, F(1, 3))
                self.assertLessEqual(result.execution.total_seconds, result.worst_seconds)


if __name__ == "__main__":
    unittest.main()
