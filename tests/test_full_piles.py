"""Plans for 99 and 100 cards certified by degree (full_piles.py).  The certificate itself needs numpy and minutes:
dev/human_shuffle_planner/two_full_piles.py."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path

from experiments.human_shuffle.actions import Action, interpret, route_layout, split_actions
from experiments.human_shuffle.full_piles import PLANS, plan_full_piles
from experiments.human_shuffle.profile import load_profile

REFERENCE = load_profile(str(Path(__file__).resolve().parents[1] / "examples/profiles/reference_constant_time.json"))


class TestFullPiles(unittest.TestCase):
    def test_swap_takes_both_top_packets_first(self):
        for n in PLANS:
            table = ((25, 25), (25, n - 75))
            layout = (tuple(range(50)), tuple(range(50, n)))
            expected = (tuple(range(25)) + tuple(range(50, 75)), tuple(range(25, 50)) + tuple(range(75, n)))
            self.assertEqual(route_layout(layout, table), expected)
            deal = Action("route_fixed", (table,))
            run = interpret(REFERENCE, split_actions((50, n - 50)) + [deal], n, expect_final_single_pile=False)
            self.assertEqual(run.final_layout, expected)
            self.assertEqual(route_layout(expected, table), layout)

    def test_plans_are_priced_and_move_every_card_once(self):
        for n in PLANS:
            for inv, passes, seconds in ((100, 48, 166), (200, 49, 169), (1000, 59, 208),
                                         (1500, 60, 211), (10000, 68, 235)):
                cost, tv, acts, notes = plan_full_piles(REFERENCE, n, F(1, inv))
                self.assertLessEqual(tv, F(1, inv))
                self.assertEqual(cost, seconds)
                if inv == 1000:
                    self.assertEqual([a.args[1] for a in acts if a.kind == "riffle"], [7, 7, 8, 8, 8, 8, 7, 6])
                self.assertEqual(sum(a.args[1] for a in acts if a.kind == "riffle"), passes)
                run = interpret(REFERENCE, acts, n, model="ideal")
                self.assertEqual(run.total_seconds, cost)
                self.assertEqual(sorted(c for pile in run.final_layout for c in pile), list(range(n)))
                self.assertIn("NOT machine-checked", notes[0])

    def test_larger_capacity_still_prices_the_actual_piles(self):
        handling = {op: cost for op, cost in REFERENCE.costs_constant.items() if op != "riffle"}
        profile = replace(REFERENCE, max_riffle_cards=60, costs_constant=handling, costs_formula={"riffle": "s/10"})
        cost, _, _, _ = plan_full_piles(profile, 99, F(1, 1000))
        self.assertEqual(cost, 31 + F(30 * 50 + 29 * 49, 10))

    def test_limits(self):
        self.assertIsNone(plan_full_piles(replace(REFERENCE, max_riffle_cards=49), 99, F(1, 100)))
        self.assertIsNone(plan_full_piles(REFERENCE, 98, F(1, 100)))
        self.assertIsNone(plan_full_piles(REFERENCE, 100, F(1, 20000)))
        self.assertIsNone(plan_full_piles(REFERENCE, 100, F(1, 100), below=F(1)))


if __name__ == "__main__":
    unittest.main()
