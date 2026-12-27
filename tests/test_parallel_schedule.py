from fractions import Fraction as F
from itertools import product
from pathlib import Path
import unittest

from experiments.human_shuffle.actions import Action, interpret, join_actions, split_actions
from experiments.human_shuffle.profile import load_profile
from experiments.human_shuffle.output_piles import sampled_outputs
from experiments.human_shuffle.schedule import schedule

PROFILES = Path(__file__).resolve().parents[1] / "examples/profiles"
REF = load_profile(PROFILES / "reference_constant_time.json")


def batch(counts):
    actions = split_actions([3] * len(counts))
    actions += [Action("riffle", (i, r)) for i, r in enumerate(counts)]
    return interpret(REF, actions + join_actions(len(counts)), 3 * len(counts))


class TestSchedule(unittest.TestCase):
    def test_bounds_vs_every_assignment(self):
        for counts in ((1,), (2, 2, 2, 2, 2), (7, 6, 3, 3, 1), (2, 6, 7, 2)):
            run = batch(counts)
            for players, fee in product(range(1, 4), (F(0), F(3, 2), F(99))):
                best = min(max(sum(3*r for r, j in zip(counts, who) if j == i) for i in range(players))
                           + fee * sum(j != 0 for j in who) for who in product(range(players), repeat=len(counts)))
                plan = schedule(run, players, fee)
                self.assertEqual(plan.serial_handling, 4 * (len(counts) - 1))
                self.assertLessEqual(plan.lower, best + plan.serial_handling)
                self.assertLessEqual(best + plan.serial_handling, plan.seconds)
                self.assertLessEqual(plan.seconds, run.total_seconds)
                if len(set(counts)) == 1:
                    self.assertEqual(plan.seconds, best + plan.serial_handling)
                piles = [j for group in plan.rounds[0].assignments for j in group]
                self.assertEqual(sorted(piles), list(range(len(counts))))

    def test_same_pile_stays_with_one_player(self):
        actions = [Action("cut", (0, 4)), Action("riffle", (0, 2)), Action("riffle", (1, 3)),
                   Action("riffle", (0, 4)), Action("stack", (1, 0)), Action("riffle", (0, 2))]
        run = interpret(REF, actions, 8)
        plan = schedule(run, 3)
        self.assertEqual([r.shuffle for r in plan.rounds], [18, 6])
        self.assertEqual(plan.seconds, 28)
        self.assertEqual(schedule(run, 1).seconds, run.total_seconds)
        with self.assertRaises(ValueError):
            schedule(run, 0)

    def test_five_players(self):
        run = sampled_outputs(load_profile(PROFILES / "private_count_table.json"), 500, 100, F(1, 10)).execution
        plan = schedule(run, 5, F(2))
        self.assertEqual(plan.seconds, plan.lower)
        self.assertEqual(plan.seconds, run.total_seconds - 279)
        self.assertLessEqual(plan.seconds, 267)


if __name__ == "__main__":
    unittest.main()
