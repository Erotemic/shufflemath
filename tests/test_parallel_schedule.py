from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import unittest

from experiments.human_shuffle.actions import Action, interpret, join_actions, split_actions
from experiments.human_shuffle.profile import load_profile
from experiments.human_shuffle.output_piles import sampled_outputs
from experiments.human_shuffle.proved import catalogue, on_row
from experiments.human_shuffle.schedule import schedule

PROFILES = Path(__file__).resolve().parents[1] / "examples/profiles"
REF = load_profile(PROFILES / "reference_constant_time.json")


def batch(counts, profile=REF):
    actions = split_actions([3] * len(counts))
    actions += [Action("riffle", (i, r)) for i, r in enumerate(counts)]
    return interpret(profile, actions + join_actions(len(counts)), 3 * len(counts))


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

    def test_grid_columns(self):
        for denom, passes, alone, expected in (
                (3, [11] + [10]*6, 6406, 3237),
                (10, [13] + [11]*6, 6904, 3336),
                (1000, [15, 13] + [17]*5 + [12, 11], 11020, 4780)):
            entry = next(t for t in catalogue() if t.cards == 1000 and t.eps == F(1, denom))
            actions = list(on_row(entry.script, entry.cards))
            if denom == 1000:
                # Thousand.grid_plan uses the eight catalogue routes, with
                # fifteen passes on all twenty piles in the first phase.
                first = next(i for i, a in enumerate(actions) if a.kind == "riffle")
                for j in range(20):
                    self.assertEqual(actions[first+j].kind, "riffle")
                    actions[first+j] = Action("riffle", (j, 15))
            run = interpret(REF, actions, entry.cards)
            plan = schedule(run, 5, F(2))
            self.assertEqual((run.total_seconds, plan.seconds, plan.lower), (alone, expected, expected))
            self.assertEqual(len(plan.rounds), len(passes))
            for phase, (group, r) in enumerate(zip(plan.rounds, passes)):
                counts = [r - (denom == 3 and phase == 2 and i >= 14) for i in range(20)]
                self.assertEqual([a.args for a in actions[group.first:group.last+1]], list(enumerate(counts)))
                columns = 3 * max(sum(counts[j::5]) for j in range(5)) + 16 * 2
                self.assertEqual(columns, group.lower)

    def test_fractional_duration(self):
        for cost in (F(5, 7), F(3, 2)):
            profile = replace(REF, costs_constant={**REF.costs_constant, "riffle": cost})
            group = schedule(batch([2, 2, 1], profile=profile), 2).rounds[0]
            self.assertEqual(group.lower, 3 * cost)
            self.assertEqual(group.shuffle, group.lower)


if __name__ == "__main__":
    unittest.main()
