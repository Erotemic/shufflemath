"""Plans for 99 and 100 cards certified by degree (full_piles.py).  The certificate itself needs numpy and minutes:
dev/human_shuffle_planner/two_full_piles.py."""
import unittest
from fractions import Fraction as F
from pathlib import Path

from experiments.human_shuffle.actions import interpret
from experiments.human_shuffle.full_piles import PLANS, plan_full_piles
from experiments.human_shuffle.profile import load_profile

REFERENCE = load_profile(str(Path(__file__).resolve().parents[1] / "examples/profiles/reference_constant_time.json"))


class TestFullPiles(unittest.TestCase):
    def test_plans_are_priced_and_move_every_card_once(self):
        for n in PLANS:
            for inv, passes in ((100, 56), (1000, 74)):
                cost, tv, acts, notes = plan_full_piles(REFERENCE, n, F(1, inv))
                self.assertLessEqual(tv, F(1, inv))
                self.assertEqual(sum(a.args[1] for a in acts if a.kind == "riffle"), passes)
                run = interpret(REFERENCE, acts, n, model="ideal")
                self.assertEqual(run.total_seconds, cost)
                self.assertEqual(sorted(c for pile in run.final_layout for c in pile), list(range(n)))
                self.assertIn("NOT machine-checked", notes[0])

    def test_limits(self):
        self.assertIsNone(plan_full_piles(REFERENCE, 98, F(1, 100)))
        self.assertIsNone(plan_full_piles(REFERENCE, 100, F(1, 10000)))
        self.assertIsNone(plan_full_piles(REFERENCE, 100, F(1, 100), below=F(1)))


if __name__ == "__main__":
    unittest.main()
