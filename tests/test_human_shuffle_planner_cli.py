"""H4 acceptance tests: planner status vocabulary + CLI."""
import json
import os
import subprocess
import sys
import unittest
from dataclasses import replace
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle.planner import plan
from experiments.human_shuffle.actions import interpret, flat_deck
from experiments.human_shuffle.profile import ProfileError, load_profile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROFILE = os.path.join(REPO, "examples", "profiles",
                       "reference_constant_time.json")
CLI = os.path.join(REPO, "experiments", "human_shuffle_plan.py")


class TestPlanner(unittest.TestCase):
    def setUp(self):
        self.prof = load_profile(PROFILE)

    def test_n1_optimal_trivial(self):
        res = plan(self.prof, 1, F(1, 1000))
        self.assertEqual(res.status, "OPTIMAL")
        self.assertEqual(res.incumbent_seconds, F(0))
        self.assertTrue(res.excluded)

    def test_n5_exact_optimal(self):
        res = plan(self.prof, 5, F(2, 3))
        self.assertEqual(res.status, "OPTIMAL")
        self.assertTrue(res.exact_oracle)
        self.assertEqual(res.incumbent_seconds, F(6))
        self.assertEqual(res.tv_upper, F(929, 2560))
        self.assertEqual(res.gap, F(0))
        # The reported action list re-executes to the same cost.
        ex = interpret(self.prof, res.actions, 5)
        self.assertEqual(ex.total_seconds, F(6))

    def test_n6_bounded_with_clipped_masses(self):
        res = plan(self.prof, 6, F(1, 100), r_max=8)
        self.assertEqual(res.status, "BOUNDED")
        # The exact single-pile pass count (8 whole-deck GSR passes, 24 s,
        # exact TV 17107658349/2199023255552) beats the loose-q family
        # search. The minimum is 24 s without a cut. Clipped masses force
        # three passes with a cut and a stack (13 s).
        self.assertEqual(res.incumbent_seconds, F(24))
        self.assertEqual(res.lower_bound_seconds, F(13))
        self.assertIn("clipped GSR masses", res.lower_bound_source)
        self.assertEqual(res.tv_upper, F(17107658349, 2199023255552))
        self.assertGreater(res.gap, 0)
        # Incumbent executes end-to-end.
        ex = interpret(self.prof, res.actions, 6)
        self.assertEqual(ex.total_seconds, F(24))
        self.assertEqual(sorted(flat_deck(ex.final_layout)), list(range(6)))

    def test_randomized_model_needs_enabled_profile(self):
        with self.assertRaises(ProfileError):
            plan(self.prof, 50, F(1, 100), model="randomized_counts")

    def test_randomized_model_bounded(self):
        import dataclasses
        prof = dataclasses.replace(self.prof, randomized_counts_enabled=True)
        res = plan(prof, 8, F(1, 4), model="randomized_counts", r_max=20)
        self.assertIn(res.status, ("OPTIMAL", "BOUNDED"))
        self.assertIsNone(res.lower_bound_seconds)  # support bounds N/A
        # The action list (canonical balanced-table realization) executes
        # end-to-end; the reported incumbent cost is the protocol EXPECTED
        # seconds under the count law, which may differ from the canonical
        # realization's exact cost (declared linearization).
        ex = interpret(prof, res.actions, 8, model="randomized_counts")
        self.assertEqual(sorted(flat_deck(ex.final_layout)), list(range(8)))
        self.assertGreater(res.incumbent_seconds, 0)

    def test_carrying_may_be_free(self):
        free = replace(self.prof, costs_constant={**self.prof.costs_constant, "move_chunk": F(0)})
        with self.assertRaises(ProfileError):
            replace(self.prof, costs_constant={**self.prof.costs_constant, "cut": F(0)})
        for n in (4, 6):
            r, paid = (plan(p, n, F(1, 10), proved=False) for p in (free, self.prof))
            self.assertLessEqual(r.incumbent_seconds, paid.incumbent_seconds)
            self.assertLessEqual(r.lower_bound_seconds, r.incumbent_seconds)

    def test_trivial_eps_one(self):
        res = plan(self.prof, 6, F(1), r_max=4)
        self.assertIn(res.status, ("OPTIMAL", "BOUNDED"))
        self.assertLessEqual(res.tv_upper, F(1))

    def test_json_roundtrip(self):
        res = plan(self.prof, 5, F(2, 3))
        doc = res.to_json()
        self.assertEqual(doc["status"], "OPTIMAL")
        self.assertEqual(json.loads(json.dumps(doc))["gap"], "0")


class TestCli(unittest.TestCase):
    def test_cli_optimal_exit_zero(self):
        proc = subprocess.run(
            [sys.executable, CLI, "--n", "5", "--epsilon", "2/3",
             "--unproved", "--profile", PROFILE],
            capture_output=True, text=True, timeout=300)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        doc = json.loads(proc.stdout)
        self.assertEqual(doc["status"], "OPTIMAL")
        self.assertEqual(doc["incumbent_seconds"], "6")

    def test_cli_instructions_output(self):
        proc = subprocess.run(
            [sys.executable, CLI, "--n", "5", "--epsilon", "2/3",
             "--unproved", "--profile", PROFILE, "--output", "instructions"],
            capture_output=True, text=True, timeout=300)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("status: OPTIMAL", proc.stdout)
        self.assertIn("instructions:", proc.stdout)
        for part in ("time by kind: riffle 6 s", "X = 1.00", "the plan rests on: the exact law",
                     "the lower bound rests on: search of every legal script", "Riffle pile 1 (5 cards)"):
            self.assertIn(part, proc.stdout)

    def test_cli_json_has_everything(self):
        proc = subprocess.run(
            [sys.executable, CLI, "--n", "52", "--epsilon", "1/100", "--unproved", "--profile", PROFILE],
            capture_output=True, text=True, timeout=300)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        doc = json.loads(proc.stdout)
        self.assertEqual(F(doc["ratio"]), F(doc["incumbent_seconds"]) / F(doc["lower_bound_seconds"]))
        self.assertEqual(sum(map(F, doc["breakdown"].values())), F(doc["incumbent_seconds"]))
        self.assertIn("not in Lean", doc["backing"]["plan"])
        self.assertIn("Lean theorem", doc["backing"]["lower_bound"])
        self.assertIn("48 to new pile 1, 2 to new pile 2", " ".join(doc["instructions"]))

    def test_cli_rejects_bad_epsilon(self):
        proc = subprocess.run(
            [sys.executable, CLI, "--n", "5", "--epsilon", "0",
             "--unproved", "--profile", PROFILE],
            capture_output=True, text=True, timeout=60)
        self.assertNotEqual(proc.returncode, 0)


if __name__ == "__main__":
    unittest.main()