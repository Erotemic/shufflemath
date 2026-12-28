"""Lean accepts the planner's answers and rejects tampered ones."""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from experiments.human_shuffle.actions import Action, interpret
from experiments.human_shuffle.lean_check import _formula, check, statement
from experiments.human_shuffle.planner import plan
from experiments.human_shuffle.profile import load_profile
from experiments.human_shuffle.schedule import schedule

PROFILE = str(ROOT / "examples/profiles/reference_constant_time.json")
CLI = str(ROOT / "experiments/human_shuffle_plan.py")
REFERENCE = load_profile(PROFILE)
SIZED = load_profile(str(ROOT / "examples/profiles/size_dependent_example.json"))


def swap(actions, at, new):
    return actions[:at] + (new,) + actions[at + 1:]


@unittest.skipUnless(shutil.which("lake"), "needs Lean")
class TestLeanCheck(unittest.TestCase):
    def test_shared_time(self):
        result = plan(REFERENCE, 99, F(1, 10), proved=True)
        run = interpret(REFERENCE, result.actions, 99)
        shared = schedule(run, 2, F(2))
        self.assertEqual(shared.seconds, 91)
        first, *rest = shared.rounds
        def change(**kwargs):
            return replace(shared, rounds=(replace(first, **kwargs), *rest))

        cases = [
            shared,
            change(assignments=((0,), (0,))),
            change(assignments=((0,),)),
            change(first=0),
            change(shuffle=first.shuffle - 1),
            change(handling=0),
            replace(shared, players=1),
            replace(shared, serial_handling=0),
        ]
        def verify(entry):
            return check(REFERENCE, result, parallel=entry, handoff=F(2))

        with ThreadPoolExecutor(4) as pool:
            for i, (accepted, said) in enumerate(pool.map(verify, cases)):
                self.assertEqual(accepted, i == 0, (i, said[:1500]))
                if i:
                    self.assertIn("error", said)

    def test_shared_cli(self):
        run = subprocess.run([sys.executable, CLI, "--n", "100", "--epsilon", "1/3",
                              "--profile", PROFILE, "--output", "instructions",
                              "--players", "2", "--handoff", "3/2"],
                             capture_output=True, text=True, timeout=600)
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("apply to one player", run.stdout)
        self.assertIn("Lean checked the pile assignments", run.stdout)
        self.assertIn("167/2 s with 2 players", run.stdout)
        self.assertIn("Player 2 takes pile 2", run.stdout)
        self.assertNotIn("Any assignment", run.stdout)

    def test_accepts_right_answers_and_no_others(self):
        r = plan(REFERENCE, 52, F(1, 100), proved=True)
        acts = r.actions
        self.assertEqual((acts[0], acts[1]), (Action("cut", (0, 50)), Action("riffle", (0, 6))))
        hand = plan(REFERENCE, 50, F(1, 100), proved=True)
        self.assertEqual(hand.actions, (Action("riffle", (0, 13)),))
        free = replace(REFERENCE, costs_constant={**REFERENCE.costs_constant, "move_chunk": F(1, 2), "riffle": F(5, 2)})
        overlap = plan(REFERENCE, 60, F(1, 10), proved=True)
        ordered = plan(REFERENCE, 99, F(1, 3), proved=True)
        self.assertEqual(ordered.actions[9], Action("riffle", (1, 6)))
        # Four seconds for 50 cards, three for 49. The shorter batch belongs on A.
        priced = load_profile(str(ROOT / "examples/profiles/two_riffle_speeds.json"))
        cheaper = plan(priced, 99, F(1, 3), proved=True)
        self.assertEqual((cheaper.lower_bound_seconds, cheaper.incumbent_seconds), (53, 151))
        self.assertEqual([a.args[1] for a in cheaper.actions if a.kind == "riffle"], [5, 5, 6, 7, 7, 7])
        interior = replace(priced, costs_formula={"riffle": "min(3, max(2, 2 + (s-17)*(s-17)))"})
        hidden = plan(interior, 99, F(1, 3), proved=True)
        self.assertEqual((hidden.lower_bound_seconds, hidden.incumbent_seconds), (42, 133))
        whole = replace(REFERENCE, max_riffle_cards=100)
        cases = {
            "whole deck with support bound": (whole, plan(whole, 100, F(1, 10), proved=True), True),
            "extra pass on cheaper pile": (priced, cheaper, True),
            "cheapest pass at 17 cards": (interior, hidden, True),
            "excess lower bound at variable prices": (
                priced, replace(cheaper, lower_bound_seconds=F(54)), False),
            "ordered packets": (REFERENCE, ordered, True),
            "five in the middle, price adjusted": (
                REFERENCE, replace(ordered, actions=swap(ordered.actions, 9, Action("riffle", (1, 5))),
                                   incumbent_seconds=F(130)), False),
            "five cuts": (REFERENCE, plan(REFERENCE, 99, F(1, 10), proved=True), True),
            "packet coverage": (REFERENCE, plan(REFERENCE, 200, F(1, 3), proved=True), True),
            "three cuts": (REFERENCE, plan(REFERENCE, 60, F(1, 100), proved=True), True),
            "two hands": (REFERENCE, plan(REFERENCE, 75, F(1, 10), proved=True), True),
            "full hand and resting packet": (REFERENCE, overlap, True),
            "overlap, a riffle less": (REFERENCE, replace(overlap, actions=swap(overlap.actions, 1, Action("riffle", (0, 10))),
                                                         incumbent_seconds=F(136)), False),
            "as printed": (REFERENCE, r, True),
            "other prices": (free, plan(free, 52, F(1, 100), proved=True), True),
            "200 cards": (REFERENCE, plan(REFERENCE, 200, F(1, 1000), proved=True), True),
            "prices by size": (SIZED, plan(SIZED, 503, F(1, 100), proved=True), True),
            "one hand": (REFERENCE, hand, True),
            "one hand, tiny threshold, prices by size": (SIZED, replace(plan(SIZED, 30, F(1, 10**5), proved=True)), True),
            "one hand, a riffle less": (REFERENCE, replace(hand, actions=(Action("riffle", (0, 12)),), incumbent_seconds=F(36)), False),
            "one hand, too large a lower bound": (REFERENCE, replace(hand, lower_bound_seconds=hand.lower_bound_seconds + 1), False),
            "a riffle less, time adjusted": (REFERENCE, replace(r, actions=swap(acts, 1, Action("riffle", (0, 5))), incumbent_seconds=F(83)), False),
            "another cut": (REFERENCE, replace(r, actions=swap(acts, 0, Action("cut", (0, 49)))), False),
            "a second less": (REFERENCE, replace(r, incumbent_seconds=F(85)), False),
            "too large a lower bound": (REFERENCE, replace(r, lower_bound_seconds=F(31)), False),
        }
        with ThreadPoolExecutor(4) as pool:
            got = dict(zip(cases, pool.map(lambda c: check(*c[:2]), cases.values())))
        for name, (_, _, want) in cases.items():
            self.assertEqual(got[name][0], want, (name, got[name][1][:2000]))
            if not want:
                self.assertIn("error", got[name][1], name)

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp:
            kept = Path(tmp) / "plan.lean"
            run = subprocess.run([sys.executable, CLI, "--n", "52", "--epsilon", "1/100", "--profile", PROFILE, "--output", "instructions",
                                  "--lean-file", str(kept)], capture_output=True, text=True, timeout=600)
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn("Checked by Lean", run.stdout)
            self.assertIn("cost: 84 s", run.stdout)
            self.assertEqual(kept.read_text(), statement(REFERENCE, plan(REFERENCE, 52, F(1, 100), proved=True)))


class TestWithoutLean(unittest.TestCase):
    def run_cli(self, *args, path=None):
        env = dict(os.environ, **({} if path is None else {"PATH": path}))
        return subprocess.run([sys.executable, CLI, "--profile", PROFILE, *args], capture_output=True, text=True, timeout=300, env=env)

    def test_no_lean_no_plan(self):
        run = self.run_cli("--n", "52", "--epsilon", "1/100", path="/nonexistent")
        self.assertEqual((run.returncode, run.stdout), (3, ""))
        self.assertIn("Lean is not installed", run.stderr)

    def test_no_plan_in_lean(self):
        run = self.run_cli("--n", "150", "--epsilon", "1/100", "--output", "instructions")
        self.assertEqual(run.returncode, 2)
        self.assertTrue(run.stdout.startswith("Checked by Lean: the lower bound below."))
        self.assertNotIn("cost:", run.stdout)

    def test_unproved_only_on_request(self):
        self.assertNotEqual(self.run_cli("--n", "5", "--epsilon", "2/3", "--riffle-fault", "1/20").returncode, 0)
        run = self.run_cli("--n", "5", "--epsilon", "2/3", "--unproved", "--output", "instructions")
        self.assertTrue(run.stdout.startswith("NOT PROVED IN LEAN"))

    def test_formulas(self):
        self.assertEqual(_formula("2 + min(k,s-k)/5"), "2 + (min ((k : ℚ)) ((s : ℚ) - (k : ℚ))) / 5")
        self.assertEqual(_formula("0.5*s"), "(1 / 2) * (s : ℚ)")
        self.assertEqual(_formula("min (3,max(1/2,(s-2)))"), "(min (3) ((max ((1 / 2)) (((s : ℚ) - 2)))))")


if __name__ == "__main__":
    unittest.main()
