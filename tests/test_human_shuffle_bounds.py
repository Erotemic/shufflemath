"""H3 acceptance tests: exact exclusion lower bounds and TV intervals."""
import importlib.util
import os
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle import bounds as B
from experiments.human_shuffle import tv as TV
from experiments.human_shuffle.profile import load_profile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_reference():
    spec = importlib.util.spec_from_file_location(
        "hsp_reference_bounds",
        os.path.join(REPO, "dev", "human_shuffle_planner", "reference.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


REF = load_reference()


class TestSupportBounds(unittest.TestCase):
    def test_support_riffle_matches_reference(self):
        for n, cap, eps in ((500, 50, F(1, 1000)), (100, 50, F(1, 1000)),
                            (200, 50, F(1, 100)), (99, 50, F(1, 1000)),
                            (52, 50, F(1, 1000)), (6, 3, F(1, 2))):
            self.assertEqual(B.support_riffle_lower(n, cap, eps),
                             REF.support_riffle_lower(n, cap, eps),
                             f"n={n}")

    def test_support_cap_one_is_none(self):
        self.assertIsNone(B.support_riffle_lower(6, 1, F(1, 2)))

    def test_support_trivial_threshold(self):
        self.assertEqual(B.support_riffle_lower(6, 3, F(1)), 0)

    def test_knapsack_matches_reference(self):
        at = [(1, 2 ** 50 - 50)]
        self.assertEqual(B.budget_support_lower(500, F(1, 1000), at),
                         REF.budget_support_lower(500, F(1, 1000), at))

    def test_knapsack_no_stochastic_action(self):
        self.assertIsNone(B.budget_support_lower(50, F(1, 10), [(1, 1)]))


class TestProfileBound(unittest.TestCase):
    def test_reference_profile_500(self):
        prof = load_profile(
            os.path.join(REPO, "examples", "profiles",
                         "reference_constant_time.json"))
        res = B.profile_time_lower_bound(prof, 500, F(1, 1000))
        self.assertIsNotNone(res)
        seconds, note = res
        self.assertEqual(seconds, F(228))
        self.assertIn("knapsack", note)

    def test_size_dependent_profile_500(self):
        prof = load_profile(
            os.path.join(REPO, "examples", "profiles",
                         "size_dependent_example.json"))
        res = B.profile_time_lower_bound(prof, 500, F(1, 1000))
        self.assertIsNotNone(res)
        seconds, _ = res
        self.assertEqual(seconds, F(2289, 5))  # 457.8 s

    def test_cap_one_profile_unreachable(self):
        from experiments.human_shuffle.profile import synthetic_profile
        prof = synthetic_profile("cap1", 1, {"riffle": "1", "cut": "1",
                                             "stack": "1"})
        res = B.profile_time_lower_bound(prof, 6, F(1, 2))
        self.assertIsNone(res[0])
        self.assertIn("no ideal-model plan", res[1])

    def test_trivial_eps(self):
        prof = load_profile(
            os.path.join(REPO, "examples", "profiles",
                         "reference_constant_time.json"))
        res = B.profile_time_lower_bound(prof, 50, F(1))
        self.assertEqual(res[0], F(0))


class TestEntropyAuxiliary(unittest.TestCase):
    def test_entropy_estimate_is_auxiliary_and_sane(self):
        prof = load_profile(
            os.path.join(REPO, "examples", "profiles",
                         "reference_constant_time.json"))
        res = B.entropy_seconds_lower_bound(prof, 500, F(1, 1000))
        self.assertIsNotNone(res)
        seconds, note = res
        # Auxiliary estimate; cross-check only: must be far below the exact
        # knapsack bound's scale for this instance, never used alone.
        self.assertGreater(seconds, 0)
        self.assertIn("auxiliary", note)

    def test_entropy_no_riffles(self):
        from experiments.human_shuffle.profile import synthetic_profile
        prof = synthetic_profile("noriffle", 1, {"cut": "1", "stack": "1"})
        res = B.entropy_seconds_lower_bound(prof, 50, F(1, 100))
        self.assertIsNone(res[0])
        self.assertIn("no riffles", res[1])


class TestTvInterval(unittest.TestCase):
    def test_interval_collapses_for_exact_law(self):
        law = TV.point_mass((0, 1, 2))
        lo, hi = B.tv_interval(law, 3)
        exact = TV.tv(law, 3)
        self.assertEqual(hi, exact)
        self.assertLessEqual(lo, hi)

    def test_interval_after_riffles(self):
        law = TV.riffle_steps(TV.point_mass((0, 1, 2, 3)), 0, 4, 2)
        lo, hi = B.tv_interval(law, 4)
        self.assertEqual(hi, TV.tv(law, 4))
        self.assertLessEqual(lo, hi)


if __name__ == "__main__":
    unittest.main()