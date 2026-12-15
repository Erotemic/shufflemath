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


class TestDyadicGranularity(unittest.TestCase):
    """Exact dyadic-granularity TV bound and the pass-count time exclusion."""

    def _reference(self, n=6):
        return load_profile(os.path.join(
            REPO, "examples", "profiles", "reference_constant_time.json"))

    def test_operator_control_n6_d4096(self):
        # M = 720, D = 2**12 (two 6-card passes): r = 496 -> 217/5760.
        self.assertEqual(B.dyadic_granularity_lower_bound(720, 4096),
                         F(217, 5760))

    def test_small_tight_controls(self):
        self.assertEqual(B.dyadic_granularity_lower_bound(3, 4), F(1, 6))
        self.assertEqual(B.dyadic_granularity_lower_bound(6, 8), F(1, 6))
        self.assertEqual(B.dyadic_granularity_lower_bound(5, 5), F(0))
        self.assertEqual(B.dyadic_granularity_lower_bound(720, 720), F(0))

    def test_brute_force_tightness(self):
        # For small (m, D) the bound EQUALS the minimal TV over all
        # integer-mass laws: enumerate compositions of D into m parts.
        def compositions(total, parts):
            if parts == 1:
                yield (total,)
                return
            for first in range(total + 1):
                for rest in compositions(total - first, parts - 1):
                    yield (first,) + rest

        for m, D in ((3, 4), (6, 8), (4, 6), (5, 7), (2, 3), (6, 5), (3, 10),
                     (4, 4)):
            bound = B.dyadic_granularity_lower_bound(m, D)
            best = None
            for k in compositions(D, m):
                tvv = sum((max(F(0), ki - F(D, m)) for ki in k), F(0)) / D
                best = tvv if best is None else min(best, tvv)
            self.assertEqual(best, bound, f"m={m}, D={D}")

    def test_bound_is_valid_on_sampled_laws(self):
        import random
        rng = random.Random(20261216)
        for m, D in ((6, 64), (10, 128), (5, 256)):
            bound = B.dyadic_granularity_lower_bound(m, D)
            for _ in range(200):
                # random composition of D into m nonnegative parts
                cuts = sorted(rng.randrange(0, D) for _ in range(m - 1))
                ks, prev = [], 0
                for c in cuts + [D]:
                    ks.append(c - prev)
                    prev = c
                tvv = sum((max(F(0), ki - F(D, m)) for ki in ks), F(0)) / D
                self.assertLessEqual(bound, tvv, f"m={m}, D={D}, ks={ks}")

    def test_first_bad_bits(self):
        # n=6, eps=1/100: B=13 still exceeds eps (0.0207), B=14 first passes.
        self.assertEqual(B.dyadic_first_bad_bits(720, F(1, 100)), 14)
        # n=6, eps=1/1000: B=15 fails (0.0055), B=16 first passes.
        self.assertEqual(B.dyadic_first_bad_bits(720, F(1, 1000)), 16)
        self.assertEqual(B.dyadic_first_bad_bits(720, F(1)), 0)

    def test_pass_exclusion_values(self):
        prof = self._reference()
        # Operator's [9, 24] interval: two passes cannot certify eps=1/100,
        # so >= 3 passes are needed: 3 * 3s = 9s.
        sec, note = B.dyadic_pass_exclusion(prof, 6, F(1, 100))
        self.assertEqual(sec, F(9))
        self.assertIn("dyadic granularity", note)
        sec, note = B.dyadic_pass_exclusion(prof, 6, F(1, 1000))
        self.assertEqual(sec, F(9))
        # N=4, eps=1/1000: three 4-bit passes (B <= 12) cannot certify,
        # four passes are needed: 4 * 3s = 12s.
        sec, _ = B.dyadic_pass_exclusion(prof, 4, F(1, 1000))
        self.assertEqual(sec, F(12))
        # N=2: a zero-pass (deterministic) law has TV 1/2 > eps, so >= 1
        # pass is needed: 3s.
        sec, _ = B.dyadic_pass_exclusion(prof, 2, F(1, 100))
        self.assertEqual(sec, F(3))

    def test_pass_exclusion_never_exceeds_a_feasible_plan(self):
        # Sanity: the bound must stay below the cost of any certified
        # feasible plan (it lower-bounds the optimum).
        prof = self._reference()
        for n, eps, plan_cost in ((6, F(1, 100), F(24)),
                                  (6, F(1, 1000), F(33)),
                                  (4, F(1, 1000), F(33))):
            sec, _ = B.dyadic_pass_exclusion(prof, n, eps)
            self.assertIsNotNone(sec)
            self.assertLessEqual(sec, plan_cost)

    def test_pass_exclusion_cap_one_is_none(self):
        from experiments.human_shuffle.profile import synthetic_profile
        prof = synthetic_profile("cap1_dyadic", 1,
                                 {"riffle": "3", "cut": "2", "stack": "2"})
        sec, note = B.dyadic_pass_exclusion(prof, 6, F(1, 100))
        self.assertIsNone(sec)
        self.assertIn("capacity < 2", note)

    def test_pass_exclusion_trivial_eps(self):
        prof = self._reference()
        sec, note = B.dyadic_pass_exclusion(prof, 6, F(1))
        self.assertIsNone(sec)
        self.assertIn("trivial", note)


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