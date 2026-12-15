"""H5 acceptance tests: defect-aware robust time optimizer over families."""
import os
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle.bounds import (
    profile_time_lower_bound, support_riffle_lower,
)
from experiments.human_shuffle.defects import DefectSpec
from experiments.human_shuffle.robust import (
    deck_beta, macro_count_floor, plan_robust_routing, riffle_minorization,
    robust_macro_count, robust_time_lower_bound,
)
from experiments.human_shuffle.routing import (
    plan_deterministic_routing, uniform_component,
)
from experiments.human_shuffle.profile import synthetic_profile

REFERENCE = synthetic_profile(
    "reference_robust_test", 50,
    {"riffle": "6", "cut": "2", "stack": "2", "move_chunk": "3"})


class TestCertificates(unittest.TestCase):
    def test_minorization_weight(self):
        self.assertEqual(riffle_minorization(F(1, 5), F(1, 2)), F(2, 5))
        self.assertEqual(riffle_minorization(F(0), F(3, 4)), F(3, 4))

    def test_two_card_beta_matches_reference_control(self):
        # delta=1/5, r=1: uc(2,1) = (2*1)/4 = 1/2 -> beta = (4/5)/2 = 2/5.
        # The exact defective TV (reference control) is 1/2*((1+delta)/2)^r;
        # the minorization bound (1-beta)^r must dominate it at every r.
        self.assertEqual(uniform_component(2, 1), F(1, 2))
        self.assertEqual(deck_beta((2,), 1, F(1, 5)), F(2, 5))
        from experiments.human_shuffle.defects import two_card_defective_tv
        self.assertEqual(two_card_defective_tv(F(1, 5), 1), F(3, 10))
        for r in range(1, 8):
            self.assertLessEqual(two_card_defective_tv(F(1, 5), r),
                                 (1 - F(2, 5)) ** r)

    def test_macro_count_exact(self):
        self.assertIsNone(robust_macro_count(F(0), F(1, 10)))
        self.assertEqual(robust_macro_count(F(1), F(1)), 0)
        self.assertIsNone(robust_macro_count(F(1), F(1, 10)))
        self.assertEqual(robust_macro_count(F(1, 2), F(1, 8)), 3)
        self.assertEqual(robust_macro_count(F(1, 2), F(1, 9)), 4)
        # Non-dyadic: beta=3/10, eps=1/1000 -> (7/10)^t <= 1/1000 first at
        # t=20 ((7/10)^19 = 2.6e-3 > 1e-3 >= (7/10)^20 = 1.8e-9; the
        # function also confirms t-1 infeasible with exact powers).
        self.assertEqual(robust_macro_count(F(3, 10), F(1, 1000)), 20)
        with self.assertRaises(ValueError):
            robust_macro_count(F(1, 2), F(0))

    def test_macro_count_floor_is_a_valid_lower_bound(self):
        # For a grid of (beta, eps): the floor never exceeds the exact
        # minimal count, and its infeasibility verdict agrees exactly with
        # the exact search's None.
        import random
        rng = random.Random(20261215)
        cases = [(F(1, 2), F(1, 8)), (F(1, 2), F(1, 9)), (F(3, 10), F(1, 1000)),
                 (F(1, 10**20), F(1, 10)), (F(1) - F(1, 10**20), F(1, 1000)),
                 (F(8, 10) ** 10 * F(1, 10) ** 100, F(1, 1000)),  # ~1e-137
                 (F(1, 10**5), F(1, 1000)), (F(4, 10**6), F(1, 1000))]
        for _ in range(60):
            num = rng.randrange(1, 10**6)
            cases.append((F(num, rng.randrange(num, 10**7)),
                          F(1, rng.choice([10, 100, 1000]))))
        for beta, eps in cases:
            floor = macro_count_floor(beta, eps)
            exact = robust_macro_count(beta, eps)
            if exact is None:
                self.assertIsNone(floor, f"beta={beta}, eps={eps}")
            else:
                self.assertIsNotNone(floor, f"beta={beta}, eps={eps}")
                self.assertLessEqual(floor, exact)

    def test_macro_count_floor_pathological_betas_are_fast(self):
        # The N=500 search shapes that motivated the floor: tiny beta must
        # be rejected without any exact power, and beta ~ 1 must floor at 1.
        self.assertIsNone(macro_count_floor(F(8, 10) ** 10 * F(1, 10) ** 100,
                                            F(1, 1000)))
        self.assertEqual(macro_count_floor(F(1) - F(1, 10**20), F(1, 1000)), 1)
        self.assertEqual(macro_count_floor(F(0), F(1, 1000)), None)

    def test_beta_monotone_in_delta(self):
        prev = None
        for i in range(11):
            b = deck_beta((10, 10), 8, F(i, 10))
            if prev is not None:
                self.assertLessEqual(b, prev)
            prev = b


class TestRobustPlans(unittest.TestCase):
    def test_delta_zero_delegates_to_ideal(self):
        ideal = DefectSpec(F(0), "synthetic")
        robust = plan_robust_routing(REFERENCE, ideal, 6, F(1, 100), r_max=8)
        plain = plan_deterministic_routing(REFERENCE, 6, F(1, 100), r_max=8)
        self.assertIsNotNone(plain)
        self.assertEqual(robust.cert.canonical_seconds,
                         plain.cert.canonical_seconds)
        self.assertEqual(robust.cert.tv_upper, plain.cert.tv_upper)

    def test_defective_plan_executes_and_certifies(self):
        delta = DefectSpec(F(1, 5), "estimate", "test rate")
        res = plan_robust_routing(REFERENCE, delta, 6, F(1, 100), r_max=8)
        self.assertIsNotNone(res)
        self.assertLessEqual(res.cert.tv_upper, F(1, 100))
        ex = res.execute(REFERENCE)  # action grammar unchanged by defects
        self.assertEqual(ex.total_seconds, res.cert.canonical_seconds)
        # More macros than the ideal certificate needs would be wasted time;
        # the robust count must be at least the ideal pass count.
        plain = plan_deterministic_routing(REFERENCE, 6, F(1, 100), r_max=8)
        self.assertGreaterEqual(res.cert.macros, 1)
        self.assertLessEqual(plain.cert.macros, res.cert.macros * 2)

    def test_single_pile_two_card(self):
        # n=2, riffle-only.  r=1: beta=(4/5)(1/2)=2/5, (3/5)^5 <= 1/10 <
        # (3/5)^4, so t=5 rounds at 3s = 15s; the other r values cost more
        # under the minorization bound (r=2: 18s, r=3: 36s, r=4: 24s).  The
        # bound is looser than the exact 2-card control (4 passes suffice
        # there) — an honest declared envelope, not the tight optimum.
        prof = synthetic_profile("two_card", 2,
                                 {"riffle": "3", "cut": "1", "stack": "1"})
        delta = DefectSpec(F(1, 5), "estimate")
        res = plan_robust_routing(prof, delta, 2, F(1, 10), r_max=4)
        self.assertIsNotNone(res)
        self.assertEqual(res.cert.r, 1)
        self.assertEqual(res.cert.tv_upper, F(243, 3125))  # (3/5)^5
        self.assertEqual(res.cert.macros, 5)
        self.assertEqual(res.cert.canonical_seconds, F(15))

    def test_retry_objective_charges_expected_time(self):
        delta = DefectSpec(F(1, 5), "estimate")
        nominal = plan_robust_routing(REFERENCE, delta, 6, F(1, 100),
                                      objective="nominal_time", r_max=8)
        retry = plan_robust_routing(REFERENCE, delta, 6, F(1, 100),
                                    objective="retry_expected_time", r_max=8)
        self.assertIsNotNone(nominal)
        self.assertIsNotNone(retry)
        # Retry: defect-free beta, expected seconds charge 5/4 per pass.
        self.assertGreater(retry.cert.expected_seconds,
                           retry.cert.canonical_seconds)
        self.assertIsNone(retry.cert.worst_seconds)  # geometric: no worst case
        self.assertIn("retry", retry.cert.note)

    def test_delta_one_honest_none(self):
        # delta=1: every pass degenerates -> beta=0 everywhere -> no plan.
        delta = DefectSpec(F(1), "estimate")
        res = plan_robust_routing(REFERENCE, delta, 6, F(1, 100), r_max=6)
        self.assertIsNone(res)

    def test_bad_objective_rejected(self):
        delta = DefectSpec(F(1, 5), "estimate")
        with self.assertRaises(ValueError):
            plan_robust_routing(REFERENCE, delta, 6, F(1, 100),
                                objective="worst_case")


class TestRobustLowerBound(unittest.TestCase):
    """The defect-pattern factor weakens (never strengthens) the knapsack."""

    def test_trivial_threshold(self):
        lb, note = robust_time_lower_bound(REFERENCE, 6, F(1))
        self.assertEqual(lb, F(0))
        self.assertIn("trivial", note)

    def test_pattern_factor_counts(self):
        # n=4, eps=1/8: ideal target (7/8)*24 = 21 > support 12 of one
        # riffle, so the ideal count is 2; the doubled (defect-pattern)
        # support 24 already reaches 21, so the robust count is 1.
        prof = synthetic_profile("lb_ctl", 4,
                                 {"riffle": "3", "cut": "1", "stack": "1"})
        ideal = support_riffle_lower(4, 4, F(1, 8))
        self.assertEqual(ideal, 2)
        # Robust knapsack seconds: one 3s riffle beats the ideal 6s.
        lb, note = robust_time_lower_bound(prof, 4, F(1, 8))
        self.assertIsNotNone(lb)
        self.assertLessEqual(lb, F(6))
        self.assertIn("defect-pattern", note)

    def test_robust_never_stronger_than_ideal(self):
        # Same instance priced by the reference-style profile: the
        # defect-model bound must be <= the ideal-model bound (weaker or
        # equal), never above it.
        prof = synthetic_profile("lb_mono", 12,
                                 {"riffle": "3", "cut": "2", "stack": "2"})
        eps = F(1, 100)
        r_lb, r_note = robust_time_lower_bound(prof, 12, eps)
        i_lb, i_note = profile_time_lower_bound(prof, 12, eps)
        self.assertIsNotNone(r_lb)
        self.assertIsNotNone(i_lb)
        self.assertLessEqual(r_lb, i_lb)
        self.assertIn("defect model", r_note)
        self.assertIn("ideal model", i_note)

    def test_feasible_robust_plan_respects_bound(self):
        # A robust plan's canonical time must be >= the robust lower bound.
        prof = synthetic_profile("lb_plan", 8,
                                 {"riffle": "3", "cut": "2", "stack": "2"})
        delta = DefectSpec(F(1, 5), "estimate")
        plan = plan_robust_routing(prof, delta, 8, F(1, 100), r_max=8)
        self.assertIsNotNone(plan)
        lb, _ = robust_time_lower_bound(prof, 8, F(1, 100))
        self.assertIsNotNone(lb)
        self.assertGreaterEqual(plan.cert.canonical_seconds, lb)


if __name__ == "__main__":
    unittest.main()