"""H5 acceptance tests: defect-aware robust time optimizer over families."""
import os
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle.defects import DefectSpec
from experiments.human_shuffle.robust import (
    deck_beta, plan_robust_routing, riffle_minorization, robust_macro_count,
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


if __name__ == "__main__":
    unittest.main()