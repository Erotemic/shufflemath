"""Regression tests for the 99-card cost-optimization report.

Independent exact-rational checks of the report's three certified claims and
the near-boundary optimality facts (min total riffles under each budget).
The heavy full-enumeration is intentionally NOT re-done here (that is the
report's ~2 minute job); this test pins the headline certificates and the
immediate infeasibility/feasibility boundary.
"""
import sys
from fractions import Fraction as F
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from literature_model_checks import fixed_exchange_tv, product_tv, single_tv

EPS = F(1, 1000)
Q3_LEAN = F(172379525755689183991816396516567920780192827919620440221147749,
           6691837923759692633601708022649918108038775216019298375918637677488)


def q3():
    return fixed_exchange_tv(99, 50, 25, 3)


def exact_budget(r, s):
    return q3() + product_tv(50, 49, r, s)


def collision_budget(r, s):
    return q3() + F(1225, 2 ** r) + F(1176, 2 ** s)


class TestOptimizerReport(unittest.TestCase):
    def test_q3_matches_lean_pin(self):
        self.assertEqual(q3(), Q3_LEAN)

    def test_certificate1_original_43_riffle_collision(self):
        # 3 exchanges (k=25) + 22 left + 21 right binary riffles;
        # q3 + 1225/2^22 + 1176/2^21 < 1/1000.
        b = collision_budget(22, 21)
        self.assertLess(b, EPS)
        self.assertEqual(b, q3() + F(1225, 2 ** 22) + F(1176, 2 ** 21))

    def test_certificate2_improved_32_riffle_exact_tv(self):
        # 3 exchanges (k=25) + 16 left + 16 right binary riffles;
        # q3 + product_tv(50,49,2^16,2^16) < 1/1000.
        b = exact_budget(16, 16)
        self.assertLess(b, EPS)
        self.assertEqual(b, q3() + product_tv(50, 49, 16, 16))

    def test_certificate3_direct_baseline(self):
        # Smallest r with local_tv(99, 2^r) < 1/1000 is 17.
        self.assertGreater(single_tv(99, 16), EPS)
        v17 = single_tv(99, 17)
        self.assertLess(v17, EPS)

    def test_exact_tv_min_total_is_32(self):
        # Near-boundary: (16,16) feasible, (15,16)/(16,15)/(15,15) infeasible.
        self.assertLess(exact_budget(16, 16), EPS)
        self.assertGreaterEqual(exact_budget(15, 16), EPS)
        self.assertGreaterEqual(exact_budget(16, 15), EPS)
        self.assertGreaterEqual(exact_budget(15, 15), EPS)

    def test_collision_min_total_is_43(self):
        # Near-boundary: (21,22)/(22,21) feasible, (21,21)/(20,22) infeasible.
        self.assertLess(collision_budget(21, 22), EPS)
        self.assertLess(collision_budget(22, 21), EPS)
        self.assertGreaterEqual(collision_budget(21, 21), EPS)
        self.assertGreaterEqual(collision_budget(20, 22), EPS)

    def test_certificate4_66_riffle_random_cut(self):
        # 16 left + 16 right + one sampled random-size cut + 17 left + 17 right;
        # 99/(4*2^16) + product_tv(50,49,2^17,2^17) < 1/1000.
        b = F(99, 4 * 2 ** 16) + product_tv(50, 49, 17, 17)
        self.assertLess(b, EPS)
        self.assertAlmostEqual(float(b), 0.000817193563441, places=12)

    def test_certificates_are_all_under_target(self):
        # All four witnesses certify < 1/1000 at their exact bounds.
        for b in (collision_budget(22, 21), exact_budget(16, 16),
                  F(99, 4 * 2 ** 16) + product_tv(50, 49, 17, 17),
                  single_tv(99, 17)):
            self.assertLess(b, EPS)

    def test_improvement_over_original(self):
        # The improved exact-TV certificate is strictly cheaper than the
        # original 43-riffle certificate at the same certified class
        # (< 1/1000): 32 riffles (16+16) vs 43 riffles (22+21).
        self.assertLess(exact_budget(16, 16), EPS)
        self.assertLess(collision_budget(22, 21), EPS)
        self.assertLess(16 + 16, 22 + 21)  # 32 < 43 riffles, 3 exchanges each


if __name__ == "__main__":
    unittest.main()
