"""H5 acceptance tests: defect envelopes, retries, and the defect=0 reduction."""
import os
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle.defects import (
    DefectSpec, dobrushin_recurrence, envelope_eta, retry_expected_attempts,
    two_card_defective_tv, two_card_min_passes,
)
from experiments.human_shuffle import tv as TV


class TestTwoCardControl(unittest.TestCase):
    def test_reference_identity_failure_values(self):
        # The reference control, exactly: delta=1/5, r=3 -> 27/250 vs
        # nominal 1/16; eps=1/10 needs 4 passes vs 3.
        delta = F(1, 5)
        self.assertEqual(two_card_defective_tv(delta, 3), F(27, 250))
        self.assertEqual(two_card_min_passes(delta, F(1, 10)), 4)
        self.assertEqual(two_card_min_passes(F(0), F(1, 10)), 3)

    def test_delta_zero_reduction(self):
        # delta = 0 must reproduce the exact literal 2-card riffle law TV.
        for r in range(0, 8):
            law = TV.riffle_steps(TV.point_mass((0, 1)), 0, 2, r)
            self.assertEqual(TV.tv(law, 2), two_card_defective_tv(F(0), r),
                             f"r={r}")

    def test_monotonicity_in_delta(self):
        prev = None
        for i in range(11):
            d = F(i, 10)
            v = two_card_defective_tv(d, 5)
            if prev is not None:
                self.assertLessEqual(prev, v)
            prev = v

    def test_bounds(self):
        self.assertEqual(two_card_defective_tv(F(1), 7), F(1, 2))
        with self.assertRaises(ValueError):
            two_card_defective_tv(F(-1, 10), 3)
        with self.assertRaises(ValueError):
            two_card_min_passes(F(0), F(0))


class TestEnvelopeAndRetries(unittest.TestCase):
    def test_envelope_eta(self):
        self.assertEqual(envelope_eta(F(1, 5), F(1, 4)), F(1, 5) + F(4, 5) * F(1, 4))
        self.assertEqual(envelope_eta(F(0), F(3, 4)), F(3, 4))
        self.assertEqual(envelope_eta(F(1), F(1)), F(1))

    def test_dobrushin_recurrence_exact(self):
        # e0=1/2; e1 = 1/2*1/2 + 1/8 = 3/8; e2 = 3/4*3/8 + 0 = 9/32.
        e = dobrushin_recurrence(F(1, 2), [F(1, 2), F(3, 4)], [F(1, 8), F(0)])
        self.assertEqual(e, [F(1, 2), F(3, 8), F(9, 32)])
        with self.assertRaises(ValueError):
            dobrushin_recurrence(F(1), [F(1)], [])

    def test_retry_economics(self):
        self.assertEqual(retry_expected_attempts(F(1, 3)), F(3))
        self.assertEqual(retry_expected_attempts(F(1)), F(1))
        with self.assertRaises(ValueError):
            retry_expected_attempts(F(0))

    def test_defect_spec_validation(self):
        spec = DefectSpec(F(0), "synthetic", "ideal reduction")
        self.assertTrue(spec.is_ideal)
        spec2 = DefectSpec(F(1, 5), "estimate", "demo rate")
        self.assertFalse(spec2.is_ideal)
        with self.assertRaises(ValueError):
            DefectSpec(F(3, 2), "synthetic")
        with self.assertRaises(ValueError):
            DefectSpec(F(0), "guessed")


if __name__ == "__main__":
    unittest.main()