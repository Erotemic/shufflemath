"""Arithmetic shared by the draw, overlap and full-deck certificates."""
import unittest
from fractions import Fraction as F
from math import factorial

from experiments import literature_model_checks
from experiments.human_shuffle import probability, routing


class TestProbability(unittest.TestCase):
    def test_shared_weights(self):
        for n in (1, 2, 7, 50, 99):
            for r in (0, 1, 4, 10, 14):
                atoms = probability.gsr_weights(n, r)
                self.assertEqual(sum(c * w for c, w in atoms), 1 << (n * r))
                self.assertEqual(sum(c for c, _ in atoms), factorial(n))
                ratios = probability.likelihoods(n, r)
                self.assertEqual(ratios, literature_model_checks.likelihoods(n, r))
                self.assertEqual(probability.local_chi2(n, r),
                                 sum(c * (q - 1)**2 for c, q in ratios) / factorial(n))

    def test_routing_compatibility(self):
        for name in ("eulerian", "choose", "local_chi2", "independent_chi2", "chi2_feasible", "sqrt_upper"):
            self.assertIs(getattr(probability, name), getattr(routing, name))
        self.assertEqual(probability.sqrt_upper(F(1, 4), 10), F(1, 2))
        self.assertEqual(probability.sqrt_upper(F(1, 4) + F(1, 10**12), 10), F(3, 5))


if __name__ == "__main__":
    unittest.main()
