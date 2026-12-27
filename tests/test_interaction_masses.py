"""Clipped history masses against exact enumeration and the GSR endpoint."""
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import factorial, prod
from pathlib import Path
import unittest

from experiments.human_shuffle.bounds import (charged_cuts_time_lower_bound, interaction_passes,
                                               interaction_tv_floor, support_riffle_lower)
from experiments.human_shuffle.faulty import pile_tv
from experiments.human_shuffle.profile import load_profile
from experiments.human_shuffle.tv import forward_noise, point_mass, riffle_step


class TestInteractionMasses(unittest.TestCase):
    def test_noise_product(self):
        for s in (2, 3, 4):
            for r in range(5):
                for batches in (1, 2, 4):
                    t = (r + batches - 1) // batches
                    first = point_mass(tuple(range(s)))
                    for _ in range(t):
                        first = riffle_step(first, 0, s)
                    cap = F(1, factorial(s + 1))
                    single = [w for _, w in forward_noise(s)]
                    overlap = sum(min(cap, prod(path)) for path in
                                  product(first.values(), *([single] * (r - t))))
                    self.assertEqual(interaction_tv_floor(s + 1, s, r, batches), 1 - overlap)

    def test_one_pile(self):
        for n in range(2, 10):
            for r in range(9):
                self.assertEqual(interaction_tv_floor(n, n, r, 1), pile_tv(n, r))
                self.assertGreaterEqual(interaction_tv_floor(n, n, r, 2), interaction_tv_floor(n, n, r))
        self.assertIsNone(interaction_passes(5, 4, F(1, 2), batches=1))
        self.assertEqual(interaction_passes(5, 4, F(4, 5), batches=1), 3)

    def test_improvements(self):
        profile = load_profile(Path(__file__).resolve().parents[1] / "examples/profiles/reference_constant_time.json")
        self.assertEqual(support_riffle_lower(100, 7, F(1, 10)), 76)
        self.assertEqual(interaction_passes(100, 7, F(1, 10)), 79)
        self.assertEqual(charged_cuts_time_lower_bound(replace(profile, max_riffle_cards=7),
                                                      100, F(1, 10))[0], 489)
        self.assertEqual(interaction_passes(100, 50, F(1, 10), batches=2), 14)


if __name__ == "__main__":
    unittest.main()
