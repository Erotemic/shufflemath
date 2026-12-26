"""`turns_near` of `Shufflemath/HumanTime/AnyRiffle.lean` against exact clumpy laws, independent of the Lean proof."""
import sys
import unittest
from fractions import Fraction as F
from itertools import islice
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from experiments.human_shuffle.clumpy import distances, one_pass

STAYS = F(3, 10), F(1, 2), F(3, 5), F(4, 5)


class TestAnyRiffle(unittest.TestCase):
    def test_contains_the_ideal_riffle(self):
        for n in range(2, 7):
            ideal, whole = one_pass(n, F(1, 2))
            for stay in STAYS:
                law, total = one_pass(n, stay)
                share = (2 * min(stay, 1 - stay)) ** n
                for places, weight in ideal.items():
                    self.assertGreaterEqual(F(law.get(places, 0), total), share * F(weight, whole))

    def test_blocks_of_passes(self):
        for n in range(2, 6):
            block = next(r for r, tv in enumerate(distances(n, F(1, 2))) if tv <= F(1, 4))
            for stay in STAYS:
                rate = 1 - (2 * min(stay, 1 - stay)) ** (n * block) / 2
                for r, tv in enumerate(islice(distances(n, stay), 0, 4 * block + 1)):
                    if r % block == 0:
                        self.assertLessEqual(tv, rate ** (r // block))

    def test_two_cards(self):
        for stay in STAYS:
            for r, tv in enumerate(islice(distances(2, stay), 0, 8)):
                self.assertEqual(tv, stay**r / 2)


if __name__ == "__main__":
    unittest.main()
