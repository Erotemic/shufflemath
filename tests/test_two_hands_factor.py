"""`twoFactor` of Shufflemath/HumanTime/TwoHandsFactor.lean over all decks of 64 to 1000 cards in two hands."""
import unittest
from math import factorial


def two_factor(n, cap, k, bits):
    extra, log = (2 * k + 4) // 5, (n - 1).bit_length() - 1
    riffles = (3 * log + 4) // 2 + k + 3 + (extra + 2).bit_length()
    return max(2 * extra + 5 + extra + 2 + (extra + 2) // 2, 2 * (extra + 3) * riffles * cap // (bits - log - 1) + 1)


class TestTwoHandsFactor(unittest.TestCase):
    def test_below_100_everywhere(self):
        bits = {n: factorial(n).bit_length() - 1 for n in range(64, 1001)}
        for k, most in ((5, 48), (7, 63), (10, 83)):    # largest for a hand of all cards but one
            self.assertEqual(max(two_factor(n, n - 1, k, bits[n]) for n in bits), most)
        self.assertEqual([two_factor(n, 50, k, bits[n]) for n in (99, 100) for k in (7, 10)], [29, 37, 28, 37])


if __name__ == "__main__":
    unittest.main()
