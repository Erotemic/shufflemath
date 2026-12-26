"""`twoFactor` of Shufflemath/HumanTime/TwoHandsFactor.lean over all decks of 16 to 1000 cards in two hands."""
import unittest
from math import factorial


def log(n):
    return n.bit_length() - 1


def clog(n):
    return (n - 1).bit_length()


def two_factor(n, cap, k):
    extra = (4 * k + clog(9 * n) - 1) // log(n ** 3 // 256)
    riffles = (3 * log(n - 1) + 4) // 2 + k + 3 + clog(extra + 3)
    orders = log(factorial(n)) - log(n - 1) - 1
    return max(2 * extra + 5 + extra + 2 + (extra + 2) // 2, 2 * (extra + 3) * riffles * cap // orders + 1)


class TestTwoHandsFactor(unittest.TestCase):
    def test_values(self):
        for n, cap, seven, ten in ((52, 50, 71, 92), (99, 50, 29, 37), (100, 50, 28, 37), (1000, 500, 13, 19)):
            self.assertEqual((two_factor(n, cap, 7), two_factor(n, cap, 10)), (seven, ten))

    def test_largest(self):         # it grows with the hand: all cards but one is the worst
        for low, seven, ten in ((16, 181, 261), (52, 72, 94)):
            for k, most in ((7, seven), (10, ten)):
                self.assertEqual(max(two_factor(n, n - 1, k) for n in range(low, 1001)), most)


if __name__ == "__main__":
    unittest.main()
