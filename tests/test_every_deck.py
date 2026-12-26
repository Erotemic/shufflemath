"""The sweep of `Shufflemath/HumanTime/EveryDeck.lean` on small decks, exactly, independent of the Lean proof."""
import unittest
from fractions import Fraction as F
from itertools import permutations
from math import factorial


def shuffled(law, i, b, n):
    """Make places i b .. (i + 2) b - 1 uniform."""
    lo, hi = i * b, min((i + 2) * b, n)
    groups = {}
    for d, p in law.items():
        key = d[:lo], tuple(sorted(d[lo:hi])), d[hi:]
        groups[key] = groups.get(key, 0) + p
    return {a + q + c: p / factorial(hi - lo) for (a, mid, c), p in groups.items() for q in permutations(mid)}


class TestEveryDeck(unittest.TestCase):
    def test_sweep_contracts(self):
        for n, b in ((4, 1), (5, 2), (6, 2), (5, 1), (6, 3)):
            m = (n - 1) // b
            rate = 1 - F(1, m**3 * (m + 1) ** 2)
            law, last = {tuple(range(n)): F(1)}, None
            for _ in range(3):
                for i in range(m):
                    law = shuffled(law, i, b, n)
                self.assertEqual(sum(law.values()), 1)
                square = sum(p * p for p in law.values()) - F(1, factorial(n))
                if last is not None:
                    self.assertLessEqual(square, rate * last)
                last = square

    def test_one_window_is_uniform(self):
        self.assertEqual(set(shuffled({(0, 1, 2, 3): F(1)}, 0, 2, 4).values()), {F(1, 24)})


if __name__ == "__main__":
    unittest.main()
