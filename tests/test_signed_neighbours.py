"""Signed neighbours: the distance recursion against the law of a whole pile, and the two invariants of its proof."""
import sys
import unittest
from fractions import Fraction as F
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "dev" / "human_shuffle_planner"))
from signed_neighbours import distance_bias, riffle, signed  # noqa: E402


class SignedNeighbours(unittest.TestCase):
    def test_recursion_is_the_bias_of_any_two_places(self):
        for n, passes in ((3, 4), (4, 4), (5, 3), (6, 2)):
            law = {tuple(range(n)): F(1)}
            for j in range(1, passes + 1):
                new = {}
                for deck, pr in law.items():
                    for w in product((0, 1), repeat=n):
                        d = riffle(deck, (None,) * (n - 1), w)[0]
                        new[d] = new.get(d, 0) + pr / 2 ** n
                law = new
                g = distance_bias(n, j)
                for p in range(n):
                    for q in range(p + 1, n):
                        self.assertEqual(sum(pr * signed(d[p], d[q]) for d, pr in law.items()), g[q - p])

    def test_invariants_and_bound(self):
        for n in (2, 3, 7, 26, 52):
            for j in range(9):
                g = distance_bias(n, j)
                self.assertEqual(g[1], F(1, 2 ** j))
                self.assertTrue(all(g[d] >= g[d + 1] for d in range(1, n - 1)))
                self.assertTrue(all(g[d] + g[n - d] >= 0 for d in range(1, n)))
                self.assertTrue(all(abs(g[d]) <= F(1, 2 ** j) for d in range(1, n)))


if __name__ == "__main__":
    unittest.main()
