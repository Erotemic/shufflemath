"""The term of order a^-j of the riffle likelihood sees only statistics of at most 2j cards (degree_norms.py)."""
import sys
import unittest
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "dev/human_shuffle_planner"))
from degree_norms import chi, coef, dims, eul, norm, two_row_square  # noqa: E402


def descents(d):
    return sum(d[i] > d[i + 1] for i in range(len(d) - 1))


def reduce(v, basis, p):
    v = [x % p for x in v]
    for i in range(len(v)):
        if v[i] and i in basis:
            c = v[i]
            v = [(x - c * y) % p for x, y in zip(v, basis[i])]
    return v


class TestDegreeNorms(unittest.TestCase):
    def test_subset_degree_of_comparisons(self):
        """On four-subsets the quadratic term has zero third differences, even for interleaved target labels."""
        s = 8
        for target in ({0, 1, 2, 3}, {0, 2, 4, 6}, {0, 1, 4, 7}):
            values = [[0, 0] for _ in range(1 << s)]
            for g in permutations(range(s)):
                mask = sum(1 << i for i in range(s) if g[i] in target)
                p = coef(s)[descents(g)]
                values[mask][0] += p[2]
                values[mask][1] += p[3]
            found_cubic = False
            for a, b, c, d, e, f, fixed, _ in permutations(range(s)):
                if not (a < b and c < d and e < f and a < c < e):
                    continue
                diff = [0, 0]
                for x, y, z in product((a, b), (c, d), (e, f)):
                    sign = (-1) ** ((x == b) + (y == d) + (z == f))
                    row = values[(1 << x) + (1 << y) + (1 << z) + (1 << fixed)]
                    for j in range(2):
                        diff[j] += sign * row[j]
                self.assertEqual(diff[0], 0)
                found_cubic |= diff[1] != 0
            if target == {0, 1, 2, 3}:
                self.assertTrue(found_cubic)
        self.assertEqual(two_row_square(s, 3, 3), chi(s, 3, 3) / 28)

    def test_order_one_is_a_sum_over_pairs(self):
        """With 5 cards the term of order 1 is a combination of functions of two cards, but not of one."""
        decks, p = list(permutations(range(5))), 1_000_003
        value = [coef(5)[descents(d)][1] for d in decks]
        for k, inside in ((1, False), (2, True)):
            basis = {}                              # row echelon form modulo p, by leading place
            for cards in permutations(range(5), k):
                for places in permutations(range(5), k):
                    left = reduce([int(all(d[c] == x for c, x in zip(cards, places))) for d in decks], basis, p)
                    lead = next((i for i, x in enumerate(left) if x), None)
                    if lead is not None:
                        u = pow(left[lead], -1, p)
                        basis[lead] = [x * u % p for x in left]
            self.assertEqual(not any(reduce(value, basis, p)), inside)

    def test_high_degrees_do_not_see_low_orders(self):
        """7 cards: the sign has degree 6, its product with one card's place degree 5."""
        s = 7
        for order, sees in ((1, False), (2, False), (3, True)):
            table = [[0] * s for _ in range(s)]
            for d in permutations(range(s)):
                odd = sum(d[i] > d[j] for i in range(s) for j in range(i + 1, s)) % 2
                x = coef(s)[descents(d)][order] * (-1 if odd else 1)
                for i in range(s):
                    table[i][d[i]] += x
            self.assertEqual(any(map(any, table)), sees)

    def test_likelihood(self):
        s, a = 5, 8
        for d in range(s):
            self.assertEqual(sum(c * a ** (s - j) for j, c in enumerate(coef(s)[d])), factorial(s) * comb(a + s - 1 - d, s))
        self.assertEqual(sum(eul(s)), factorial(s))

    def test_norms_bound_the_true_ones(self):
        true = {1: 1.9e-2, 2: 1.9e-2, 3: 4.1e-4, 4: 4.1e-4, 5: 6.1e-6}     # 7 cards, 6 passes, by dense matrices
        for k, x in true.items():
            self.assertGreaterEqual(norm(7, 6, k), x)
        self.assertEqual([dims(7)[k] for k in range(4)], [1, 6, 14, 14])


if __name__ == "__main__":
    unittest.main()
