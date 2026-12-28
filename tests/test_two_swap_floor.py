"""Check the two-swap obstruction independently with literal forward shuffles."""
import unittest
from collections import Counter, defaultdict
from fractions import Fraction as F
from importlib.util import find_spec
from itertools import permutations, product
from math import comb, factorial

from dev.human_shuffle_planner.middle_batches import middle_limits, return_counts, return_tv
from experiments.human_shuffle.tv import point_mass, riffle_steps

try:
    import numpy as np
except ImportError:
    np = None
else:
    from dev.human_shuffle_planner.two_swap_floor import UNIT, PairRows, TwoSwapRows, projected_tv
    from dev.human_shuffle_planner.triple_positions import MASS, TripleRows, forward
    from dev.human_shuffle_planner.triple_cover import bin_triples, combined_lower
    from dev.human_shuffle_planner.marginal_flow import marginal_interval, position_groups
    from dev.human_shuffle_planner.return_positions import adaptive_tv, joint_positions
    from experiments.human_shuffle.prefix_positions import prefix_position_counts
    from dev.human_shuffle_planner.position_score import (
        colour_pairs, score_bound, square_upper, uniform_scores,
    )


def replay(n, k, batches):
    law = point_mass(tuple(range(n)))
    for phase in range(3):
        law = riffle_steps(law, 0, 2*k, batches[2*phase])
        law = riffle_steps(law, 2*k, n-2*k, batches[2*phase+1])
        if phase < 2:
            law = {d[:k]+d[2*k:3*k]+d[k:2*k]+d[3*k:]: p for d, p in law.items()}
    return law


class TestReturnCount(unittest.TestCase):
    def test_return_law(self):
        for n, k in ((5, 1), (7, 2)):
            for batches in ((1, 0, 2, 1, 0, 1), (0, 1, 2, 1, 1, 0), (1, 1, 0, 0, 1, 1)):
                actual = defaultdict(F)
                for deck, mass in replay(n, k, batches).items():
                    actual[sum(i < 2*k for i in deck[:2*k])] += mass
                def fair(j):
                    return F(comb(2*k, j)*comb(n-2*k, 2*k-j), comb(n, 2*k))
                self.assertEqual(sum(abs(actual[j]-fair(j)) for j in range(2*k+1))/2,
                                 return_tv(n, k, *batches[2:4]))

    def test_middle_limits(self):
        for n in (99, 100):
            third, tenth = middle_limits(n)
            self.assertGreater(third, F(38, 100))
            self.assertGreater(tenth, F(11, 100))
            self.assertLess(return_tv(n, 25, 4, 5), F(1, 10))


@unittest.skipIf(np is None, "developer certificate needs numpy")
class TestTwoSwapFloor(unittest.TestCase):
    def test_prefix_positions(self):
        for n, r in ((3, 0), (4, 3), (5, 2), (6, 1)):
            law = riffle_steps(point_mass(tuple(range(n))), 0, n, r)
            for marked, take in product(range(n+1), repeat=2):
                actual = prefix_position_counts(n, marked, take, r)
                expected = np.zeros_like(actual)
                for deck, p in law.items():
                    c = sum(card < marked for card in deck[:take])
                    for i, name in enumerate(deck):
                        expected[c, i, name] += p*(1 << (n*r))
                np.testing.assert_array_equal(expected, actual)

    def test_joint_positions(self):
        for n, k, steps in ((5, 1, (1, 2, 0, 1, 2, 1)), (7, 2, (1, 0, 2, 1, 0, 1))):
            law = replay(n, k, steps)
            counts, denominator = joint_positions(n, k, steps)
            exact, fair = np.zeros_like(counts), np.zeros_like(counts)
            for deck in permutations(range(n)):
                c = sum(name < 2*k for name in deck[:2*k])
                for i, name in enumerate(deck):
                    exact[c, i, name] += law.get(deck, 0)*denominator
                    fair[c, i, name] += 1
            np.testing.assert_array_equal(counts, exact)
            gain = np.maximum(0, exact*factorial(n) - fair*denominator)
            slots = gain.sum(axis=2).max(axis=1)
            names = gain.sum(axis=1).max(axis=1)
            result = tuple(F(sum(row), denominator*factorial(n))
                           for row in (slots, names, np.maximum(slots, names)))
            self.assertEqual(adaptive_tv(n, k, steps), result)
            self.assertLessEqual(result[-1], sum(max(p-F(1, factorial(n)), 0) for p in law.values()))

    @unittest.skipUnless(find_spec("scipy"), "flow proposal needs SciPy")
    def test_marginal_interval(self):
        # A 2 by 2 joint table has only one free cell. With dyadic
        # entries the optimum is at an integer breakpoint in these units.
        for corner, left, top in product(range(5), range(9), range(9)):
            fair = (corner, 4-corner, 4-corner, corner)
            def distance(x):
                cells = (x, top-x, left-x, 8-top-left+x)
                return F(sum(abs(a-b) for a, b in zip(cells, fair)), 16)
            exact = min(distance(x) for x in range(max(0, left+top-8), min(left, top)+1))
            groups = [(1, left, left, fair[::2]), (1, 8-left, 8-left, fair[1::2])]
            lo, hi = marginal_interval((top, 8-top), groups, 8)
            self.assertLessEqual(lo, exact)
            self.assertLessEqual(exact, hi)
            if 0 < corner < 4:
                self.assertEqual(lo, hi)

    @unittest.skipUnless(find_spec("scipy"), "flow proposal needs SciPy")
    def test_return_and_positions(self):
        n, take, names = 7, 2, (0, 3, 6)
        batches = (1, 0, 2, 1, 0, 1)
        law = replay(n, take, batches)
        joint, uniform = defaultdict(F), Counter()
        for deck in permutations(range(n)):
            c = sum(card < 2*take for card in deck[:2*take])
            z = tuple(deck.index(i) for i in names)
            joint[c, z] += law.get(deck, 0)
            uniform[c, z] += 1
        scale = 1 << sum(r*s for r, s in zip(batches, [4, 3]*3))
        row = np.zeros((n,)*3, dtype=np.int64)
        for (c, z), p in joint.items():
            row[z] += int(p*scale)
        groups = list(position_groups(n, 4, names, row, scale, 32))
        marginal = Counter()
        for (c, z), count in uniform.items():
            marginal[c] += count
        for c, count in marginal.items():
            prob = sum(F(k*hist[c], sum(hist)) for k, _, _, hist in groups)/sum(g[0] for g in groups)
            self.assertEqual(prob, F(count, factorial(n)))
        # Check each conditional histogram by isolating one named tuple.
        for z in permutations(range(n), len(names)):
            point = np.zeros_like(row)
            point[z] = 1
            hist, = [h for _, _, mass, h in position_groups(n, 4, names, point, 1, 2) if mass]
            for c, count in enumerate(hist):
                self.assertEqual(F(count, sum(hist)), F(uniform[c, z], factorial(n-len(names))))
        lo, hi = marginal_interval(return_counts(n, take, *batches[2:4]), groups, scale)
        actual = sum(max(p-F(uniform[key], factorial(n)), 0) for key, p in joint.items())
        self.assertLessEqual(lo, actual)
        self.assertLessEqual(lo, hi)
        row[0, 0, 1] = 1
        with self.assertRaises(ValueError):
            list(position_groups(n, 4, names, row, scale, 32))

    def test_combined_triples(self):
        n, names, k = 7, (0, 3, 4, 6), 3
        batches = (1, 0, 2, 1, 0, 1)
        triples = TripleRows(TwoSwapRows(n, 2, 2))
        labels = np.arange(4*n, dtype=np.int64).reshape(4, n)**2 % k
        mass, count = bin_triples(triples, batches, names, labels, k)
        tables = np.arange(4*k**3, dtype=np.int64).reshape(4, k, k, k)**2 % 17 - 9
        law = replay(n, 2, batches)
        def score(deck):
            bins = tuple(labels[i, deck.index(card)] for i, card in enumerate(names))
            return sum(int(tables[i][bins[:i]+bins[i+1:]]) for i in range(4))

        actual = sum(p*score(d) for d, p in law.items())
        fair = F(sum(map(score, permutations(range(n)))), factorial(n))
        # Include every bin tuple in the range, even impossible ones.
        values = [int(tables[0, b, c, d]+tables[1, a, c, d]+
                      tables[2, a, b, d]+tables[3, a, b, c])
                  for a, b, c, d in np.ndindex((k,)*4)]
        bound = combined_lower(mass, count, tables)
        self.assertEqual(bound, (actual-fair)/(max(values)-min(values)))
        self.assertLessEqual(combined_lower(mass//2, count, tables), bound)
        self.assertEqual(combined_lower(mass, count, tables*0), 0)
        with self.assertRaises(ValueError):
            combined_lower(mass*2, count, tables)
        with self.assertRaises(ValueError):
            bin_triples(triples, batches, (0, 1, 1, 2), labels, k)

    def test_position_scores(self):
        for n, take, batches in ((7, 2, (1, 0, 2, 1, 0, 1)), (5, 1, (8, 9, 10, 11, 12, 13))):
            law = replay(n, take, batches)
            model = PairRows(TwoSwapRows(n, take, max(batches)))
            groups = [list(range(j, n, 3)) for j in range(3)]
            masses = colour_pairs(model, batches, groups)
            sizes = list(map(len, groups))
            weights = np.arange(3*n, dtype=np.int64).reshape(n, 3)**2 % 11 - 5
            def score(deck):
                return sum(int(weights[i, card % 3]) for i, card in enumerate(deck))

            # Distinct colour words have identical numbers of lifts to named decks.
            words = {tuple(i % 3 for i in d) for d in permutations(range(n))}
            self.assertEqual(uniform_scores(sizes, weights), Counter(map(score, words)))
            for center in (-3, 4):
                square = sum(p*(score(d)-center)**2 for d, p in law.items())
                upper = square_upper(masses, weights, center)
                self.assertLessEqual(square, upper)
                if n == 7:
                    self.assertEqual(square, upper)
                def loss(d):
                    return min(81, (score(d)-center)**2)
                actual = (F(sum(map(loss, words)), len(words)) -
                          sum(p*loss(d) for d, p in law.items())) / 81
                bound = score_bound(masses, sizes, weights, center, 9)
                self.assertLessEqual(bound, actual)
                self.assertLessEqual(actual, sum(max(p-F(1, factorial(n)), 0)
                                                 for p in law.values()))
            with self.assertRaises(ValueError):
                colour_pairs(model, batches, groups[1:])
            with self.assertRaises(ValueError):
                square_upper(masses, weights, 100000)
            with self.assertRaises(ValueError):
                score_bound(masses, sizes, weights, 1, 0)

    def test_literal_positions(self):
        for n, k, batches in ((5, 1, (1, 2, 0, 1, 2, 1)), (7, 2, (1, 0, 2, 1, 0, 1))):
            law = replay(n, k, batches)
            self.assertEqual(sum(law.values()), 1)
            one = TwoSwapRows(n, k, 2)
            two = PairRows(one)
            full_tv = sum(max(p-F(1, factorial(n)), 0) for p in law.values())
            for rev in (False, True):
                self.assertLessEqual(two.conditional(batches, 0, range(1, n), rev), full_tv)
            self.assertLessEqual(two.witness(batches, F(1)), full_tv)
            matrix = one.rows(batches, range(n))
            reverse = one.rows(batches, range(n), reverse=True)
            np.testing.assert_array_equal(matrix.T, reverse)
            for i, j in permutations(range(n), 2):
                values = defaultdict(F)
                back = defaultdict(F)
                for d, mass in law.items():
                    values[d[i], d[j]] += mass
                    back[d.index(i), d.index(j)] += mass
                for rev, dist in ((False, values), (True, back)):
                    row = two.row(batches, (i, j), reverse=rev)
                    self.assertEqual(int(row.sum()), UNIT)
                    for pair in permutations(range(n), 2):
                        self.assertEqual(F(int(row[pair]), UNIT), dist[pair])
                    np.testing.assert_array_equal(row.sum(axis=1), (reverse if rev else matrix)[i])

    def test_triple_recursion(self):
        from experiments.human_shuffle.tv import forward_noise
        for n in (3, 4, 6):
            for dims in (1, 2, 3):
                data = np.arange(n**dims, dtype=np.int64).reshape((n,)*dims) * (1 << n)
                expected = np.zeros_like(data)
                for perm, probability in forward_noise(n):
                    shifted = data[np.ix_(*([perm]*dims))]
                    expected += (shifted // probability.denominator) * probability.numerator
                np.testing.assert_array_equal(forward(data), expected)

    def test_triple_swaps(self):
        for n, k, batches in ((5, 1, (1, 2, 0, 1, 2, 1)), (7, 2, (1, 0, 2, 1, 0, 1))):
            law = replay(n, k, batches)
            model = TripleRows(TwoSwapRows(n, k, 2))
            for triple in [(0, 1, 2), (0, 2*k-1, n-1), (n-2, 0, n-1), (n-1, n-2, n-3)]:
                row = model.row(batches, triple)
                self.assertEqual(int(row.sum()), MASS)
                counts = defaultdict(F)
                for d, mass in law.items():
                    counts[tuple(d.index(i) for i in triple)] += mass
                for places in permutations(range(n), 3):
                    self.assertEqual(F(int(row[places]), MASS), counts[places])
                self.assertEqual(model.witness(batches, triple),
                                 sum(max(p-F(1, n*(n-1)*(n-2)), 0) for p in counts.values()))

    def test_truncation(self):
        # After many passes a full-law mass has a denominator larger
        # than UNIT. Every retained pair entry must still be a lower bound.
        batches = (8, 9, 10, 11, 12, 13)
        law = replay(5, 1, batches)
        model = PairRows(TwoSwapRows(5, 1, 13))
        row = model.row(batches, (0, 1))
        self.assertLess(int(row.sum()), UNIT)
        for pair in permutations(range(5), 2):
            self.assertLessEqual(F(int(row[pair]), UNIT),
                                 sum(mass for d, mass in law.items() if d[:2] == pair))
        low, high = projected_tv(row, 20, UNIT)
        exact = sum(max(sum(m for d, m in law.items() if d[:2] == pair)-F(1, 20), 0)
                    for pair in permutations(range(5), 2))
        self.assertLessEqual(low, exact)
        self.assertLessEqual(exact, high)
        self.assertEqual(high-low, 1-F(int(row.sum()), UNIT))
        self.assertLessEqual(model.conditional(batches, 0, [1, 2, 3, 4]),
                             sum(max(p-F(1, 120), 0) for p in law.values()))
        with self.assertRaises(ValueError):
            model.conditional(batches, 0, [1, 1])
        with self.assertRaises(ValueError):
            model.model.exclude(1, F(99, 100))

    def test_one_card_floor(self):
        for size in (99, 100):
            model = TwoSwapRows(size, 25, 15)
            for passes, eps, allocations in ((11, F(1, 3), 4368), (15, F(1, 10), 15504)):
                tested, weakest = model.exclude(passes, eps)
                self.assertEqual(tested, allocations)
                self.assertGreater(weakest, eps)


if __name__ == "__main__":
    unittest.main()
