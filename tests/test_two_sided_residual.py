"""Checks of the two-sided residual certificate against brute force."""
import re
import subprocess
import sys
import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, permutations, product
from operator import mul
from math import comb, factorial, inf, lgamma, log
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT)]

from experiments.human_shuffle.actions import interpret  # noqa: E402
from experiments.human_shuffle.native import compiled  # noqa: E402
from experiments.human_shuffle.plancherel import RoutingBound, cross_table, d, swap_table  # noqa: E402
from experiments.literature_model_checks import chain as exchange_chain  # noqa: E402
from experiments.human_shuffle.profile import load_profile  # noqa: E402
from experiments.human_shuffle.two_sided import (  # noqa: E402
    PAIR_NORMS, PAIR_ROUNDING, _one_card, cancellations, dealt_square_variance, descent_square_variance, error_terms, junction_variance, operator_error, phase_errors, pile_moments, plan_two_sided, two_sided_bound)

TABLE = ((2, 2), (2, 2))


def windows(chain):
    """Ideal bounds for the routes i..j when every route is the same."""
    return lambda i, j: chain[max(0, j - i + 1)]


class Deck8:
    """Two piles of 4, constant 2x2 table of 2s, full law on 8! decks."""
    S = 4
    ROUTE = (0, 1, 4, 5, 2, 3, 6, 7)

    def __init__(self):
        self.patterns = []
        for q in permutations(range(self.S)):
            inv = sorted(range(self.S), key=lambda i: q[i])
            self.patterns.append(
                (q, sum(inv[i] > inv[i + 1] for i in range(self.S - 1))))

    def pile(self, law, lo, weight):
        out = {}
        for q, desc in self.patterns:
            w = weight(desc) / factorial(self.S)
            if w:
                for deck, pr in law.items():
                    new = (deck[:lo] + tuple(deck[lo + y] for y in q)
                           + deck[lo + self.S:])
                    out[new] = out.get(new, 0) + w * pr
        return {k: v for k, v in out.items() if abs(v) > 1e-15}

    def phase(self, law, left, right):
        return self.pile(self.pile(law, 0, left), self.S, right)

    def route(self, law):
        return {tuple(e[y] for y in self.ROUTE): v for e, v in law.items()}

    def riffle(self, r):
        a, s = 2 ** r, self.S
        return lambda k: comb(a + s - 1 - k, s) * factorial(s) / a ** s


def ideal(_):
    return 1.0


def first(desc):
    return (Deck8.S - 1) / 2 - desc


def half_norm(law):
    return sum(map(abs, law.values())) / 2


def l2_of(rb):
    return lambda gaps: rb.l2(*("F" * (j - i + 1) for i, j in gaps))


def operator_norm(m):
    """Largest singular value, by power iteration on a list of rows."""
    v = [1 / (i + 1) ** 0.5 for i in range(len(m))]
    for _ in range(200):
        w = [sum(map(mul, row, v)) for row in m]
        v = [sum(map(mul, col, w)) for col in zip(*m)]
        size = sum(x * x for x in v) ** 0.5
        v = [x / size for x in v]
    return size ** 0.5


class TwoSided(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.deck = Deck8()
        cls.start = {tuple(range(8)): 1.0}

    def test_first_order_part_is_linear_in_descents(self):
        for s in range(2, 8):
            for r in range(1, 6):
                chi2, lx, xx = pile_moments(s, r)
                rest = chi2 - 2 * lx + xx
                self.assertGreaterEqual(rest, 0)
                # the remainder is second order: it falls by about 16 per pass
                nxt = pile_moments(s, r + 1)
                self.assertLessEqual(nxt[0] - 2 * nxt[1] + nxt[2], rest / 8)

    def test_first_order_error_cancels_across_two_ideal_phases(self):
        k = self.deck
        after = k.phase(self.start, first, ideal)
        one = k.phase(k.route(after), ideal, ideal)
        two = k.phase(k.route(one), ideal, ideal)
        self.assertGreater(half_norm(one), 0.1)
        self.assertLess(half_norm(two), 1e-9)
        head = k.phase(self.start, ideal, ideal)
        head = k.route(k.phase(k.route(head), ideal, ideal))
        self.assertLess(half_norm(k.phase(head, first, ideal)), 1e-9)

    def test_first_order_error_cancels_across_a_swap(self):
        """16 cards, 4 piles of 4; the swap pairs piles, F deals one card to each."""
        orders = [(q, 1.5 - sum(q.index(i) > q.index(i + 1) for i in range(3)))
                  for q in permutations(range(4))]         # new order, first-order part
        # error, swap, ideal, F: which cards of the pair land in each pile
        swapped, dealt = {}, {}
        for q, x in orders:                                # pile 0 = cards 0..3
            for other, _ in orders:                        # pile 1 = cards 4..7, ideal
                key = (frozenset((*q[:2], *(4 + y for y in other[:2]))),
                       frozenset((*q[2:], *(4 + y for y in other[2:]))))
                swapped[key] = swapped.get(key, 0) + x
        self.assertGreater(half_norm(swapped), 1)
        for (a, b), x in swapped.items():
            for u in permutations(sorted(a)):
                for v in permutations(sorted(b)):
                    key = tuple(frozenset(c) for c in zip(u, v))
                    dealt[key] = dealt.get(key, 0) + x
        self.assertLess(half_norm(dealt), 1e-9)
        # ideal, F, ideal, swap, error: piles u, u' hold one card of each start pile
        out = {}
        for flips in range(16):
            u = [2 * i + (flips >> i & 1) for i in range(4)]
            v = [c ^ 1 for c in u]
            for a in permutations(u):
                for b in permutations(v):
                    pile, rest = a[:2] + b[:2], frozenset(a[2:] + b[2:])
                    for q, x in orders:
                        key = (tuple(pile[y] for y in q), rest)
                        out[key] = out.get(key, 0) + x
        self.assertLess(half_norm(out), 1e-9)
        # the rule itself
        const, swap = ((1,) * 4,) * 4, swap_table((4,) * 4, 2)
        # equal cells, but piles fed by different sources: nothing cancels
        ring = ((2, 2, 0, 0), (0, 2, 2, 0), (0, 0, 2, 2), (2, 0, 0, 2))
        for tables in ([ring, const], [const, ring]):
            self.assertEqual(cancellations((4,) * 4, tables), [(inf, inf)] * 3)
        self.assertEqual(cancellations((4,) * 4, [swap, const, const]),
                         [(inf, 2), (inf, 2), (inf, inf), (2, inf)])
        self.assertEqual(cancellations((4,) * 4, [const, swap, const]),
                         [(inf, inf), (inf, 2), (2, inf), (inf, inf)])

    def test_first_order_error_cancels_across_split_pairs(self):
        """8 cards in 4 piles of 2 on a 2 x 2 grid, all decks: the first-order error is
        gone after exactly as many ideal phases as claimed, on either side."""
        sizes = (2,) * 4
        tables = {"2": swap_table(sizes, 2), "b": cross_table(sizes, 2)}

        def deal(law, table):       # piles as sets, so an ideal phase is implied
            out = {}
            for deck, w in law.items():
                for choice in product(*map(permutations, deck)):
                    new = [[] for _ in sizes]
                    for cards, row in zip(choice, table):
                        for card, j in zip(cards, [j for j, m in enumerate(row) if m]):
                            new[j].append(card)
                    key = tuple(tuple(sorted(q)) for q in new)
                    out[key] = out.get(key, 0) + w / 16
            return out

        start = tuple((2 * i, 2 * i + 1) for i in range(4))
        for word in ("2b2", "b2b", "2bb", "22"):
            used = [tables[w] for w in word]
            # after: pile 0 keeps its order with weight 1/2 and flips it with -1/2
            law, depth = {}, cancellations(sizes, used)[0][1]
            for sign, pile in ((0.5, (0, 1)), (-0.5, (1, 0))):
                for flips in product((1, -1), repeat=3):
                    deck = (pile, *(q[::f] for q, f in zip(start[1:], flips)))
                    new = [[] for _ in sizes]
                    for cards, row in zip(deck, used[0]):
                        for card, j in zip(cards, [j for j, m in enumerate(row) if m]):
                            new[j].append(card)
                    key = tuple(tuple(sorted(q)) for q in new)
                    law[key] = law.get(key, 0) + sign / 8
            size = [half_norm(law)]
            for table in used[1:]:
                law = deal(law, table)
                size.append(half_norm(law))
            for k, x in enumerate(size, 1):
                self.assertEqual(x < 1e-12, k >= depth, (word, k, size))
            # before: the last deal leaves pile 0 as a card of one source on one of another
            for k in range(1, len(word) + 1):
                law = {start: 1.0}
                for table in used[-k:-1]:
                    law = deal(law, table)
                out = {}
                for deck, w in law.items():
                    for choice in product(*map(permutations, deck)):
                        new = [[] for _ in sizes]
                        for cards, row in zip(choice, used[-1]):
                            for card, j in zip(cards, [j for j, m in enumerate(row) if m]):
                                new[j].append(card)
                        rest = tuple(tuple(sorted(q)) for q in new[1:])
                        for sign, pile in ((0.5, new[0]), (-0.5, new[0][::-1])):
                            key = (tuple(pile), rest)
                            out[key] = out.get(key, 0) + sign * w / 16
                claimed = cancellations(sizes, used)[-1][0] <= k
                self.assertEqual(half_norm(out) < 1e-12, claimed, (word, k))

    def test_bound_dominates_exact_tv(self):
        k, uni = self.deck, 1 / factorial(8)

        def tv(schedule):
            law = self.start
            for j, (a, b) in enumerate(schedule):
                law = k.phase(k.route(law) if j else law, a, b)
            return (sum(abs(v - uni) for v in law.values())
                    + (factorial(8) - len(law)) * uni) / 2

        chain = [F(1)] + [F(tv([(ideal, ideal)] * (R + 1))) + F(1, 10 ** 9)
                          for R in (1, 2, 3)]
        for rs in ((3, 3), (4, 3, 4), (3, 5, 3), (5, 5, 5, 5), (6, 4, 4, 6)):
            errs = [phase_errors((4, 4), (r, r), TABLE, TABLE) for r in rs]
            bound = two_sided_bound(
                windows(chain), errs, cancellations((4, 4), [TABLE] * (len(rs) - 1)))
            exact = tv([(k.riffle(r), k.riffle(r)) for r in rs])
            self.assertLessEqual(exact, float(bound) + 1e-9)

    def test_one_ideal_phase_shrinks_the_error(self):
        k = self.deck
        law = k.route(k.phase(self.start, ideal, ideal))
        for r in (3, 5):
            real, exact = k.phase(law, *[k.riffle(r)] * 2), k.phase(law, ideal, ideal)
            err = half_norm({e: real.get(e, 0) - exact.get(e, 0)
                             for e in real.keys() | exact.keys()})
            big, head, *_ = phase_errors((4, 4), (r, r), TABLE, TABLE)
            self.assertLessEqual(err, float(head))
            self.assertLess(head, big)

    def test_a_cancelling_error_behind_an_ideal_phase(self):
        """Two ideal phases before the error: what is left is bounded by the last entry."""
        k, law = self.deck, self.start
        for _ in range(2):
            law = k.route(k.phase(law, ideal, ideal))
        for r in (3, 4, 5):
            real, exact = k.phase(law, *[k.riffle(r)] * 2), k.phase(law, ideal, ideal)
            err = half_norm({e: real.get(e, 0) - exact.get(e, 0)
                             for e in real.keys() | exact.keys()})
            _, head, rest, _, both, *_ = phase_errors((4, 4), (r, r), TABLE, TABLE)
            self.assertLessEqual(err, float(both))
            self.assertLess(both, rest)
            self.assertLess(both, head)

    def test_error_before_an_ideal_phase(self):
        """The first phase, and one in the middle, of piles 4 + 4 and 5 + 2, on all decks."""
        for sizes, table in (((4, 4), TABLE), ((5, 2), ((4, 1), (1, 1))), ((4, 3), ((2, 2), (2, 1)))):
            n, (one, two) = sum(sizes), sizes
            cell = [0, table[0][0], one, one + table[1][0]]
            route = [cell[k] + i for k, m in ((0, table[0][0]), (2, table[1][0]), (1, table[0][1]),
                                              (3, table[1][1])) for i in range(m)]
            piles = [[(q, sum(q.index(i) > q.index(i + 1) for i in range(s - 1)))
                      for q in permutations(range(s))] for s in sizes]

            def phase(law, r):
                for lo, s, perms in ((0, one, piles[0]), (one, two, piles[1])):
                    out = {}
                    for q, desc in perms:
                        w = (1.0 if r is None else comb(2 ** r + s - 1 - desc, s)
                             * factorial(s) / 2 ** (r * s)) / factorial(s)
                        for e, v in law.items():
                            key = e[:lo] + tuple(e[lo + y] for y in q) + e[lo + s:]
                            out[key] = out.get(key, 0) + w * v
                    law = out
                return law

            def move(law):
                return {tuple(e[y] for y in route): v for e, v in law.items()}

            start = {tuple(range(n)): 1.0}
            for r in (3, 4)[:1 if n == 8 else 2]:
                errs = phase_errors(sizes, (r, r), table, table)
                for law, bound in ((start, errs[5]), (move(phase(start, None)), errs[6])):
                    real, exact = phase(law, r), phase(law, None)
                    diff = {e: real[e] - exact[e] for e in real}
                    err = half_norm(phase(move(diff), None))
                    self.assertLessEqual(err, float(bound) + 1e-12)
                self.assertLess(errs[5], errs[0])
                self.assertLessEqual(errs[6], min(errs[1], errs[5]))

    def test_dealt_square_variance(self):
        for slices in ((3, 3), (5, 2), (2, 3, 2), (1, 4, 1), (1, 1, 1, 2)):
            s, letters = sum(slices), [j for j, m in enumerate(slices) for _ in range(m)]
            groups = {}
            for p in permutations(range(s)):
                c = F(2 * sum(a > b for a, b in zip(p, p[1:])) - (s - 1), 2)
                groups.setdefault(tuple(letters[v] for v in p), []).append(c * c)
            means = [sum(g) / len(g) for g in groups.values()]
            mean = sum(means) / len(means)
            exact = sum((x - mean) ** 2 for x in means) / len(means)
            if len(slices) <= 3:
                self.assertEqual(exact, dealt_square_variance(slices))
            self.assertLessEqual(exact, dealt_square_variance(slices))

    def test_junction_variance_between_ideal_phases(self):
        for before, after in (((1,) * 6, (4, 2)), ((3, 3), (2, 4)), ((2, 1, 3), (1, 2, 3)), ((4, 2), (5, 1))):
            place = [j for j, m in enumerate(before) for _ in range(m)]
            deals = [j for j, m in enumerate(after) for _ in range(m)]
            total = 0
            for p in permutations(range(6)):
                x = sum(F((deals[p[b]] > deals[p[a]]) - (deals[p[b]] < deals[p[a]]), before[i] * before[i + 1])
                        for a, i in enumerate(place) for b, j in enumerate(place) if j == i + 1)
                total += x * x
            self.assertEqual(total / factorial(6), junction_variance(before, after))

    def test_descent_square_variance(self):
        """Against all orders, grouped by the contents of the slices."""
        for slices in ((3, 3), (2, 2, 2), (1, 2, 3), (1, 1, 3, 1), (2, 1, 2, 2), (1,) * 5, (4, 3)):
            s, where = sum(slices), [j for j, m in enumerate(slices) for _ in range(m)]
            groups = {}
            for p in permutations(range(s)):
                key = tuple(sorted(zip(where, p)))
                c = F(2 * sum(a > b for a, b in zip(p, p[1:])) - (s - 1), 2)
                groups.setdefault(key, []).append(c * c)
            means = [sum(g) / len(g) for g in groups.values()]
            mean = sum(means) / len(means)
            self.assertEqual(sum((x - mean) ** 2 for x in means) / len(means),
                             descent_square_variance(slices))

    def test_resting_pile_beside_two_piles(self):
        """Piles of 3, 3 and 1 on all 7! decks: the single card is never riffled."""
        from experiments.human_shuffle.two_sided import _resting_table
        sizes = (3, 3, 1)
        table = _resting_table(sizes)
        self.assertEqual([sum(r) for r in table], list(sizes))
        self.assertEqual([sum(c) for c in zip(*table)], list(sizes))
        starts = [[sum(sizes[:i]) + sum(table[i][:j]) for j in range(3)] for i in range(3)]
        order = [starts[i][j] + k for j in range(3) for i in range(3) for k in range(table[i][j])]
        patterns = [(q, sum(q.index(i) > q.index(i + 1) for i in range(2)))
                    for q in permutations(range(3))]

        def phase(law, weight):
            for lo in (0, 3):
                out = {}
                for q, desc in patterns:
                    for deck, pr in law.items():
                        new = deck[:lo] + tuple(deck[lo + y] for y in q) + deck[lo + 3:]
                        out[new] = out.get(new, 0) + weight(desc) / 6 * pr
                law = out
            return law

        def tv(weights):
            law = {tuple(range(7)): 1.0}
            for j, w in enumerate(weights):
                if j:
                    law = {tuple(d[y] for y in order): v for d, v in law.items()}
                law = phase(law, w)
            u = 1 / factorial(7)
            return (sum(abs(v - u) for v in law.values()) + (factorial(7) - len(law)) * u) / 2

        def riffle(r):
            return lambda k: comb(2 ** r + 2 - k, 3) * 6 / 8 ** r

        rb = RoutingBound(sizes, table)
        exact = [F(1)] + [F(tv([lambda k: 1] * (R + 1))) + F(1, 10 ** 9) for R in (1, 2, 3, 4)]
        for R in (1, 2, 3, 4):
            self.assertLessEqual(exact[R], rb.tv("F" * R) + F(1, 10 ** 8))
        for rs in ((3, 3, 3), (4, 3, 4, 4), (2, 5, 5, 3, 4)):
            errs = [phase_errors(sizes, (r, r, 0), table, table) for r in rs]
            bound = two_sided_bound(windows(exact), errs, cancellations(sizes, [table] * (len(rs) - 1)),
                                    l2_of(rb))
            self.assertLessEqual(tv([riffle(r) for r in rs]), float(bound) + 1e-9)

    def test_operator_error(self):
        def sign(q):
            return (-1) ** sum(a > b for i, b in enumerate(q) for a in q[:i])

        for s in (3, 4, 5):
            decks = list(permutations(range(s)))
            for r in (1, 3):
                a = 2 ** r
                law = {q: F(comb(a + s - 1 - sum(q.index(i) > q.index(i + 1)
                                                 for i in range(s - 1)), s), a ** s)
                       for q in decks}
                self.assertEqual([[sum(w for q, w in law.items() if q[i] == j) * 2 ** (s * r)
                                   for j in range(s)] for i in range(s)],
                                 list(map(list, _one_card(s, r))))
                # the sign, and the sign times one card
                for i, j in product(range(s), repeat=2):
                    entry = sum(sign(q) * w for q, w in law.items() if q[i] == j)
                    self.assertLessEqual(entry ** 2, F(1, a ** (s - 3)))
                if s > 3:           # the whole operator on functions of the deck
                    at = {q: i for i, q in enumerate(decks)}
                    m = [[-1 / len(decks)] * len(decks) for _ in decks]
                    for h in decks:
                        for q, w in law.items():
                            m[at[h]][at[tuple(h[y] for y in q)]] += float(w)
                    self.assertLessEqual(operator_norm(m), float(operator_error(s, r)))

    def test_pair_norms(self):
        program = compiled(ROOT / "experiments/human_shuffle/pair_norms.c")
        if program is None:
            self.skipTest("no C compiler")

        def norms(s, r):
            out = subprocess.run([program, str(s), str(r)], capture_output=True, text=True, check=True)
            return {int(k): (float(e), float(o)) for k, e, o in map(str.split, out.stdout.splitlines())}

        known = norms(50, 8)
        for (s, r), values in PAIR_NORMS.items():
            self.assertEqual(s, 50)
            for x, y in zip(values, known[r]):
                self.assertLess(abs(float(x) - y), float(PAIR_ROUNDING) / 5)
        # the norms on V(3,2) and V(3,1,1) in the functions of the whole deck, by characters
        s = 5
        decks = list(permutations(range(s)))
        found = norms(s, 3)
        for r in (1, 2, 3):
            a = 2 ** r
            law = [comb(a + s - 1 - sum(q.index(i) > q.index(i + 1) for i in range(s - 1)), s) / a ** s
                   for q in decks]
            one = sum((x / 2 ** (s * r)) ** 2 for row in _one_card(s, r) for x in row) - 1
            sums = [0.0, 0.0]
            for q, x in zip(decks, law):
                back = sorted(range(s), key=lambda i: q[i])
                for h, y in zip(decks, law):
                    g = [h[i] for i in back]
                    fixed = sum(g[i] == i for i in range(s))
                    swaps = sum(g[g[i]] == i != g[i] for i in range(s)) // 2
                    sums[0] += x * y * (fixed * (fixed - 3) / 2 + swaps)
                    sums[1] += x * y * ((fixed - 1) * (fixed - 2) / 2 - swaps)
            self.assertAlmostEqual(sums[0], found[r][0] - 1 - one)
            self.assertAlmostEqual(sums[1], found[r][1] - one)

    def test_signed_pairs(self):
        """The conjugates of degree 2 live in the signed counts of two fixed cards."""
        s = 6
        for r in (1, 2):
            a, entry = 2 ** r, {}
            for q in permutations(range(s)):
                w = F(comb(a + s - 1 - sum(q.index(i) > q.index(i + 1) for i in range(s - 1)), s), a ** s)
                w *= (-1) ** sum(x > y for i, y in enumerate(q) for x in q[:i])
                for i, j in combinations(range(s), 2):
                    key = i, j, q[i], q[j]
                    entry[key] = entry.get(key, 0) + w
            self.assertLessEqual(max(x * x for x in entry.values()), F(1, a ** (s - 5)))

    def test_smallest_dimensions(self):
        """For 9 to 50 cards only the trivial and the one-card representation, and their
        conjugates, have dimension below s (s-3) / 2: hook lengths of every partition.
        For 50 cards only those and degree 2 are below s (s-1) (s-5) / 6."""
        logs = [lgamma(k + 1) for k in range(101)]
        gaps = [0.0] + [log(k) for k in range(1, 101)]

        def partitions(n, most):
            if n == 0:
                yield ()
            for a in range(min(n, most), 0, -1):
                for rest in partitions(n - a, a):
                    yield (a, *rest)

        for s in (*range(9, 31), 42, 45, 46, 47, 50):
            small = []
            for shape in partitions(s, s):
                k = len(shape)
                if shape[0] < k:        # the conjugate has the same dimension
                    continue
                hooks = [x + k - 1 - i for i, x in enumerate(shape)]
                size = (logs[s] - sum(logs[h] for h in hooks)
                        + sum(gaps[a - b] for a, b in combinations(hooks, 2)))
                if size < log(s * (s - 3) / 2) - 1e-6:
                    small.append(shape)
                elif s == 50 and size < log(s * (s - 1) * (s - 5) / 6) - 1e-6:
                    self.assertIn(shape, [(s - 2, 2), (s - 2, 1, 1)])
            self.assertEqual(small, [(s,), (s - 1, 1)])

    def test_operator_error_on_two_cards(self):
        """10 cards: the two-card chain sees every representation of degree <= 2."""
        s = 10
        pairs = list(permutations(range(s), 2))
        at = {x: i for i, x in enumerate(pairs)}
        one = [[0.0] * len(pairs) for _ in pairs]
        for word in product((0, 1), repeat=s):
            zeros, place = s - sum(word), []
            seen = [0, zeros]
            for b in word:
                place.append(seen[b])
                seen[b] += 1
            for x, y in pairs:
                one[at[x, y]][at[place[x], place[y]]] += 2.0 ** -s
        m = one
        for r in range(1, 9):
            if r > 1:
                m = [[sum(map(mul, row, col)) for col in zip(*one)] for row in m]
            off = [[x - 1 / len(pairs) for x in row] for row in m]
            self.assertLessEqual(operator_norm(off), float(operator_error(s, r)) * (1 + 1e-9))

    def test_every_error_term(self):
        """Each term of the expansion, with four phases, on all 8! decks."""
        k, table, rb = self.deck, [TABLE] * 3, RoutingBound((4, 4))
        for r in (4,):
            errs = [phase_errors((4, 4), (r, r), TABLE, TABLE)] * 4
            chain = [F(1)] + [rb.tv("F" * R) for R in (1, 2, 3)]
            terms = error_terms(windows(chain), cancellations((4, 4), table),
                                l2_of(rb))
            self.assertEqual(len(terms), 15)
            for S, first_part, which, second in terms:
                law = self.start
                for j in range(4):
                    law = k.route(law) if j else law
                    if j in S:
                        real, flat = k.phase(law, k.riffle(r), k.riffle(r)), k.phase(law, ideal, ideal)
                        law = {e: real.get(e, 0) - flat.get(e, 0) for e in real.keys() | flat.keys()}
                    else:
                        law = k.phase(law, ideal, ideal)
                size = half_norm(law)
                for j, w in zip(S, which):
                    first_part *= errs[j][w]
                    second *= errs[j][3]
                self.assertLessEqual(size, float(first_part) + 1e-9, (r, S))
                self.assertLessEqual(size, float(second) + 1e-9, (r, S))

    def test_junction_variance(self):
        for m in ((1, 2, 1), (2, 2), (1, 1, 1, 1), (3, 1, 2)):
            slices = [j for j, x in enumerate(m) for _ in range(x)]
            total = F(0)
            for pos in permutations(range(len(slices))):
                x = sum(F(1 if pos[a] < pos[b] else -1, m[i] * m[i + 1])
                        for a, i in enumerate(slices)
                        for b, j in enumerate(slices) if j == i + 1)
                total += x * x
            self.assertEqual(total / factorial(len(slices)), junction_variance(m))

    def test_transfer_recursion_equals_the_subset_sum(self):
        chain = [F(1), F(2, 5), F(1, 7), F(1, 30), F(1, 200)]
        errs = [(F(1, 9 + j), F(1, 20 + j), F(1, 90 + 7 * j), None, F(1, 95 + 7 * j), F(1, 11 + j), F(1, 25 + j))
                for j in range(5)]
        gamma = [F(1)] + [min(F(1), 2 * c) for c in chain]
        for need in (inf, 2, 3):
            total = chain[4]
            for mask in range(1, 32):
                idx = [j for j in range(5) if mask >> j & 1]
                gaps = ([idx[0]] + [b - a - 1 for a, b in zip(idx, idx[1:])]
                        + [4 - idx[-1]])
                term = F(2) ** (len(idx) - 1)
                for g in gaps:
                    term *= gamma[g]
                for pos, j in enumerate(idx):
                    both = max(gaps[pos], gaps[pos + 1]) >= need
                    before, after = gaps[pos] >= 1, gaps[pos + 1] >= 1
                    term *= errs[j][(4 if before else 2) if both else
                                    (6 if after else 1) if before else 5 * after]
                total += term
            self.assertEqual(two_sided_bound(
                windows(chain), errs, [(need, need)] * 5), total)

    def test_resting_pile_against_exact_law(self):
        """Riffle only the big pile; the small one swaps all its cards."""
        for big, small in ((3, 1), (4, 1), (3, 2), (4, 2)):
            n = big + small
            table = ((big - small, small), (small, 0))
            route = (*range(big - small), *range(big, n), *range(big - small, big))
            perms = [(q, sum(q.index(i) > q.index(i + 1) for i in range(big - 1)))
                     for q in permutations(range(big))]

            def run(schedule):
                law = {tuple(range(n)): F(1)}
                for j, r in enumerate(schedule):
                    if j:
                        law = {tuple(e[y] for y in route): v for e, v in law.items()}
                    out, a = {}, None if r is None else 2 ** r
                    for q, desc in perms:
                        w = (F(1, factorial(big)) if a is None
                             else F(comb(a + big - 1 - desc, big), a ** big))
                        for e, v in law.items():
                            key = tuple(e[y] for y in q) + e[big:]
                            out[key] = out.get(key, 0) + w * v
                    law = out
                uni = F(1, factorial(n))
                return (sum(abs(v - uni) for v in law.values())
                        + (factorial(n) - len(law)) * uni) / 2

            chain = exchange_chain(n, small, small, 3)
            for R in (1, 2, 3):              # the ideal chain is exact
                self.assertEqual(run([None] * (R + 1)), chain[R])
            chain[0] = F(1)
            for rs in ((4, 4), (3, 5, 3), (6, 4, 5), (4, 5, 5, 3), (5, 5, 5, 5)):
                errs = [phase_errors((big, small), (r, 0), table, table) for r in rs]
                self.assertLessEqual(
                    run(rs), two_sided_bound(
                        windows(chain), errs,
                        cancellations((big, small), [table] * (len(rs) - 1)),
                        l2_of(RoutingBound((big, small), table))))

    def test_headline_plans(self):
        prof = load_profile(
            str(ROOT / "examples/profiles/reference_constant_time.json"))
        for n, eps, most in ((52, F(1, 1000), 139), (99, F(1, 100), 214),
                             (200, F(1, 1000), 813), (500, F(1, 100), 2646)):
            sec, tv, acts, _ = plan_two_sided(prof, n, eps, R_max=3)
            self.assertLessEqual(sec, most)
            self.assertLessEqual(tv, eps)
            self.assertEqual(
                interpret(prof, acts, n, model="ideal").total_seconds, sec)

    def test_printed_tv_is_that_of_the_returned_script(self):
        # a split pair is one letter of the word and two routes; read them off the script
        prof = load_profile(
            str(ROOT / "examples/profiles/reference_constant_time.json"))
        n, eps = 500, F(1, 1000)
        sec, tv, acts, (note,) = plan_two_sided(prof, n, eps, R_max=3)
        self.assertLessEqual(sec, 2977)
        sizes, tables, phases = (50,) * 10, [], [[0] * 10]
        for a in acts:
            if a.kind == "route_fixed":
                tables.append(a.args[0])
                phases.append([0] * 10)
            elif a.kind == "riffle":
                phases[-1][a.args[0]] += a.args[1]
        bound = RoutingBound(sizes)
        letters = re.search(r"routes=([^,]*),", note)[1]
        self.assertNotIn(letters, ("FFF", "FFFF"))          # else nothing is tested
        self.assertEqual([bound.tables[x] for x in letters], tables)
        errors = [phase_errors(sizes, tuple(ph), tables[max(0, j - 1)],
                               tables[j] if j < len(tables) else tables[-1])
                  for j, ph in enumerate(phases)]
        want = two_sided_bound(lambda i, j: bound.tv(letters[i - 1:j]), errors,
                               cancellations(sizes, tables),
                               lambda st: bound.l2(*sorted(letters[i - 1:j] for i, j in st)))
        self.assertEqual(tv, want)
        self.assertLessEqual(want, eps)

    def test_small_caps_do_not_crash(self):
        prof = replace(load_profile(
            str(ROOT / "examples/profiles/reference_constant_time.json")), max_riffle_cards=4)
        plan_two_sided(prof, 34, F(1, 2), R_max=1)


if __name__ == "__main__":
    unittest.main()
