"""Validation of experiments/human_shuffle/plancherel.py.

Every quantity is compared with an independent brute-force enumeration.
"""
import sys
import unittest
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from experiments.human_shuffle import plancherel as prb  # noqa: E402


def ff(a, b):
    out = 1
    for i in range(b):
        out *= a - i
    return out


def brute_trace(sizes, table, j):
    """||P_j||_HS^2 in L2(pi), enumerating labelled j-card placements."""
    p, tot = len(sizes), F(0)
    for x in product(range(p), repeat=j):
        for y in product(range(p), repeat=j):
            pr, a, b = F(1), 1, 1
            for i in range(p):
                r, c = x.count(i), y.count(i)
                if r > sizes[i] or c > sizes[i]:
                    pr = F(0)
                    break
                a, b = a * ff(sizes[i], r), b * ff(sizes[i], c)
                pr /= ff(sizes[i], r)
                for k in range(p):
                    pr *= ff(table[i][k], sum(u == (i, k) for u in zip(x, y)))
            if pr:
                tot += F(a, b) * pr * pr
    return tot


def brute_route_trace(sizes, table, j, R):
    """The same for R routes: powers of the chain on labelled placements."""
    p, places = len(sizes), []
    for x in product(range(p), repeat=j):
        ways = 1
        for i in range(p):
            ways *= ff(sizes[i], x.count(i))
        if ways:
            places.append((x, ways))

    def deal(x, ways, y):
        out = F(1, ways)
        for a, b in set(zip(x, y)):
            out *= ff(table[a][b], sum(c == (a, b) for c in zip(x, y)))
        return out

    kernel = {x: [(y, q) for y, _ in places if (q := deal(x, w, y))] for x, w in places}
    ways, total = dict(places), F(0)
    for x, w in places:
        law = {x: F(1)}
        for _ in range(R):
            new = {}
            for y, f in law.items():
                for z, q in kernel[y]:
                    new[z] = new.get(z, 0) + f * q
            law = new
        total += sum(F(w, ways[y]) * f * f for y, f in law.items())
    return total


def splits(cards, row):
    if len(row) == 1:
        yield (tuple(cards),)
        return
    for c in combinations(cards, row[0]):
        rest = [x for x in cards if x not in c]
        for q in splits(rest, row[1:]):
            yield (c,) + q


def exact_chain_tv(sizes, tables, *, chi2=False):
    """Exact TV or chi-square after each route, starting from a fixed deck."""
    p, n, at, start = len(sizes), sum(sizes), 0, []
    for s in sizes:
        start.append(tuple(range(at, at + s)))
        at += s
    law, states = {tuple(start): F(1)}, factorial(n)
    for s in sizes:
        states //= factorial(s)
    out = []
    for table in tables:
        new = {}
        for deck, w in law.items():
            opts = [list(splits(q, table[i])) for i, q in enumerate(deck)]
            num = 1
            for o in opts:
                num *= len(o)
            for ch in product(*opts):
                e = tuple(tuple(sorted(x for i in range(p) for x in ch[i][j]))
                          for j in range(p))
                new[e] = new.get(e, 0) + w / num
        law = new
        if chi2:
            out.append(states * sum(w*w for w in law.values()) - 1)
            continue
        u = F(1, states)
        out.append((sum(abs(w - u) for w in law.values())
                    + (states - len(law)) * u) / 2)
    return out


class TestPlancherelRoutingBound(unittest.TestCase):
    CASES = [((4, 4), ((2, 2), (2, 2))), ((5, 4), ((3, 2), (2, 2))),
             ((3, 3, 3), ((1, 1, 1),) * 3),
             ((4, 3, 3), ((2, 1, 1), (1, 1, 1), (1, 1, 1)))]

    def test_repeated_table_rational_certificate(self):
        from experiments.human_shuffle.repeated_routes import repeated_chi2
        # Include a nonsymmetric table with unequal margins.
        for sizes, table in self.CASES[:2] + [((3, 2, 2), ((2, 1, 0), (0, 1, 1), (1, 0, 1)))]:
            exact = exact_chain_tv(sizes, [table]*4, chi2=True)
            self.assertEqual(repeated_chi2(table, 1), exact[0])
            for r, chi in enumerate(exact, 1):
                self.assertLessEqual(chi, repeated_chi2(table, r))

    def test_trace_and_low_degree_against_enumeration(self):
        for sizes, table in self.CASES:
            jm = 4 if len(sizes) == 2 else 3
            up = prb.trace_upper(sizes, table, jm)
            t = [brute_trace(sizes, table, j) for j in range(jm + 1)]
            for j in range(jm + 1):
                self.assertGreaterEqual(up[j], t[j])
            self.assertEqual(prb.h1_exact(sizes, table), t[1] - 1)
            self.assertEqual(prb.h2_exact(sizes, table), t[2] - 2 * t[1] + 1)

    def test_exact_h(self):
        for p, u, v, jm in ((2, 2, 2, 4), (3, 1, 1, 3), (3, 2, 2, 3), (2, 3, 1, 4),
                            (2, 2, 3, 4), (4, 1, 2, 3)):
            s, half = p * (u + v) // 2, (p + 1) // 2
            sizes = (s,) * p
            table = tuple(tuple(u if (i < half) == (j < half) else v
                                for j in range(p)) for i in range(p))
            self.assertEqual(sum(table[0]), s)
            t = [brute_trace(sizes, table, j) for j in range(jm + 1)]
            want = [sum((-1) ** (k - j) * comb(k, j) * t[j]
                        for j in range(k + 1)) for k in range(jm + 1)]
            self.assertEqual(prb.h_exact(p, u, v, jm), want)
            self.assertEqual(sorted(prb.two_classes(table)[:2]), sorted((u, v)))

    def test_h_bound_dominates_exact_h(self):
        for sizes, table in self.CASES:
            rb = prb.RoutingBound(sizes, table)
            t = [brute_trace(sizes, table, j) for j in range(4)]
            for k in range(1, 4):
                h = sum((-1) ** (k - j) * comb(k, j) * t[j]
                        for j in range(k + 1))
                self.assertGreaterEqual(rb.log_h[k], prb.flog(h) - 1e-9)

    def test_tv_bound_against_exact_chain(self):
        for sizes, table in self.CASES[:3]:
            rb = prb.RoutingBound(sizes, table)
            for R, tv in enumerate(exact_chain_tv(sizes, [table] * 3), 1):
                self.assertLessEqual(tv, rb.tv("F" * R))

    def test_words_with_swaps_against_exact_chain(self):
        for sizes, words in (((2, 2, 2, 2), ("FF2F", "F2FF", "2F2F")),
                             ((3, 2, 2, 2), ("2FF", "FF2"))):
            rb = prb.RoutingBound(sizes)
            for word in words:
                exact = exact_chain_tv(sizes, [rb.tables[w] for w in word])
                for R, tv in enumerate(exact, 1):
                    self.assertLessEqual(tv, rb.tv(word[:R]), (sizes, word[:R]))

    def test_split_trace_against_all_paths(self):
        """T_J of a two-step deal for every J, summed over the cards on each path."""
        for sizes in ((3,) * 4, (3, 3, 2, 2)):
            first, second = prb.swap_table(sizes, 2), prb.cross_table(sizes, 2)
            for A, B in ((first, second), (second, first)):
                cells = [(i, m, [e for e in range(4) if B[m][e]])
                         for i in range(4) for m in range(4) if A[i][m]]
                ends = [(i, e) for i, m, es in cells for e in es]
                self.assertEqual(len(ends), len(set(ends)))    # the middle pile is determined
                exact = [F(0)] * (sum(sizes) + 1)
                options = [[k for k in product(range(A[i][m] + 1), repeat=len(es))
                            if sum(k) <= A[i][m]] for i, m, es in cells]
                for ks in product(*options):
                    start, mid, end, step = [0] * 4, [0] * 4, [0] * 4, {}
                    top, low = 1, 1
                    for (i, m, es), k in zip(cells, ks):
                        start[i] += sum(k)
                        mid[m] += sum(k)
                        top *= ff(A[i][m], sum(k)) ** 2
                        for e, x in zip(es, k):
                            end[e] += x
                            step[m, e] = step.get((m, e), 0) + x
                            low *= factorial(x)
                    for (m, e), x in step.items():
                        top *= ff(B[m][e], x) ** 2
                    if top:
                        for s, x, y, z in zip(sizes, start, mid, end):
                            low *= ff(s, x) * ff(s, y) ** 2 * ff(s, z)
                        exact[sum(start)] += F(factorial(sum(start)) * top, low)
                bound = prb.split_trace_upper(sizes, A, B)
                self.assertLess(abs(prb.log(exact[0])), 1e-12)
                for t, b in zip(exact, bound):
                    self.assertGreaterEqual(b, prb.flog(t) - 1e-9)

    def test_split_trace_of_all_cards(self):
        """With all cards marked there is one term, whatever the size: no underflow."""
        for sizes, g in (((50,) * 20, 5), ((42,) * 11 + (41,), 4)):
            A, B = prb.swap_table(sizes, g), prb.cross_table(sizes, g)
            exact = (prb.lgamma(sum(sizes) + 1) - 3 * sum(prb.lgamma(s + 1) for s in sizes)
                     + sum(prb.lgamma(m + 1) for t in (A, B) for row in t for m in row))
            bound = prb.split_trace_upper(sizes, A, B)
            self.assertGreaterEqual(bound[-1], exact - 1e-6)
            self.assertLess(bound[-1], exact + 1e-3)

    def test_exponentials_dominate(self):
        for n, size in ((50, 50), (41, 42), (10, 10), (2, 3), (1, 2)):
            for r in range(n + 1):
                self.assertGreaterEqual(sum(c * t ** r for c, t in prb.exponentials(n, size)),
                                        F(size ** r, ff(n, r)) ** 2)

    def test_split_words_against_exact_chain(self):
        for sizes, words in (((2, 2, 2, 2), ("2b2b", "F2b", "b2F")), ((3, 2, 2, 2), ("2b2",))):
            rb = prb.RoutingBound(sizes)
            for word in words:
                exact = exact_chain_tv(sizes, [rb.tables[w] for w in word])
                for R, tv in enumerate(exact, 1):
                    self.assertLessEqual(tv, rb.tv(word[:R]), (sizes, word[:R]))

    def test_class_traces_against_enumeration(self):
        aligned = ((2, 1, 2, 1), (1, 2, 1, 2)) * 2
        blocks = ((2, 2, 1, 1),) * 2 + ((1, 1, 2, 2),) * 2
        halves = ((2, 2, 2, 1, 1, 1),) * 3 + ((1, 1, 1, 2, 2, 2),) * 3
        for table in (((2, 2), (2, 2)), ((3, 2), (2, 3)), ((4, 3), (3, 4)), ((2,) * 3,) * 3,
                      prb.full_table((6,) * 4), aligned, blocks, halves):
            sizes = tuple(map(sum, table))
            rb = prb.RoutingBound(sizes, table)
            self.assertIsNotNone(rb.classes)
            for k in (1, 2, 3) if len(table) < 6 else (1, 2):
                traces = prb.class_traces(*rb.classes, k, 3)
                for R in (1, 2, 3):
                    self.assertEqual(traces[R - 1], brute_route_trace(sizes, table, k, R),
                                     (table, k, R))
            self.assertEqual(rb.low_degrees("FFF"), (rb.block_h(1, 3), rb.block_h(2, 3)))

    def test_two_piles_of_five(self):
        """Row and column classes that never meet evenly (review, 2026-12-24)."""
        rb = prb.RoutingBound((5, 5))
        for R, tv in enumerate(exact_chain_tv((5, 5), [rb.table] * 3), 1):
            self.assertLessEqual(tv, rb.tv("F" * R))

    def test_log_paths_bounds_multiplicities(self):
        def fillings(lam, head):
            if sum(lam) == head:
                return 1
            total = 0
            for i, x in enumerate(lam):
                below = lam[i + 1] if i + 1 < len(lam) else 0
                if x > max(below, head if i == 0 else 0):
                    total += fillings(lam[:i] + (x - 1,) + lam[i + 1:], head)
            return total

        for n in (4, 7, 9):
            for lam in prb._partitions(n):
                k = n - lam[0]
                for J in range(k, n + 1):
                    self.assertGreaterEqual(
                        prb.log(fillings(lam, n - J)) + 1e-9,
                        prb.log(fillings(lam[1:], 0)) + prb.log_paths(n, J, k))

    def test_n500_headline_chain(self):
        rb = prb.RoutingBound((50,) * 10)
        self.assertEqual(rb.h[1], 0)
        self.assertEqual(rb.h[2], F(9, 490) ** 2)
        self.assertLess(rb.tv("FFFF"), F(1, 10000))

    def test_low_degrees_are_exact(self):
        """Against the labelled one- and two-card chains, by matrix powers."""
        for sizes, table in self.CASES:
            p, rb = len(sizes), prb.RoutingBound(sizes, table)
            self.assertEqual(rb.low_degrees("F"), (rb.h[1], rb.h[2]))
            traces = []
            for j in (1, 2):
                states, w, step = list(product(range(p), repeat=j)), {}, {}
                for x in states:
                    w[x] = 1
                    for i in range(p):
                        w[x] *= ff(sizes[i], x.count(i))
                for x in states:
                    for y in states:
                        cells, v = list(zip(x, y)), 1
                        for i, k in set(cells):
                            v *= ff(table[i][k], cells.count((i, k)))
                        step[x, y] = F(v, w[x]) if w[x] else F(0)
                power = step
                for _ in range(2):
                    power = {(x, y): sum(power[x, z] * step[z, y] for z in states)
                             for x in states for y in states}
                traces.append(sum(w[x] * power[x, y] ** 2 / w[y]
                                  for x in states for y in states if w[y]))
            t1, t2 = traces
            self.assertEqual(rb.low_degrees("FFF"), (t1 - 1, t2 - 2 * t1 + 1))

    def test_min_dims_against_every_shape(self):
        def parts(n, mx, rows):
            if n == 0:
                yield ()
            elif rows:
                for a in range(min(n, mx), 0, -1):
                    for rest in parts(n - a, a, rows - 1):
                        yield (a,) + rest

        for n in (2, 5, 9, 14, 20, 25):
            for p in (2, 3, 4, 7, n):
                bound, seen = prb.log_min_dims(n, p), set()
                for lam in parts(n, n, p):
                    hooks, conj = 1, [sum(x > j for x in lam) for j in range(n)]
                    for i, x in enumerate(lam):
                        for j in range(x):
                            hooks *= x - j + conj[j] - i - 1
                    k = n - lam[0]
                    seen.add(k)
                    self.assertLessEqual(
                        bound[k], prb.flog(F(factorial(n), hooks)) + 1e-9, (p, lam))
                self.assertEqual(seen, {k for k in range(n) if bound[k] < prb.inf})

    def test_n1000_four_routes(self):
        rb = prb.RoutingBound((50,) * 20)
        self.assertLess(rb.tv("FFFF"), F(1, 1000))
        self.assertGreater(rb.log_dim[500], 295 * prb.log(10))


if __name__ == "__main__":
    unittest.main()
