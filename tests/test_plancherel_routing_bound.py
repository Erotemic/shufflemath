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


def splits(cards, row):
    if len(row) == 1:
        yield (tuple(cards),)
        return
    for c in combinations(cards, row[0]):
        rest = [x for x in cards if x not in c]
        for q in splits(rest, row[1:]):
            yield (c,) + q


def exact_chain_tv(sizes, table, steps):
    p, n, at, start = len(sizes), sum(sizes), 0, []
    for s in sizes:
        start.append(tuple(range(at, at + s)))
        at += s
    law, states = {tuple(start): F(1)}, factorial(n)
    for s in sizes:
        states //= factorial(s)
    out = []
    for _ in range(steps):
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
        u = F(1, states)
        out.append((sum(abs(w - u) for w in law.values())
                    + (states - len(law)) * u) / 2)
    return out


class TestPlancherelRoutingBound(unittest.TestCase):
    CASES = [((4, 4), ((2, 2), (2, 2))), ((5, 4), ((3, 2), (2, 2))),
             ((3, 3, 3), ((1, 1, 1),) * 3),
             ((4, 3, 3), ((2, 1, 1), (1, 1, 1), (1, 1, 1)))]

    def test_trace_and_low_degree_against_enumeration(self):
        for sizes, table in self.CASES:
            jm = 4 if len(sizes) == 2 else 3
            up = prb.trace_upper(sizes, table, jm)
            t = [brute_trace(sizes, table, j) for j in range(jm + 1)]
            for j in range(jm + 1):
                self.assertGreaterEqual(up[j], t[j])
            self.assertEqual(prb.h1_exact(sizes, table), t[1] - 1)
            self.assertEqual(prb.h2_exact(sizes, table), t[2] - 2 * t[1] + 1)

    def test_exact_h_constant_table(self):
        for p, m, jm in ((2, 2, 4), (3, 1, 3), (3, 2, 3)):
            sizes, table = (p * m,) * p, ((m,) * p,) * p
            t = [brute_trace(sizes, table, j) for j in range(jm + 1)]
            want = [sum((-1) ** (k - j) * comb(k, j) * t[j]
                        for j in range(k + 1)) for k in range(jm + 1)]
            self.assertEqual(prb.h_exact_constant(p, m, jm), want)

    def test_h_bound_dominates_exact_h(self):
        for sizes, table in self.CASES:
            rb = prb.RoutingBound(sizes, table)
            t = [brute_trace(sizes, table, j) for j in range(4)]
            for k in range(1, min(3, rb.k2) + 1):
                h = sum((-1) ** (k - j) * comb(k, j) * t[j]
                        for j in range(k + 1))
                self.assertGreaterEqual(rb.h[k], h)

    def test_tv_bound_against_exact_chain(self):
        for sizes, table in self.CASES[:3]:
            rb = prb.RoutingBound(sizes, table)
            for R, tv in enumerate(exact_chain_tv(sizes, table, 3), 1):
                self.assertLessEqual(tv, rb.tv(R))

    def test_n500_headline_chain(self):
        rb = prb.RoutingBound((50,) * 10)
        self.assertEqual(rb.h[1], 0)
        self.assertEqual(rb.h[2], F(9, 490) ** 2)
        self.assertLess(rb.tv(4), F(1, 10000))

    def test_low_degrees_are_exact(self):
        """Against the labelled one- and two-card chains, by matrix powers."""
        for sizes, table in self.CASES:
            p, rb = len(sizes), prb.RoutingBound(sizes, table)
            self.assertEqual(rb.low_degrees(1), (rb.h[1], rb.h[2]))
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
            self.assertEqual(rb.low_degrees(3), (t1 - 1, t2 - 2 * t1 + 1))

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
        self.assertLess(rb.tv(4), F(1, 1000))
        self.assertGreater(rb.log_dim[500], 295 * prb.log(10))


if __name__ == "__main__":
    unittest.main()
