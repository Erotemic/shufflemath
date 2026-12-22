"""Validation of dev/human_shuffle_planner/plancherel_routing_bound.py.

Every quantity is compared with an independent brute-force enumeration.
"""
import importlib.util
import unittest
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path

_P = (Path(__file__).resolve().parents[1]
      / "dev/human_shuffle_planner/plancherel_routing_bound.py")
_spec = importlib.util.spec_from_file_location("plancherel_routing_bound", _P)
prb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(prb)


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
                self.assertLessEqual(tv, prb.sqrt_up(rb.chi2(R)) / 2)

    def test_dim_lower_bound(self):
        def parts(n, mx, rows):
            if n == 0:
                yield ()
            elif rows:
                for a in range(min(n, mx), 0, -1):
                    for rest in parts(n - a, a, rows - 1):
                        yield (a,) + rest
        n, p, top = 14, 4, 9
        lo = prb.min_dim_lower(n, p, top)
        for lam in parts(n, top, p):
            conj = [sum(x > j for x in lam) for j in range(lam[0])]
            hooks = 1
            for i, x in enumerate(lam):
                for j in range(x):
                    hooks *= x - j + conj[j] - i - 1
            self.assertGreaterEqual(F(factorial(n), hooks), lo)

    def test_n500_headline_chain(self):
        rb = prb.RoutingBound((50,) * 10)
        self.assertEqual(rb.h[1], 0)
        self.assertEqual(rb.h[2], F(9, 490) ** 2)
        self.assertLess(prb.sqrt_up(rb.chi2(4)) / 2, F(1, 10000))

    def test_dim_lower_hook_against_exact(self):
        """min_dim_lower_hook is a valid lower bound on dim S^lam for every
        lam |- n, <= p rows, lam_1 <= top (k = n - lam_1 >= 1), checked by
        exhaustive hook-length enumeration; and it dominates the relaxed
        polytope bound (chi2 takes the max, so both must be sound)."""
        def parts(n, mx, rows):
            if n == 0:
                yield ()
            elif rows:
                for a in range(min(n, mx), 0, -1):
                    for rest in parts(n - a, a, rows - 1):
                        yield (a,) + rest

        def exact_dim(n, lam):
            v, k = factorial(n), len(lam)
            for i, x in enumerate(lam):
                for j in range(x):
                    arm = x - j - 1
                    leg = sum(1 for r in range(i + 1, k) if lam[r] > j)
                    v //= arm + leg + 1
            return v

        for n in range(2, 22):
            for p in range(2, 8):
                for top in range(1, n):          # top <= n-1 keeps k >= 1
                    lo = prb.min_dim_lower_hook(n, p, top)
                    if lo is None:
                        continue
                    poly = prb.min_dim_lower(n, p, top)
                    if poly is not None:
                        self.assertGreaterEqual(lo, poly,
                                                msg=f"n={n} p={p} top={top}")
                    for lam in parts(n, top, p):
                        self.assertGreaterEqual(exact_dim(n, lam), lo,
                                                msg=f"n={n} p={p} top={top} "
                                                    f"lam={lam}")

    def test_dim_lower_hook_n1000_tail(self):
        """At the N=1000 R=7 split (top = 709) the hook bound lifts the tail
        dimension from the relaxed polytope's ~e^130 to ~e^598, which is what
        closes the certificate; pin dominance and a conservative magnitude."""
        n, p, top = 1000, 20, 709
        lo = prb.min_dim_lower_hook(n, p, top)
        poly = prb.min_dim_lower(n, p, top)
        self.assertIsNotNone(lo)
        self.assertGreaterEqual(lo, poly)
        # e^598 ~ 2^863; require at least 2^855 (exact rational comparison)
        self.assertGreater(lo, F(2) ** 855)
        # and the R=6 split (top = 799) still clears the k=201 wall
        lo6 = prb.min_dim_lower_hook(n, p, 799)
        self.assertGreater(lo6, F(2) ** 700)


class TestMixedPasses(unittest.TestCase):
    """_mixed_passes: exact-DP min-total per-pile pass vector (guide §5.2,
    addendum 18).  Greedy water-filling is invalid because d(s, r) is not
    convex in r (flat at 1.0 below the mixing threshold, then steep decay),
    so these tests pin minimality by brute force, not by construction."""

    def test_n500_mixed_vector_minimal_and_feasible(self):
        # The winning N=500 eps=1/1000 p=10 R=4 budget: (eps - chain)/5 with
        # chain = sqrt(chi2(4))/2 ~ 2.0099e-5.
        rb = prb.RoutingBound((50,) * 10)
        chain = prb.sqrt_up(rb.chi2(4)) / 2
        budget = (F(1, 1000) - chain) / 5
        mv = prb._mixed_passes((50,) * 10, float(budget), 26)
        self.assertIsNotNone(mv)
        self.assertEqual(len(mv), 10)
        self.assertEqual(sum(mv), 211)      # 9 piles at 21 + one at 22
        # exact-rational feasibility of the returned vector
        self.assertLessEqual(sum(prb.d(50, r) for r in mv), budget)
        # the uniform baselines bracket it: 21 infeasible, 22 feasible but
        # 9 actions/route more expensive (5176 s -> 5041 s at R+1 = 5 blocks)
        self.assertGreater(sum(prb.d(50, 21) for _ in range(10)), budget)
        self.assertLess(sum(prb.d(50, 22) for _ in range(10)), budget)

    def test_infeasible_budgets_return_none(self):
        self.assertIsNone(prb._mixed_passes((50,) * 10, 1e-9, 26))
        # r_max = 1: every pile stuck at d(50, 1) = 1, total residual 10
        self.assertIsNone(prb._mixed_passes((50,) * 10, 1e-6, 1))

    def test_heterogeneous_sizes_brute_force_minimal(self):
        sizes = (50, 49)
        budget = 4e-4
        mv = prb._mixed_passes(sizes, budget, 26)
        self.assertIsNotNone(mv)
        self.assertEqual(len(mv), 2)
        self.assertLessEqual(sum(prb.d(s, r) for s, r in zip(sizes, mv)),
                             F(budget))
        # no vector with a smaller total is feasible (exhaustive check)
        for t in range(2, sum(mv)):
            feasible = any(
                sum(prb.d(s, r) for s, r in zip(sizes, v)) <= F(budget)
                for v in product(range(1, 27), repeat=2) if sum(v) == t)
            self.assertFalse(feasible,
                             f"total {t} was feasible; DP missed it")

    def test_fmt_r(self):
        self.assertEqual(prb._fmt_r((21, 21, 21)), "21")
        self.assertEqual(prb._fmt_r((21, 22, 21)), "21-22 mixed")


if __name__ == "__main__":
    unittest.main()
