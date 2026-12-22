#!/usr/bin/env python3
"""Rigorous full-deck TV bound for dense overlap routing (all degrees at once).

Companion to docs/planning/proof-strategies/2026-12-22-plancherel-routing-certificate.md
(derivation there).  Protocol: (riffle every pile r times, fixed route) x R,
then riffle every pile r times and stack.  With T_J the J-card trace,

    h_k <= (T_J - 1) / C(J,k)                      (any k <= J <= N/2)
    chi2(R) <= sum_{1<=k<=K2} C(N,k) h_k^R  +  sum_{k>K2} d_lam^(1-R) pi(m)^(-R)
    TV <= sqrt(chi2)/2 + (R+1) * sum_i d_{n_i}(r).

All TV arithmetic is integer/rational and rounded UP.  This is a Python
certificate, not a Lean proof.

    python3 dev/human_shuffle_planner/plancherel_routing_bound.py [--n 500]
"""
from __future__ import annotations

import argparse
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "experiments")]

from experiments.human_shuffle.actions import Action, interpret  # noqa: E402
from experiments.human_shuffle.profile import load_profile  # noqa: E402
from experiments.human_shuffle.routing import (  # noqa: E402
    _final_stack_actions, _setup_cut_actions, balanced_overlap,
    balanced_sizes_p)
from literature_model_checks import single_tv  # noqa: E402

BITS = 2400
ONE = 1 << BITS


def up(x: F) -> int:
    """Smallest multiple of 2^-BITS that is >= x, as an integer."""
    return -((-x.numerator << BITS) // x.denominator)


def mul_up(a, b, deg):
    out = [0] * (min(deg, len(a) + len(b) - 2) + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:len(out) - i]):
                out[i + j] += x * y
    return [-((-v) >> BITS) for v in out]


def _row_poly(row, n):
    """sum_r z^r [sum_{|a|=r} prod_j C(m_j,a_j)^2 a_j!] / ((n)_r)^2."""
    poly = [1]
    for m in row:
        w = [comb(m, a) ** 2 * factorial(a) for a in range(m + 1)]
        new = [0] * (len(poly) + m)
        for i, x in enumerate(poly):
            for a, y in enumerate(w):
                new[i + a] += x * y
        poly = new
    return [up(F(v * factorial(n - r) ** 2, factorial(n) ** 2))
            for r, v in enumerate(poly)]


def trace_upper(sizes, table, jmax):
    """[T_0..T_jmax] upper bounds (F), by Cauchy-Schwarz over rows/columns."""
    def side(rows):
        acc, cache = [ONE], {}
        for row, n in zip(rows, sizes):
            key = (tuple(sorted(row)), n)
            if key not in cache:
                cache[key] = _row_poly(row, n)
            acc = mul_up(acc, cache[key], jmax)
        return acc
    a, b = side(table), side(tuple(zip(*table)))
    out = []
    for j in range(jmax + 1):
        x = a[j] if a[j] == b[j] else isqrt(a[j] * b[j]) + 1
        out.append(F(factorial(j) * x, ONE))
    return out


def h1_exact(sizes, table):
    """T_1 - 1; zero iff one card's next pile is exactly proportional."""
    return sum(F(m * m, sizes[i] * sizes[j]) for i, row in enumerate(table)
               for j, m in enumerate(row)) - 1


def h2_exact(sizes, table):
    """T_2 - 2 T_1 + 1 over the labelled two-card chain."""
    p = len(sizes)
    cells = [(i, j, table[i][j]) for i in range(p) for j in range(p)]
    ff = [n * (n - 1) for n in sizes]
    tot = sum(F(m * m, sizes[i] * sizes[j]) for i, j, m in cells)
    rowsum = [sum(F(table[i][j] ** 2, sizes[j]) for j in range(p)) for i in range(p)]
    colsum = [sum(F(table[i][j] ** 2, sizes[i]) for i in range(p)) for j in range(p)]
    # start from the "all different" product formula, then correct shared lines
    t2 = tot * tot
    for i in range(p):                              # same row, any columns
        t2 += rowsum[i] ** 2 * (F(1, ff[i]) - F(1, sizes[i] ** 2))
    for j in range(p):                              # same column, any rows
        t2 += colsum[j] ** 2 * (F(1, ff[j]) - F(1, sizes[j] ** 2))
    for i, j, m in cells:                           # same cell: exact weight
        ni, nj = sizes[i], sizes[j]
        used = F(m ** 4) * (F(1, ni ** 2 * nj ** 2)
                            + F(1, nj ** 2) * (F(1, ff[i]) - F(1, ni ** 2))
                            + F(1, ni ** 2) * (F(1, ff[j]) - F(1, nj ** 2)))
        t2 += F((m * (m - 1)) ** 2, ff[i] * ff[j]) - used
    return t2 - 2 * (1 + h1_exact(sizes, table)) + 1


def h_exact_constant(p, m, kmax):
    """Exact h_0..h_kmax for the constant p x p table m (pile size s = p m).

    log sum_a C(m,a)^2 a! x^a = sum c_n x^n turns the table sum into a sum
    over partitions rho of j:  T_j / j! = sum_rho prod(c_n^{m_n}/m_n!) L(p_rho)^2,
    L the functional t^r -> prod 1/(s)_{r_i}; then invert T_j = sum C(j,k) h_k.
    """
    s = p * m
    w = [F(comb(m, a) ** 2 * factorial(a)) for a in range(m + 1)]
    w += [F(0)] * kmax
    c = [F(0)] * (kmax + 1)
    for n in range(1, kmax + 1):
        c[n] = (n * w[n] - sum(j * c[j] * w[n - j] for j in range(1, n))) / n

    def parts(n, mx):
        if n == 0:
            yield ()
        for a in range(min(n, mx), 0, -1):
            for rest in parts(n - a, a):
                yield (a,) + rest

    def aut(rho):
        out = 1
        for a in set(rho):
            out *= factorial(rho.count(a))
        return out

    phi = [{rho: F(factorial(s - n), factorial(s) * aut(rho))
            for rho in parts(n, n)} if n <= s else {} for n in range(kmax + 1)]

    def mul(x, y):
        out = [{} for _ in range(kmax + 1)]
        for i in range(kmax + 1):
            for j in range(kmax + 1 - i):
                for a, u in x[i].items():
                    for b, v in y[j].items():
                        key = tuple(sorted(a + b, reverse=True))
                        out[i + j][key] = out[i + j].get(key, 0) + u * v
        return out

    acc, base, e = None, phi, p
    while e:
        if e & 1:
            acc = base if acc is None else mul(acc, base)
        e >>= 1
        if e:
            base = mul(base, base)
    t = []
    for n in range(kmax + 1):
        tot = F(0)
        for rho, v in acc[n].items():
            z = F(aut(rho)) * v * v
            for a in rho:
                z *= c[a]
            tot += z
        t.append(tot * factorial(n))
    return [sum((-1) ** (k - j) * comb(k, j) * t[j] for j in range(k + 1))
            for k in range(kmax + 1)]


@lru_cache(maxsize=None)
def min_dim_lower(n, p, top):
    """Lower bound on dim S^lam over lam |- n, <= p rows, lam_1 <= top.

    dim = n! prod_{i<j}(l_i-l_j)/prod l_i!, l_i = lam_i+p-i, factors >= 1.
    log (v+c)! is convex in v, so the max of prod (lam_i+p-i)! over the
    relaxed polytope {0 <= lam_i <= top, sum = n} is at a vertex: rows equal
    to top or 0 except one; larger offsets c gain more, so they are filled
    first.  Scan the position of the exceptional row.
    """
    if p * top < n:
        return None                      # no such partition: empty tail
    q, rem = divmod(n, top)
    if rem == 0:
        q, rem = q - 1, top
    worst = 0
    for i in range(p):
        others = [j for j in range(p) if j != i]
        lam = [0] * p
        for j in others[:q]:
            lam[j] = top
        lam[i] = rem
        assert sum(lam) == n
        v = 1
        for j in range(p):
            v *= factorial(lam[j] + p - 1 - j)
        worst = max(worst, v)
    return F(factorial(n), worst)


class RoutingBound:
    def __init__(self, sizes, table=None):
        self.sizes = tuple(sizes)
        self.table = table or balanced_overlap(self.sizes)
        self.n, self.p = sum(sizes), len(sizes)
        n = self.n
        self.jmax = n // 2
        self.k2 = self.jmax
        self.step = max(1, n // 50)
        T = trace_upper(self.sizes, self.table, self.jmax)
        self.T = T
        self.h = [F(1), h1_exact(self.sizes, self.table),
                  h2_exact(self.sizes, self.table)]
        for k in range(3, self.k2 + 1):
            self.h.append(min((T[j] - 1) / comb(j, k)
                              for j in range(k, self.jmax + 1)))
        cells = {m for row in self.table for m in row}
        if len(cells) == 1:
            ex = h_exact_constant(self.p, cells.pop(), min(12, self.k2))
            self.h[:len(ex)] = ex
        num = 1
        for s in self.sizes:
            num *= factorial(s) ** 2
        den = factorial(n)
        for row in self.table:
            for m in row:
                den *= factorial(m)
        self.inv_pi = F(den, num)      # 1 / P(overlap table = m)

    def chi2(self, R):
        """Upper bound on chi^2 after R routes, best low/high degree split."""
        count = comb(self.n + self.p - 1, self.p - 1)      # >= #partitions
        lo, best = F(0), None
        for k in range(1, self.k2 + 1):
            lo += comb(self.n, k) * self.h[k] ** R
            if k % self.step and k != self.k2:
                continue
            d = min_dim_lower(self.n, self.p, self.n - k - 1)
            hi = 0 if d is None else count * self.inv_pi ** R / d ** (R - 1)
            if best is None or lo + hi < best:
                best = lo + hi
        return best


def sqrt_up(x: F) -> F:
    s = 10 ** 30
    return F(isqrt(x.numerator * s * s // x.denominator) + 1, s)


@lru_cache(maxsize=None)
def d(s, r):
    return single_tv(s, r)


def best_plan(n, eps, profile, r_max=26, R_max=12):
    cap = profile.max_riffle_cards
    best = None
    p0 = -(-n // cap)
    for p in range(p0, p0 + 2):
        sizes = balanced_sizes_p(n, p)
        rb = RoutingBound(sizes)
        for R in range(1, R_max + 1):
            chain = sqrt_up(rb.chi2(R)) / 2
            if chain >= eps:
                continue
            for r in range(1, r_max + 1):
                tv = chain + (R + 1) * sum(d(s, r) for s in sizes)
                if tv <= eps:
                    break
            else:
                continue
            riffles = [Action("riffle", (i, r)) for i in range(p)]
            acts = list(_setup_cut_actions(sizes))
            for _ in range(R):
                acts += riffles + [Action("route_fixed", (rb.table,))]
            acts += riffles + _final_stack_actions(p)
            sec = interpret(profile, acts, n, model="ideal").total_seconds
            row = (sec, p, R, r, chain, tv)
            if best is None or row < best:
                best = row
            if R > 1 and chain < eps / 1000:
                break
    return best


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, action="append")
    ap.add_argument("--profile", default="reference_constant_time")
    args = ap.parse_args()
    prof = load_profile(str(ROOT / "examples/profiles" / f"{args.profile}.json"))
    for n in args.n or [500]:
        for eps in (F(1, 100), F(1, 1000)):
            best = best_plan(n, eps, prof)
            if best is None:
                print(f"N={n} eps={eps}: not certified by this bound")
                continue
            sec, p, R, r, chain, tv = best
            print(f"N={n} {args.profile} eps={eps}: U={float(sec):.1f}s  p={p} "
                  f"R={R} routes r={r}  chain<={float(chain):.3e} "
                  f"TV<={float(tv):.4e}", flush=True)


if __name__ == "__main__":
    main()
