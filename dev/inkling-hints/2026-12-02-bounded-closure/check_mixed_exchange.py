#!/usr/bin/env python3
"""Independent exact oracle for the bounded mixed-k completion, not a Lean proof.

No permutation enumeration at N=99. Integer count vectors have one shared
positive denominator. Literal membership subsets are enumerated only at N<=7.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial
import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'experiments'))
from literature_model_checks import fixed_exchange_tv, product_tv, single_tv, eulerian

EPS = F(1, 1000)


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def states(N, m, r):
    return tuple(range(max(0, r - (N - m)), min(m, r) + 1))


@lru_cache(None)
def transition(N, m, r, k):
    """Independent outgoing a,b count; compare with Lean transitionNumerator."""
    xs = states(N, m, r)
    denom = choose(m, k) * choose(N - m, k)
    assert denom > 0
    rows = []
    for x in xs:
        row = Counter()
        for a in range(k + 1):
            u = choose(x, a) * choose(m - x, k - a)
            for b in range(k + 1):
                v = choose(r - x, b) * choose(N - m - (r - x), k - b)
                if u and v:
                    row[x - a + b] += u * v
        assert set(row) <= set(xs)
        assert sum(row.values()) == denom
        rows.append(tuple(row[y] for y in xs))
    return denom, tuple(rows)


@lru_cache(None)
def run_counts(N, m, r, x0, ks):
    xs = states(N, m, r)
    assert x0 in xs
    if not ks:
        return 1, tuple(int(x == x0) for x in xs)
    D, w = run_counts(N, m, r, x0, ks[:-1])
    d, mat = transition(N, m, r, ks[-1])
    v = tuple(sum(w[i] * row[j] for i, row in enumerate(mat))
              for j in range(len(xs)))
    assert sum(v) == D * d
    return D * d, v


def exchange_tv(N, m, r, x0, ks):
    D, w = run_counts(N, m, r, x0, ks)
    H = choose(N, m)
    h = tuple(choose(r, x) * choose(N - r, m - x)
              for x in states(N, m, r))
    assert sum(h) == H
    return F(sum(abs(v * H - u * D) for v, u in zip(w, h)), 2 * D * H)


@lru_cache(None)
def product_tv_integer(m, n, r, s):
    """Grouped TV by descent counts, independently checked against old oracle."""
    a, b = 2**r, 2**s
    H, D = factorial(m) * factorial(n), a**m * b**n
    return F(sum(c * d * abs(choose(a + m - 1 - i, m) *
                                choose(b + n - 1 - j, n) * H - D)
                 for i, c in enumerate(eulerian(m))
                 for j, d in enumerate(eulerian(n))), 2 * D * H)


def literal_step(law, N, k):
    out = Counter()
    for S, weight in law.items():
        complement = set(range(N)) - S
        d = choose(len(S), k) * choose(len(complement), k)
        for U in combinations(sorted(S), k):
            for V in combinations(sorted(complement), k):
                out[(S - set(U)) | frozenset(V)] += weight / d
    assert sum(out.values()) == 1
    return out


def check_small():
    rows = runs = 0
    for N in range(2, 8):
        for m in range(1, N):
            r = m
            xs = states(N, m, r)
            S0 = frozenset(range(m))
            all_memberships = tuple(map(frozenset, combinations(range(N), m)))
            ks_all = tuple(range(0, min(m, N-m) + 1))
            for k in ks_all:
                d, mat = transition(N, m, r, k)
                for S in all_memberships:
                    law = literal_step({S:F(1)}, N, k)
                    macro = Counter()
                    for T, v in law.items():
                        macro[len(T & S0)] += v
                    row = mat[xs.index(len(S & S0))]
                    assert tuple(macro[x] for x in xs) == tuple(F(v, d) for v in row)
                    rows += 1
            # Include zero and heterogeneous steps; literal uniformity within count
            # shells, not just their total weights, is crucial for the TV identity.
            for ks in [()] + list(product(ks_all, repeat=1)) + list(product(ks_all, repeat=2)):
                law = {S0: F(1)}
                for k in ks:
                    law = literal_step(law, N, k)
                D, w = run_counts(N, m, r, m, ks)
                for T in all_memberships:
                    x = len(T & S0)
                    fiber = choose(r, x) * choose(N-r, m-x)
                    assert law.get(T, 0) == F(w[xs.index(x)], D*fiber)
                tv = sum(abs(law.get(T, 0) - F(1,len(all_memberships)))
                         for T in all_memberships)/2
                assert tv == exchange_tv(N, m, r, m, ks)
                runs += 1
    for m,n in [(2,2),(3,4),(5,6),(50,49)]:
        for r,s in [(0,1),(2,3),(16,16),(17,16)]:
            assert product_tv_integer(m,n,r,s) == product_tv(m,n,r,s)
    from optimizer_report import Q3_LEAN
    assert exchange_tv(99,50,50,50,(25,)*3) == fixed_exchange_tv(99,50,25,3) == Q3_LEAN
    six = 5*F(8,9)**80 + F(3,2**14)
    assert six < EPS
    print(f'Six-card scalar witness: {float(six):.12g}')
    print(f'Literal subset rows: {rows}; shell-lift mixed runs: {runs}; product-TV and q3 checks passed')


def frontier(points):
    """One representative per nondominated (cost, certified upper bound)."""
    out, best = [], None
    for cost, bound, name in sorted(points):
        if best is None or bound < best:
            out.append((cost,bound,name))
            best = bound
    return out


def report(ce, per_card, cl, cr, cc, cf):
    # 121 ordered exchange lists, 64 terminal pairs. No quotient by reordering.
    seqs = [ks for t in range(5) for ks in product((24,25,26), repeat=t)]
    q = {ks: exchange_tv(99,50,50,50,ks) for ks in seqs}
    pts = []
    feasible_by_count = Counter()
    for ks in seqs:
        for r,s in product(range(16,24),repeat=2):
            cost = sum(ce + per_card*k for k in ks) + cl*r + cr*s
            bound = min(F(1), q[ks] + product_tv_integer(50,49,r,s))
            pts.append((cost,bound,f'{ks}: {r}+{s}'))
            if bound < EPS:
                feasible_by_count[len(ks)] += 1
    feasible = [p for p in pts if p[1] < EPS]
    assert feasible
    assert feasible_by_count[3] and feasible_by_count[4]
    print('Feasible by exchange count:', dict(sorted(feasible_by_count.items())))
    print(f'Bounded family: {len(seqs)} exchange lists, {len(pts)} candidates, {len(feasible)} feasible')
    for k in [(),(25,),(25,25),(25,25,25),(24,25,26)]:
        print(f'  exchange-only TV {k}: {float(q[k]):.12g}')
    best = min(feasible)
    print(f'  best (cost, TV, plan): {best[0]}, {float(best[1]):.12g}, {best[2]}')
    front = frontier(feasible)
    print(f'  feasible cost/bound Pareto points: {len(front)}')
    witnesses = [
        (3*(ce+25*per_card)+22*cl+21*cr, q[(25,)*3]+F(1225,2**22)+F(1176,2**21), '43 local'),
        (3*(ce+25*per_card)+16*cl+16*cr, q[(25,)*3]+product_tv_integer(50,49,16,16), '32 local'),
        (cc+33*cl+33*cr, F(99,4*2**16)+product_tv_integer(50,49,17,17), '66 local + cut'),
        (17*cf, single_tv(99,17), '17 full'),
    ]
    for c,b,n in witnesses:
        assert b < EPS
        print(f'  {n}: cost {c}, budget {float(b):.12g}')
    print('  overall best among these witnesses and the declared family:', min(feasible+witnesses)[2])
    print('EXACT PYTHON COMPUTATION ONLY: mixed-family operational and executable Lean bridges must still be proved.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for key, default in [('exchange',5),('per-card',0),('left',1),('right',1),('cut',1),('full',5)]:
        p.add_argument('--'+key,type=int,default=default)
    args = p.parse_args()
    if min(vars(args).values()) < 0:
        p.error('costs must be nonnegative')
    check_small()
    report(args.exchange,args.per_card,args.left,args.right,args.cut,args.full)
