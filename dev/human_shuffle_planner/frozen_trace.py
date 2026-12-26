#!/usr/bin/env python3
"""Two piles of 50, half exchanged on every route: shares of statistics of 1 to 15 cards in a plan, bounded degree by degree.

Floating point, not a bound on the TV: degrees above 12 inside a pile and statistics of more than 15 cards are left out.
See docs/planning/proof-strategies/2026-12-25-degree-by-degree.md, "Freezing random cards".  Needs numpy, g++ and many cores.

    python3 dev/human_shuffle_planner/frozen_trace.py 8,12,8 8,11,8      # passes per pile, phase by phase
"""
import sys
import subprocess
from decimal import Decimal, getcontext
from fractions import Fraction as F
import tempfile
from pathlib import Path
from math import comb, factorial, sqrt

import numpy as np

from degree_norms import norm
from few_card_distance import centred, plan, powers, shares

s, K, CARDS = 50, 12, 15    # K: highest degree inside a pile
EXE=Path(tempfile.mkdtemp())/'frozen_trace'
subprocess.run(['g++','-O3','-march=native','-fopenmp',str(Path(__file__).with_suffix('.cpp')),'-o',str(EXE),'-lquadmath'],check=True)
def parts(n,m=None):
    m=n if m is None else m
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def f(l):
    n=sum(l)
    if n==0: return 1
    c=[sum(1 for x in l if x>j) for j in range(l[0])]; h=1
    for i,x in enumerate(l):
        for j in range(x): h*=x-j+c[j]-i-1
    return factorial(n)//h
def fix(nu,j): # dim of vectors of (s-|nu|,nu) fixed by S_{s-j}: remove a horizontal strip of s-j
    mu=(s-sum(nu),)+nu; tot=0
    def go(i,left,ka):
        nonlocal tot
        if i==len(mu):
            if left==0: tot+=f(tuple(x for x in ka if x))
            return
        lo=mu[i+1] if i+1<len(mu) else 0
        for x in range(lo,mu[i]+1):
            if mu[i]-x<=left: go(i+1,left-mu[i]+x,ka+(x,))
    go(0,s-j,()); return tot
E={k:[(f((s-k,)+nu) ,[fix(nu,j) for j in range(K+1)]) for nu in parts(k)] for k in range(K+1)}
def weights(nu):
    """Weights of the frozen averages whose sum has least eigenvalue nu[k] on degree k."""
    nu, w = [F(x) for x in nu], [F(0)] * (K + 1)
    for k in range(K, -1, -1):
        w[k] = max((nu[k] - sum(w[j] * F(fx[j], d) for j in range(k + 1, K + 1))) / F(fx[k], d) for d, fx in E[k])
    w[0] = 1 - sum(w[1:])
    return w


def norms(pw, r):
    """Norm of r passes on each degree inside a pile, less the uniform part."""
    one, two = (centred(m) for m in pw[r])
    a, b, c = shares(one, two)
    n1 = np.linalg.norm(one, 2)
    n2 = max(n1, sqrt(max(b, 0) / 1175), sqrt(c / 1176))
    return [1, n1, n2] + [norm(s, r, k) for k in range(3, K + 1)]


def clean(n0, n1):
    """Clean traces of a route between phases with these norms, for J = 0..CARDS cards."""
    getcontext().prec = 40
    args = [str(EXE), str(CARDS), str(K)] + [str(Decimal(x.numerator) / x.denominator) for x in weights(n0) + weights(n1)]
    return [float(x) for x in subprocess.run(args, capture_output=True, text=True, check=True).stdout.split()]


def main(plans):
    pw = powers(s, max(map(max, plans)))
    nu = {r: norms(pw, r) for r in {r for p in plans for r in p}}
    for p in plans:
        ends = [[x * x for x in nu[r]] if j in (0, len(p) - 1) else nu[r] for j, r in enumerate(p)]
        share = [comb(100, J) for J in range(CARDS + 1)]
        for a, b in zip(ends, ends[1:]):
            share = [x * y for x, y in zip(share, clean(a, b))]
        low = sum(plan(s, p, pw))
        print(p, 2 * sum(p), "passes | J = 1, 2 exact %.1e | J = 3..%d at most" % (low, CARDS), *("%.1e" % x for x in share[3:]),
              "| half the root %.2e" % (sqrt(low + sum(share[3:])) / 2), flush=True)


if __name__ == "__main__":
    main([[int(r) for r in a.split(",")] for a in sys.argv[1:]] or [[8, 12, 8]])
