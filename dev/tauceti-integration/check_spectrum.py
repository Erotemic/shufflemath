#!/usr/bin/env python3
"""Exact independent finite Bernoulli-Laplace spectral oracle (stdlib only).

Not a Lean proof or production implementation. Named-card enumeration checks
small-state rows without relying on the production combinatorial formula.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import sys


def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def states(N, m, r):
    return range(max(0, r - (N - m)), min(m, r) + 1)


def stationary(N, m, r):
    return [F(C(r, x) * C(N - r, m - x), C(N, m)) for x in states(N, m, r)]


def literal_matrix(N, m, r, k):
    cards = set(range(N))
    marked = set(range(r))
    xs = list(states(N, m, r))
    rows = []
    for x in xs:
        left = set(range(x)) | set(range(r, r + m - x))
        right = cards - left
        counts = Counter(len(((left - set(a)) | set(b)) & marked)
                         for a in combinations(sorted(left), k)
                         for b in combinations(sorted(right), k))
        den = C(m, k) * C(N - m, k)
        assert sum(counts.values()) == den
        rows.append([F(counts[y], den) for y in xs])
    return rows


def eigenvalue(N, m, k, j):
    """Johnson distance-k eigenvalue, valid for j <= min(m,N-m)."""
    n = N - m
    return F(sum((-1)**a * C(j, a) * C(m-j, k-a) * C(n-j, k-a)
                 for a in range(j+1)), C(m, k)*C(n, k))


def leading_coefficient(N, m, k, j):
    """Independent binomial moment leading coefficient (basis C(x,j))."""
    n = N - m
    return sum((-1)**(j-a) * C(j, a) * F(C(m-a,k),C(m,k)) *
               F(C(n-j+a,k-j+a),C(n,k)) for a in range(j+1))


def dot(p, f, g):
    return sum(w*a*b for w,a,b in zip(p,f,g))


def orthogonal_basis(xs, pi):
    basis = []
    for j in range(len(xs)):
        f = [F(C(x,j)) for x in xs]
        for g in basis:
            c = dot(pi,f,g)/dot(pi,g,g)
            f = [a-c*b for a,b in zip(f,g)]
        assert dot(pi,f,f)>0
        basis.append(f)
    return basis


def mulvec(P, f):
    return [sum(a*b for a,b in zip(row,f)) for row in P]


def step(mu,P):
    return [sum(mu[i]*P[i][j] for i in range(len(mu))) for j in range(len(mu))]


def tv(a,b):
    return sum(abs(x-y) for x,y in zip(a,b))/2


def check_case(N,m,r,k,production=None):
    xs=list(states(N,m,r))
    pi=stationary(N,m,r)
    P=literal_matrix(N,m,r,k)
    assert sum(pi)==1 and min(pi)>0
    assert all(sum(row)==1 and min(row)>=0 for row in P)
    assert step(pi,P)==pi
    assert all(pi[i]*P[i][j]==pi[j]*P[j][i]
               for i in range(len(xs)) for j in range(len(xs)))
    if production is not None:
        got_xs, got_P=production(N,m,r,k)
        assert list(got_xs)==xs and got_P==P,(N,m,r,k,"production mismatch")
    basis=orthogonal_basis(xs,pi)
    lam=[eigenvalue(N,m,k,j) for j in range(len(xs))]
    assert lam[0]==1
    for j,f in enumerate(basis):
        assert lam[j]==leading_coefficient(N,m,k,j),(N,m,r,k,j)
        assert mulvec(P,f)==[lam[j]*a for a in f],(N,m,r,k,j,"eigenfunction")
    # Verify exact spectral expansion and both TV inequalities (no floats).
    # The rho here includes nonconstant modes with eigenvalue 1.
    rho=max(map(abs,lam[1:]),default=F(0))
    for i in range(len(xs)):
        mu=[F(j==i) for j in range(len(xs))]
        for t in range(4):
            spectral=[pi[y]*sum(l**t*f[i]*f[y]/dot(pi,f,f)
                                for l,f in zip(lam,basis)) for y in range(len(xs))]
            assert spectral==mu
            d=tv(mu,pi)
            for l,f in zip(lam[1:],basis[1:]):
                assert d>=abs(l)**t*abs(f[i])/(max(f)-min(f))
            assert 4*d*d <= rho**(2*t)*(1/pi[i]-1)
            mu=step(mu,P)
    return len(xs), len(xs)**2


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-deck',type=int,default=8)
    parser.add_argument('--production',action='store_true',help='also compare existing spectral_higher_mode transition_matrix on its legal positive-k domain')
    args=parser.parse_args()
    production=None
    if args.production:
        root=Path(__file__).resolve().parents[2]
        sys.path.insert(0,str(root))
        from experiments.spectral_higher_mode import transition_matrix
        production=transition_matrix
    count=rows=entries=0
    for N in range(2,args.max_deck+1):
        for m in range(1,N):
            for r in range(N+1):
                for k in range(min(m,N-m)+1):
                    a,b=check_case(N,m,r,k,production if k else None)
                    count+=1; rows+=a; entries+=b
    # Explicit positive and negative controls.
    assert [eigenvalue(8,4,2,j) for j in range(5)]==[1,0,F(-1,6),0,F(1,6)]
    p=stationary(5,1,1)
    M=literal_matrix(5,1,1,1)
    assert max(tv(row,p) for row in M)==F(1,5)<F(1,4)
    lam=[eigenvalue(99,50,25,j) for j in range(50)]
    assert lam[1]==lam[2]==F(-1,98)
    assert lam[3]==lam[4]==F(36,112847)
    assert max(map(abs,lam[1:]))==F(1,98)
    assert all(eigenvalue(99,50,25,j)==leading_coefficient(99,50,25,j) for j in range(50))
    # Shared eigenfunctions for varying k: a mixed run from each small state.
    N,m,r=8,4,4
    pi=stationary(N,m,r); xs=list(states(N,m,r)); basis=orthogonal_basis(xs,pi)
    ks=(1,2,3,1)
    for i in range(len(xs)):
        mu=[F(i==j) for j in range(len(xs))]
        prod=[F(1)]*len(xs)
        for k in ks:
            mu=step(mu,literal_matrix(N,m,r,k))
            prod=[a*eigenvalue(N,m,k,j) for j,a in enumerate(prod)]
        assert mu==[pi[y]*sum(l*f[i]*f[y]/dot(pi,f,f) for l,f in zip(prod,basis)) for y in range(len(xs))]
    print(f'PASS: {count} configurations, {rows} literal transition rows, {entries} matrix entries; exact eigenfunctions, spectral expansions, TV inequalities, mixed-k composition.')
    print('Commander nonconstant rho =',max(map(abs,lam[1:])), '; absolute gap =',1-max(map(abs,lam[1:])))
    print('Commander modes 1..4:',*[str(v) for v in lam[1:5]])
    print('These checks are independent evidence, NOT compiler-verified general theorems.')

if __name__=='__main__':
    main()
