#!/usr/bin/env python3
"""Independent exact signed-pair eigenfunction oracle; no production imports.

Enumerate literal named-card outgoing/returning choices and conditional fibers.
Checks the microscopic eigenfunction identity, nonzero projected modes,
orthogonality, completeness, and reconstruction of all macrostate rows.
This is evidence for the proof strategy, not a Lean proof.
"""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
import argparse


def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def subsets(xs, k):
    return [frozenset(s) for s in combinations(xs, k)]


def eigenvalue(N, m, k, j):
    n = N - m
    return F(sum((-1)**a*C(j,a)*C(m-j,k-a)*C(n-j,k-a)
                 for a in range(j+1)), C(m,k)*C(n,k))


def signed_mode(S, r, j):
    value = 1
    for i in range(j):
        value *= int(i in S) - int(r+i in S)
    return value


def dot(pi, f, g):
    return sum(w*a*b for w,a,b in zip(pi,f,g))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-deck', type=int, default=8)
    args = parser.parse_args()
    configs = micro = macro = basis_checks = 0
    for N in range(2, args.max_deck+1):
        cards = frozenset(range(N))
        for m in range(1,N):
            states = subsets(range(N),m)
            n = N-m
            for r in range(N+1):
                marks = frozenset(range(r))
                fibers = defaultdict(list)
                for S in states:
                    fibers[len(S & marks)].append(S)
                xs = sorted(fibers)
                d = min(m,n,r,N-r)
                assert len(xs) == d+1
                pi = [F(len(fibers[x]),len(states)) for x in xs]
                Fs = [{S:signed_mode(S,r,j) for S in states} for j in range(d+1)]
                fs = [[F(sum(Fj[S] for S in fibers[x]),len(fibers[x])) for x in xs]
                      for Fj in Fs]
                assert fs[0] == [F(1)]*len(xs)
                assert all(f[-1]>0 for f in fs)
                assert all(dot(pi,fs[i],fs[j]) == 0 for i in range(d+1) for j in range(i))
                assert all(dot(pi,f,f)>0 for f in fs)
                lam_one=[eigenvalue(N,m,1,j) for j in range(d+1)]
                assert all(lam_one[j]>lam_one[j+1] for j in range(d))
                assert all(lam_one[j]==1-F(j*(N+1-j),m*n) for j in range(d+1))
                basis_checks += 1
                for k in range(min(m,n)+1):
                    denom=C(m,k)*C(n,k)
                    lam=[eigenvalue(N,m,k,j) for j in range(d+1)]
                    rows={}
                    for S in states:
                        reachable=[(S-A)|B for A in subsets(sorted(S),k)
                                   for B in subsets(sorted(cards-S),k)]
                        assert len(reachable)==denom and len(set(reachable))==denom
                        for Fj,l in zip(Fs,lam):
                            assert sum(Fj[T] for T in reachable)==denom*l*Fj[S], (N,m,r,k,S)
                            micro += 1
                        rows[S]=Counter(len(T&marks) for T in reachable)
                    P=[]
                    for x in xs:
                        counts=rows[fibers[x][0]]
                        assert all(rows[S]==counts for S in fibers[x])
                        P.append([F(counts[y],denom) for y in xs])
                    for i in range(d+1):
                        for j,(f,l) in enumerate(zip(fs,lam)):
                            assert sum(w*v for w,v in zip(P[i],f))==l*f[i]
                            macro += 1
                        for y in range(d+1):
                            recon=pi[y]*sum(l*f[i]*f[y]/dot(pi,f,f) for l,f in zip(lam,fs))
                            assert recon==P[i][y],(N,m,r,k,i,y)
                    configs += 1
    print(f'PASS: {configs} configurations; {micro} microscopic eigenfunction identities; '
          f'{macro} macrostate eigenfunction identities; {basis_checks} complete common orthogonal bases; all rows reconstructed exactly.')
    print('Independent finite oracle; not a Lean proof.')


if __name__=='__main__':
    main()
