"""Exact independent checks for follow-up to 0fd514b, not Lean proofs.

Run from repository root; uses previous independent check_new_math evaluator.
No large label space or deck type enumeration. Small cases deliberately include
biased IID labels, all-equal labels, endpoints, nonidentity starts and unequal
left/right pile sizes. The finite search checks certificate optimality only.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '2026-11-28-literature'))
from check_new_math import local_tv, pair_tv


def selected(w, k):
    return frozenset(sorted(range(len(w)), key=lambda i: (w[i], i))[:k])


def boundary(w, k):
    if k == 0 or k == len(w):
        return frozenset()
    s = sorted(w)
    if s[k-1] != s[k]:
        return frozenset()
    return frozenset(i for i, x in enumerate(w) if x == s[k-1])


def removed_event(w, k, i):
    return 0 < k < len(w) and w[i] == sorted(w[:i] + w[i+1:])[k-1]


def joint_bound(n, a, k):
    return min(F(1), F(n, 4*a)) if 0 < k < n else F(0)


def check_projection():
    cases = words = points = 0
    for n in range(2, 7):
        for p in [(F(1),), (F(1,2),)*2, (F(1,3),)*3, (F(1,4),)*4,
                  (F(1,5),F(4,5)), (F(0),F(1,4),F(3,4)),
                  (F(1,10),F(2,10),F(3,10),F(4,10))]:
            a = len(p)
            for k in range(n+1):
                actual, reference = Counter(), Counter()
                expected_b = mismatch = F(0)
                coord = [F(0)] * n
                for w in product(range(a), repeat=n):
                    wt = prod(p[x] for x in w)
                    S = selected(w,k)
                    B = boundary(w,k)
                    for i in range(n):
                        ev = removed_event(w,k,i)
                        assert ev == (i in B), (w,k,i,B)
                        if ev:
                            coord[i] += wt
                        points += 1
                    actual[S] += wt
                    expected_b += wt*len(B)
                    if B:
                        t = len(B & S)
                        assert 0 < t < len(B)
                        q = 1-F(1,comb(len(B),t))
                        assert q <= F(len(B),4)
                        mismatch += wt*q
                        # Conditional random tie breaker chooses all t-subsets
                        # uniformly. No need to enumerate all n! priorities.
                        for X in combinations(B,t):
                            reference[(S-B) | frozenset(X)] += wt / comb(len(B),t)
                    else:
                        reference[S] += wt
                    words += 1
                assert expected_b == sum(coord)
                if 0 < k < n:
                    assert all(x <= max(p) for x in coord)
                    if len(set(p)) == 1:
                        assert expected_b == F(n,a)
                else:
                    assert expected_b == 0
                U = {frozenset(s): F(1,comb(n,k)) for s in combinations(range(n),k)}
                assert reference == U, (n,p,k)
                assert sum(actual.values()) == 1
                tv = sum(abs(actual[s]-U[s]) for s in U)/2
                assert tv <= mismatch <= expected_b/4 <= F(n,4)*max(p)
                cases += 1
    print(f'Projection: {cases} fair/biased laws, {words} weighted label words, {points} deletion-event identities')


def check_tie_uniform_small():
    cases = 0
    for n in range(2,6):
        perms = tuple(permutations(range(n)))
        for w in product(range(3), repeat=n):
            for k in range(1,n):
                S = selected(w,k)
                B = boundary(w,k)
                agree = sum(S == frozenset(sorted(range(n),key=lambda i:(w[i],q[i]))[:k]) for q in perms)
                assert F(agree,len(perms)) == (F(1,comb(len(B),len(S & B))) if B else F(1))
                cases += 1
    print(f'Priority-permutation conditional agreement: {cases} cases')


def cut_law(m,n):
    return tuple(F(comb(m,k)*comb(n,k),comb(m+n,m)) for k in range(min(m,n)+1))


def check_physical_cut():
    cases=0
    for m,n in [(1,1),(2,2),(2,3),(3,2),(1,4),(3,3)]:
        N=m+n
        ps=tuple(permutations(range(m)))
        qs=tuple(permutations(range(m,N)))
        w=cut_law(m,n)
        assert sum(w)==1
        for d in (tuple(range(N)),tuple(range(1,N))+(0,)):
            count=Counter()
            for p,q in product(ps,qs):
                x=tuple(d[i] for i in p+q)
                for k,wk in enumerate(w):
                    y=x[:m-k]+x[m:m+k]+x[m-k:m]+x[m+k:]
                    for p2,q2 in product(ps,qs):
                        z=tuple(y[i] for i in p2+q2)
                        count[z]+=wk / (len(ps)*len(qs))**2
            assert len(count)==factorial(N) and all(t==F(1,factorial(N)) for t in count.values())
            cases+=1
    print(f'Physical H; sampled block swap; H: {cases} all-output exact laws (incl. unequal piles, nonidentity start)')


@lru_cache(None)
def precut(m,n,r,s):
    # For a common sampled k, conditional coupling errors independent across
    # the two piles. Bound with product success, then average over k exactly.
    w=cut_law(m,n)
    return sum(wk * (1-(1-joint_bound(m,2**r,k))*(1-joint_bound(n,2**s,k)))
               for k,wk in enumerate(w))


def search(eps=F(1,1000), limit=68):
    m,n=50,49
    w=cut_law(m,n)
    assert sum(w)==1
    witness=precut(m,n,16,16)+pair_tv(m,n,17,17)
    simple=F(m+n,4*2**16)+pair_tv(m,n,17,17)
    assert witness <= simple < eps
    # For each total, find least sufficient bound in each independent phase.
    # Marginal exact TV <= product TV, so skipping a pair with either
    # marginal >= eps cannot remove a feasible candidate.
    L=[local_tv(m,2**r) for r in range(limit+1)]
    R=[local_tv(n,2**s) for s in range(limit+1)]
    pre,post={},{}
    for t in range(limit+1):
        pc=[]; qc=[]
        for r in range(t+1):
            s=t-r
            projected=precut(m,n,r,s)
            full=pair_tv(m,n,r,s) if max(L[r],R[s]) < eps else F(1)
            p=min(projected,full)
            if p < eps: pc.append((p,r,s))
            if full < eps: qc.append((full,r,s))
        if pc: pre[t]=min(pc)
        if qc: post[t]=min(qc)
    vals=[(t+u,p+q,r,s,v,z) for t,(p,r,s) in pre.items() for u,(q,v,z) in post.items()
          if t+u<=limit and p+q<eps]
    best=min(vals)
    assert best[0]==66, best
    print(f'66-riffle witness simple sum: {float(simple):.12g}; with independent coupling and exact cut weights: {float(witness):.12g}')
    print(f'Minimum in bounded certificate family (r+s+v+z <= {limit}): {best[0]}, budget {float(best[1]):.12g}, pre {best[2:4]}, post {best[4:6]}')


def select(xs, cost, budget, eps):
    best=None
    for x in xs:
        if budget(x)<eps and (best is None or (cost(x),budget(x),x)<(cost(best),budget(best),best)):
            best=x
    return best


def check_fold():
    # Adversarial weighted scenarios, including zero costs and infeasible/empty.
    # This is a test of the generic fold contract, not the physical TV theorem.
    cases=0
    for T in range(7):
        xs=[(r,s) for r in range(T+1) for s in range(T-r+1)]
        assert len(xs)==(T+1)*(T+2)//2 and len(set(xs))==len(xs)
        for a,b in product(range(4), repeat=2):
            cost=lambda x: a*x[0]+b*x[1]
            budget=lambda x: F(1,2**x[0])+F(1,2**x[1])
            for eps in [F(0),F(1,4),F(1,2),F(1),F(3)]:
                good=[x for x in xs if budget(x)<eps]
                want=min(good,key=lambda x:(cost(x),budget(x),x)) if good else None
                assert select(xs,cost,budget,eps)==want
                assert select(reversed(xs),cost,budget,eps)==want
                assert select([],cost,budget,eps) is None
                cases+=1
    print(f'Weighted bounded-selection contract: {cases} exact scenarios (including strict threshold and zero costs)')


if __name__ == '__main__':
    check_projection()
    check_tie_uniform_small()
    check_physical_cut()
    check_fold()
    search()
