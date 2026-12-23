#!/usr/bin/env python3
"""Exact checks for docs/related_work/2026-11-28-finite-model-implications.md.

Standard library only. These are mathematical computations, not Lean builds
or empirical observations. No randomness or network required.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import comb, factorial


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def exchange_weights(n, m):
    return tuple(F(comb(m,k)*comb(n-m,k),comb(n,m)) for k in range(min(m,n-m)+1))


def verify_exchange():
    rows=0
    for n in range(2,9):
        for m in range(1,n):
            states=list(map(frozenset, combinations(range(n),m)))
            weights=exchange_weights(n,m)
            assert sum(weights)==1
            for s in states:
                row=Counter()
                for k,w in enumerate(weights):
                    for a in combinations(s,k):
                        for b in combinations(set(range(n))-s,k):
                            row[(s-set(a))|set(b)] += w/(comb(m,k)*comb(n-m,k))
                assert len(row)==len(states) and all(row[t]==F(1,len(states)) for t in states)
                rows+=1
    return rows


@lru_cache(None)
def local_orders(deck, m):
    return tuple(a+b for a in permutations(deck[:m]) for b in permutations(deck[m:]))


def verify_random_cut():
    """Enumerate H D_w H directly on small ordered decks, not only membership."""
    rows=0
    for n in range(2,7):
        for m in range(1,n):
            # Relabeling transfers the identity row to every deterministic deck.
            d=tuple(range(n)); w=exchange_weights(n,m)
            row=Counter(); h=factorial(m)*factorial(n-m)
            for pre in local_orders(d,m):
                for k,p in enumerate(w):
                    cut=pre[k:]+pre[:k]
                    for post in local_orders(cut,m):
                        row[post]+=p/(h*h)
            assert len(row)==factorial(n) and set(row.values())=={F(1,factorial(n))}
            rows+=1
    return rows


def fixed_exchange_tv(n,m,k,t):
    """Original-pile count chain, exact finite arithmetic."""
    ell=n-m; xs=range(max(0,m-ell),m+1)
    target={x:F(choose(m,x)*choose(ell,m-x),choose(n,m)) for x in xs}
    row={m:F(1)}
    denom=choose(m,k)*choose(ell,k)
    for _ in range(t):
        next_row=Counter()
        for x,p in row.items():
            for a in range(k+1):
                ca=choose(x,a)*choose(m-x,k-a)
                if not ca:continue
                for b in range(k+1):
                    cb=choose(m-x,b)*choose(ell-m+x,k-b)
                    if cb:next_row[x-a+b]+=p*F(ca*cb,denom)
        assert sum(next_row.values())==1
        row=next_row
    return sum(abs(row.get(x,0)-q) for x,q in target.items())/2


def chain(n,m,k,tmax):
    """[q_0, ..., q_tmax]: exact exchange TVs in one integer sweep.

    Same values as repeated ``fixed_exchange_tv(n, m, k, t)`` calls, but the
    transition table is built once with integer arithmetic over a common
    denominator and a single ``Fraction`` is constructed per t (guide
    2026-12-23-3 §1.2).  ``fixed_exchange_tv`` stays as the test oracle.
    """
    l=n-m; lo=max(0,m-l); D=comb(m,k)*comb(l,k); C=comb(n,m)
    tgt=[comb(m,x)*comb(l,m-x) for x in range(m+1)]
    P=[None]*(m+1)
    for x in range(lo,m+1):
        A=[comb(x,a)*comb(m-x,k-a) for a in range(k+1)]
        B=[comb(m-x,b)*comb(l-m+x,k-b) for b in range(k+1)]
        r={}
        for a,ca in enumerate(A):
            if ca:
                for b,cb in enumerate(B):
                    if cb: r[x-a+b]=r.get(x-a+b,0)+ca*cb
        P[x]=r
    row=[0]*(m+1); row[m]=1; den=1; out=[]
    for t in range(tmax+1):
        out.append(F(sum(abs(row[x]*C-tgt[x]*den) for x in range(m+1)),
                     2*den*C))
        new=[0]*(m+1)
        for x,p in enumerate(row):
            if p:
                for y,w in P[x].items(): new[y]+=p*w
        row=new; den*=D
    return out


@lru_cache(None)
def eulerian(n):
    if n==0:return (1,)
    a=eulerian(n-1)
    return tuple((d+1)*(a[d] if d<len(a) else 0)+(n-d)*(a[d-1] if d else 0) for d in range(n))


@lru_cache(None)
def likelihoods(n,r):
    a=2**r; f=factorial(n)
    return tuple((count,F(choose(a+n-1-d,n)*f,a**n)) for d,count in enumerate(eulerian(n)))


@lru_cache(None)
def product_tv(m,n,r,s):
    f=factorial(m)*factorial(n)
    return sum(c*d*abs(x*y-1) for c,x in likelihoods(m,r) for d,y in likelihoods(n,s))/(2*f)


@lru_cache(None)
def single_tv(n,r):
    return sum(c*abs(x-1) for c,x in likelihoods(n,r))/(2*factorial(n))


def min_collision_budget(coeffs, target):
    # Exact optimality for equal costs: largest available marginal reductions.
    rs=[0]*len(coeffs); terms=list(map(F,coeffs))
    while sum(terms)>target:
        i=max(range(len(terms)),key=terms.__getitem__)
        terms[i]/=2; rs[i]+=1
    return rs,sum(terms)


def best_product_by_budget(m,n,b):
    return min((product_tv(m,n,r,b-r),r,b-r) for r in range(b+1))


def cut_collision(n,sizes):
    return F(sum(a*(a-1) for a in sizes),n*(n-1))


def verify_cut_histories():
    checks=0
    # Explicit independent uniform fixed-weight binary words, with stable
    # sorting at CURRENT positions. Condition on no repeated card histories.
    for n in range(2,6):
        for k in range(1,n):
            words=[tuple(int(i in ix) for i in range(n)) for ix in map(set,combinations(range(n),k))]
            # 3 rounds suffice to check the construction on these sizes.
            counts=Counter(); pair_ties=0; trials=0
            for ws in product(words,repeat=3):
                order=list(range(n)); histories=[() for _ in order]
                for w in ws:
                    for pos,card in enumerate(order): histories[card]=(w[pos],)+histories[card]
                    order=sorted(order,key=lambda card: histories[card][0])
                assert order==sorted(range(n),key=histories.__getitem__)
                pair_ties += histories[0]==histories[1]; trials+=1
                if len(set(histories))==n: counts[tuple(order)]+=1
            assert F(pair_ties,trials)==cut_collision(n,(k,n-k))**3
            if counts: assert len(counts)==factorial(n) and len(set(counts.values()))==1
            checks+=trials
    return checks


def source_word_tv(n,t,p):
    # p = probability of STAY, initial bit uniform, independent words.
    q=1-p; M=(n-1)*t
    return sum(abs(comb(M,s)*q**s*p**(M-s)-F(comb(M,s),2**M)) for s in range(M+1))/2


def verify_words():
    checks=0
    for n in range(2,7):
        for p in (F(1,4),F(1,2),F(3,4)):
            probs=[]
            for w in product((0,1),repeat=n):
                s=sum(a!=b for a,b in zip(w,w[1:]))
                probs.append(F(1,2)*(1-p)**s*p**(n-1-s)); checks+=1
            assert sum(probs)==1
            assert sum(abs(x-F(1,2**n)) for x in probs)/2==source_word_tv(n,1,p)
    return checks


def main():
    print('exchange rows:',verify_exchange())
    print('literal randomized cut reset rows:',verify_random_cut())
    print('fixed-cut histories:',verify_cut_histories())
    print('source words:',verify_words())
    for phases in (1,2,4):
        print('collision zero macro, phases', phases,min_collision_budget([1225,1176]*phases,F(1,1000)))
    # Two exact local reset phases: a feasible symmetric allocation, no claim
    # of global optimum. Triangle inequality sums phase product-TV.
    for r,s in [(15,15),(16,16),(16,17),(17,17),(18,18)]:
        d=product_tv(50,49,r,s)
        print('local product',r,s,float(d),'two phases',float(2*d))
    q3=fixed_exchange_tv(99,50,25,3)
    print('fixed k q3',float(q3))
    print('fixed k exact local terminal',float(q3+product_tv(50,49,16,16)))
    print('fixed k exact four reset phases',float(q3+4*product_tv(50,49,18,18)))
    assert q3+product_tv(50,49,16,16)<F(1,1000)
    assert q3+4*product_tv(50,49,18,18)<F(1,1000)
    assert 2*product_tv(50,49,17,17)<F(1,1000)
    assert sum(min_collision_budget([1225,1176]*2,F(1,1000))[0])==89
    print('whole deck thresholds')
    for n in (49,50,52,99):
        r=next(r for r in range(1,30) if single_tv(n,r)<F(1,1000))
        print(n,r,float(single_tv(n,r)), 'previous',float(single_tv(n,r-1)))
    w=exchange_weights(99,50)
    print('K mean',float(sum(k*v for k,v in enumerate(w))), 'K sd',float(sum((k-F(2450,99))**2*v for k,v in enumerate(w)))**.5)
    for p in (F(1,2), F(51,100),F(55,100),F(60,100)):
        print('word TV n=50,t=1 p=',p,float(source_word_tv(50,1,p)))

if __name__=='__main__':main()
