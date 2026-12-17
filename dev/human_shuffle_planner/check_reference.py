#!/usr/bin/env python3
"""Run exact controls and illustrative large-deck witnesses; no Lean needed."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial
from reference import (
    add, forward_noise, local_step, tv, exact_tiny, one_card_gsr,
    ideal_pair_survival, uniform_component, finite_macro_q, local_chi2,
    randomized_routing, deterministic_routing, support_riffle_lower,
    budget_support_lower, routing_chi2, balanced_sizes,
)


def uniform_local_orders(deck, blocks):
    for choices in product(*(tuple(permutations(b)) for b in blocks)):
        out=list(deck)
        for block, order in zip(blocks,choices):
            for x,y in zip(block,order):
                out[x]=deck[y]
        yield tuple(out)


def ideal_step(law, blocks):
    out={}
    denom=1
    for b in blocks:
        denom*=factorial(len(b))
    for d,p in law.items():
        for e in uniform_local_orders(d,blocks):
            add(out,e,p/denom)
    return out


def finite_block_step(law,blocks,r):
    for block in blocks:
        for _ in range(r):
            out={}
            for d,p in law.items():
                for perm,w in forward_noise(len(block)):
                    new=list(d)
                    for x,y in zip(block,perm):
                        new[x]=d[block[y]]
                    add(out,tuple(new),p*w)
            law=out
    return law


def dist(p,q):
    return sum(abs(p.get(x,0)-q.get(x,0)) for x in p.keys()|q.keys())/2


def table_routes(sizes, r=None):
    """Literal random-table route, enumerate all abstract destination words.

    Small N only. Ideal (r=None) or actual finite GSR on every pile. Repeated
    table counts are aggregated first, then physical contiguous chunks moved.
    """
    n=sum(sizes)
    blocks=[]
    start=0
    for s in sizes:
        blocks.append(tuple(range(start,start+s)))
        start+=s
    initial={tuple(range(n)):F(1)}
    run=(lambda law: ideal_step(law,blocks)) if r is None else (lambda law: finite_block_step(law,blocks,r))
    source=run(initial)
    words=set(permutations(tuple(j for j,s in enumerate(sizes) for _ in range(s))))
    tables=Counter(tuple(tuple(sum(word[x]==j for x in block) for j in range(len(sizes)))
                         for block in blocks) for word in words)
    routed={}
    for table,count in tables.items():
        for d,p in source.items():
            dest=[[] for _ in sizes]
            for i,block in enumerate(blocks):
                at=block[0]
                for j,k in enumerate(table[i]):
                    dest[j].extend(d[at:at+k]);at+=k
            add(routed,tuple(x for pile in dest for x in pile),p*F(count,len(words)))
    return run(routed)


def main():
    # Literal forward riffle counts, position-marginal identity, and batched
    # chi-square/minorization from the independent Eulerian calculation.
    rows=0
    for s in range(1,7):
        noise=dict(forward_noise(s))
        assert len(noise)==2**s-s
        assert sum(noise.values())==1
        assert noise[tuple(range(s))]==F(s+1,2**s)
        for x,y in product(range(s),repeat=2):
            assert one_card_gsr(s,x,y)==sum(w for p,w in noise.items() if p[y]==x)
            rows+=1
        if s<=4:
            for r in range(4):
                law={tuple(range(s)):F(1)}
                for _ in range(r):
                    law=local_step(law,0,s)
                chi=factorial(s)*sum(w*w for w in law.values())-1
                assert chi==local_chi2(s,r)
                assert all(law.get(p,0)>=uniform_component(s,r)/factorial(s)
                           for p in permutations(range(s)))
    print(f'forward support/mass, {rows} exact marginal entries, local chi-square and minorization: PASS')
    fast=exact_tiny(3,3,F(2,3),{2:F(1),3:F(2)},F(1),F(1),F(1),F(10))
    slow=exact_tiny(3,3,F(2,3),{2:F(1),3:F(10)},F(1),F(1),F(1),F(10))
    assert fast[0]==2 and fast[2]==F(1,3)
    assert slow[0]==3 and slow[2]==F(2,3)
    assert exact_tiny(3,3,F(2,3),{2:F(1),3:F(10)},F(1),F(1),F(1),F(2)) is None
    assert exact_tiny(3,1,F(2,3),{},F(1),F(1),F(1),F(3)) is None
    assert exact_tiny(1,1,F(1,1000),{},F(1),F(1),F(1),F(3)) == (0,(),0)
    assert budget_support_lower(3,F(2,3),[(1,2),(10,5)])==1
    print('exact tiny cost crossover: direct 2 s; split/riffle/stack 3 s; cheaper domain excluded; equality accepted')
    A=((0,1),(2,3));B=((0,2),(1,3))
    for t in range(1,7):
        parts=(A,B)*t
        law={(0,1,2,3):F(1)}
        for part in parts:
            law=ideal_step(law,part)
        survival=ideal_pair_survival(4,parts)
        assert survival==F(1,2)**(2*t-1)
        assert tv(law,4)<=3*survival
    print('ideal pair survival: exact 1/2^(2t-1); literal full-deck TV below bound (six macros)')
    for r in range(1,4):
        q=finite_macro_q((2,2),r)
        law=finite_block_step(finite_block_step({(0,1,2,3):F(1)},A,r),B,r)
        for x,y in ((0,1),(0,2),(0,3),(1,2),(1,3),(2,3)):
            d=list(range(4));d[x],d[y]=d[y],d[x]
            other=finite_block_step(finite_block_step({tuple(d):F(1)},A,r),B,r)
            assert dist(law,other)<=1-q
    print('finite two-round coupling lower bound: all six swap neighbors at three batch lengths PASS')
    for sizes in [(1,2),(2,2),(2,3)]:
        n=sum(sizes)
        ideal=table_routes(sizes)
        assert len(ideal)==factorial(n) and tv(ideal,n)==0
        for r in range(3):
            actual=table_routes(sizes,r)
            assert 4*tv(actual,n)**2<=routing_chi2(sizes,r)
    print('randomized count routing: ideal exact uniform; finite product chi-square upper (nine controls) PASS')
    # Robust identity-failure example: uniform still stationary.
    delta=F(1,5)
    assert F(1,2)*((1+delta)/2)**3==F(27,250)
    eps2=F(1,10)
    for d,expected in [(F(0),3),(delta,4)]:
        r=0
        while F(1,2)*((1+d)/2)**r>eps2:
            r+=1
        assert r==expected
    print('robust identity-failure control: 3 passes actual TV 27/250 vs nominal 1/16; target 1/10 requires 4 vs 3')
    seconds={'riffle':F(3),'cut':F(2),'stack':F(2),'move_chunk':F(1),'sample_counts':F(5)}
    eps=F(1,1000)
    for n in (100,200,500,1000):
        z=randomized_routing(n,50,eps,seconds)
        assert z['chi2']<=4*eps**2 and routing_chi2(z['sizes'],z['r']-1)>4*eps**2
        assert z['expected_seconds']<=z['worst_seconds_bound']
        print(f'RNG routing N={n} r={z["r"]} riffles={z["riffles"]} '
              f'TV upper={float(z["chi2"])**0.5/2:.9g} '
              f'expected seconds={float(z["expected_seconds"]):.6f} worst seconds<={z["worst_seconds_bound"]}')
    z=deterministic_routing(500,50,eps,seconds)
    assert z is not None and z['tv_bound']<=eps
    floor=support_riffle_lower(500,50,eps)
    assert floor==76
    relaxed=budget_support_lower(500,eps,[(3,2**s-s) for s in range(2,51)])
    assert relaxed==228
    print(f'fixed routing N=500 r={z["r"]} macros={z["macros"]} riffles={z["riffles"]} '
          f'TV upper={float(z["tv_bound"]):.9g} seconds={z["seconds"]}; '
          f'global support lower {floor} riffles / {relaxed} seconds, NOT an optimum')
    # All-pairs certificate: chain-free (1-q)^t, DP-verified at calibration
    # scale (s_max <= (1-q)^t at every measured instance/horizon); the
    # chained bound above stays the proven fallback.  The tighter pointwise
    # bound forces pointwise-fewer-or-equal macros at every r, so the
    # best all-pairs seconds is <= the chained witness's.  The two TV
    # bounds themselves are NOT comparable: each mode stops at its own
    # granularity just below eps, at possibly different macro counts.
    za=deterministic_routing(500,50,eps,seconds,all_pairs=True)
    assert za is not None and za['tv_bound']<=eps
    assert za['seconds']<=z['seconds']
    print(f'fixed routing all-pairs N=500 r={za["r"]} macros={za["macros"]} '
          f'riffles={za["riffles"]} TV upper={float(za["tv_bound"]):.9g} '
          f'seconds={za["seconds"]}; DP-verified all-pairs certificate, '
          f'chained bound stays the proven fallback')
    print('All exact reference controls passed; all times synthetic; no production or Lean claim.')


if __name__=='__main__':
    main()
