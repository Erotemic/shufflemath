"""Exact arithmetic checks of new proof reductions; not Lean proofs.

All permutation enumeration is restricted to small decks. The 99-card
calculations enumerate descent counts and BL membership states only.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import comb, factorial, prod


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(None)
def euler(n):
    counts = []
    for d in range(max(1, n)):
        c = (d + 1)**n - sum(counts[j] * choose(n+d-j, n)
                              for j in range(d))
        assert c >= 0
        counts.append(c)
    return tuple(counts)


def insertion_counts(n):
    counts = [1]
    for m in range(2, n+1):
        counts = [(d+1)*(counts[d] if d < len(counts) else 0) +
                  (m-d)*(counts[d-1] if d else 0) for d in range(m)]
    return tuple(counts)


def desc(p):
    return sum(x > y for x, y in zip(p, p[1:]))


def pull(labels, tie=None):
    if tie is None:
        tie = range(len(labels))
    return tuple(sorted(range(len(labels)), key=lambda i: (labels[i], tie[i])))


def inverse(p):
    return tuple(sorted(range(len(p)), key=p.__getitem__))


def tv(p, q):
    return sum(abs(p.get(x, 0)-q.get(x, 0)) for x in p.keys() | q.keys()) / 2


@lru_cache(None)
def phase_terms(n, a):
    return tuple((e, choose(a+n-1-d, n)) for d, e in enumerate(euler(n))) if n else ((1,1),)


@lru_cache(None)
def local_tv(n, a):
    fac, den = factorial(n), a**n
    return F(sum(e*abs(fac*c-den) for e,c in phase_terms(n,a)), 2*fac*den)


@lru_cache(None)
def pair_tv(m,n,r,s):
    a,b = 2**r,2**s
    fac, den = factorial(m)*factorial(n), a**m*b**n
    x,y = phase_terms(m,a), phase_terms(n,b)
    return F(sum(e*f*abs(fac*c*d-den) for e,c in x for f,d in y), 2*fac*den)


def test_euler_and_labels():
    for n in range(100):
        counts = euler(n)
        assert counts == insertion_counts(n), n
        assert sum(counts) == factorial(n)
        assert counts == counts[::-1]
        for a in [1,2,3,n+1,2**16]:
            assert sum(e*c for e,c in phase_terms(n,a)) == a**n
    outcomes = fibers = shifts = 0
    for n in range(1,7):
        ps = tuple(permutations(range(n)))
        assert tuple(Counter(map(desc,ps))[d] for d in range(n)) == euler(n)
        for a in range(1,5):
            counts = Counter(pull(labels) for labels in product(range(a),repeat=n))
            outcomes += a**n
            for p in ps:
                assert counts[p] == choose(a+n-1-desc(p),n)
                fibers += 1
            # Check the shifted-subset bijection for every actual labeling.
            for labels in product(range(a), repeat=n):
                p = pull(labels)
                b = [labels[i] for i in p]
                c = [0]
                for j in range(n-1):
                    c.append(c[-1]+int(p[j]>p[j+1]))
                z = [b[i]-c[i]+i for i in range(n)]
                M = a+n-1-c[-1]
                assert all(0<=i<M for i in z)
                assert all(x<y for x,y in zip(z,z[1:]))
                recovered = [0]*n
                for i,old in enumerate(p):
                    recovered[old] = z[i]-i+c[i]
                assert tuple(recovered) == labels
                shifts += 1
            observed = {p:F(v,a**n) for p,v in counts.items()}
            uniform = dict.fromkeys(ps,F(1,factorial(n)))
            assert tv(observed, uniform) == local_tv(n,a)
    print(f'Eulerian inversion: n=0..99, {outcomes} labelings, {fibers} descent fibers, {shifts} shifted-subset round trips')


def blocks(sizes):
    out=[]
    k=0
    for s in sizes:
        out.append(tuple(range(k,k+s)))
        k+=s
    return tuple(out)


def resets(P):
    n=sum(map(len,P))
    for pieces in product(*(permutations(b) for b in P)):
        r=list(range(n))
        for b,p in zip(P,pieces):
            for j,x in zip(b,p):
                r[j]=x
        yield tuple(r)


def apply(d,p):
    return tuple(d[j] for j in p)


def allocation(d,Q):
    return tuple(frozenset(d[j] for j in b) for b in Q)


def table(R,A):
    return tuple(len(r & a) for r in R for a in A)


def test_pre_cut_cells():
    configs=[((0,),(0,)),((2,1),(1,2)),((2,2),(2,2)),
             ((2,1,1),(1,3)),((0,2,2),(2,0,2)),((2,3),(1,2,2)),
             ((2,2,1),(3,2)),((3,3),(1,2,3))]
    rows=cells=0
    for src,dst in configs:
        n=sum(src)
        P,Q=blocks(src),blocks(dst)
        if n>=4:  # non-contiguous destination partition catches image direction bugs
            reindex=tuple(reversed(range(n)))
            Q=tuple(tuple(reindex[i] for i in b) for b in Q)
        d=tuple(range(1,n))+(0,) if n else ()
        R=allocation(d,P)
        possible=set(allocation(x,Q) for x in permutations(range(n)))
        pre=[apply(d,u) for u in resets(P)]
        pre_fac=prod(factorial(k) for k in src)
        assert len(pre)==pre_fac
        Ds=tuple(permutations(range(n)))
        if n>=6:
            Ds=Ds[::29]  # include non-involutions; exhaustive at smaller n
        for D in Ds:
            source_positions=tuple(frozenset(b) for b in P)
            D_cells=allocation(D,Q)
            t=table(source_positions,D_cells)
            expected=prod(map(factorial,t))
            hist=Counter(allocation(apply(x,D),Q) for x in pre)
            for A in possible:
                assert hist[A] == (expected if table(R,A)==t else 0)
                cells+=1
            rows+=1
    print(f'Pre-reset intersection-cell count: {rows} fixed pullback rows, {cells} target-allocation checks')


def test_projection():
    checked=0
    for n in range(1,6):
        ps=tuple(permutations(range(n)))
        for a in range(1,4):
            words=tuple(product(range(a),repeat=n))
            # Exact forward selected-set TV, including nonprefix groups.
            groups=[frozenset(i for i in range(n) if mask>>i & 1) for mask in range(2**n)]
            noise=[inverse(pull(w)) for w in words]
            for I in groups:
                actual=Counter(frozenset(p[i] for i in I) for p in noise)
                actual={s:F(v,len(words)) for s,v in actual.items()}
                U=dict.fromkeys((frozenset(p[i] for i in I) for p in ps),F(1,choose(n,len(I))))
                assert tv(actual,U) <= min(1,F(len(I)*(n-len(I)),a))
            # Check each union of label blocks for all tie breaks.
            # Exact uniformity of random tie ranks is checked at same time.
            tied=Counter()
            for w,R0 in zip(words,noise):
                label_blocks=tuple(frozenset(i for i in range(n) if w[i]==j) for j in range(a))
                for u in ps:
                    R=inverse(pull(w,u))
                    tied[R]+=1
                    for block in label_blocks:
                        assert {R[i] for i in block} == {R0[i] for i in block}
                        checked+=1
            assert len(tied)==factorial(n) and set(tied.values())=={len(words)}
    print(f'Forward projection tie-break coupling: {checked} same-label rank-block checks; exact selected-subset TV bounds verified')


def q3_value():
    m,n,k=50,49,25
    mu={m:F(1)}
    den=choose(m,k)*choose(n,k)
    for _ in range(3):
        out=Counter()
        for x,mass in mu.items():
            for a in range(k+1):
                wa=choose(x,a)*choose(m-x,k-a)
                if not wa: continue
                for b in range(k+1):
                    wb=choose(m-x,b)*choose(n-m+x,k-b)
                    if wb: out[x-a+b]+=mass*F(wa*wb,den)
        mu=dict(out)
        assert sum(mu.values())==1
    U={x:F(choose(m,x)*choose(n,m-x),choose(m+n,m)) for x in range(m+1)}
    return tv(mu,U)


def pareto(points):
    best=None
    out=[]
    for cost,error in sorted(set(points)):
        if best is None or error<best:
            out.append((cost,error))
            best=error
    return out


def test_optimizer():
    # Cross-check frontier DP against brute force for small two-phase example.
    p=[(F(r)+F(3,2)*s,pair_tv(4,5,r,s)) for r in range(5) for s in range(5)]
    ref=pareto((c+d,e+f) for c,e in p for d,f in p)
    short=pareto(p)
    assert ref==pareto((c+d,e+f) for c,e in short for d,f in short)
    print(f'Pareto pruning: {len(p)**2} two-phase candidates, {len(ref)} frontier points')
    eps=F(1,1000)
    q3=q3_value()
    assert q3==F(172379525755689183991816396516567920780192827919620440221147749,
                  6691837923759692633601708022649918108038775216019298375918637677488)
    direct=next(r for r in range(40) if local_tv(99,2**r)<eps)
    print(f'Direct full 99-card GSR: {direct} riffles, exact TV={float(local_tv(99,2**direct)):.10g}')
    for total in [31,32]:
        v,r,s=min((q3+pair_tv(50,49,r,total-r),r,total-r) for r in range(total+1))
        assert (v<eps)==(total==32)
        print(f'Three independent subset exchanges, {total} terminal riffles: best split {r}+{s}, certificate {float(v):.10g}')
    # Optimal certified one random-size cut using full-order product TV at both phases,
    # equal unit riffle costs. Best phase for each count <=68, then split budget.
    # Monotonicity allows scanning only phase totals <=68; no claim of actual optimum.
    best={t:min((pair_tv(50,49,r,t-r),r,t-r) for r in range(t+1)) for t in range(69)}
    for total in [67,68]:
        v,t,u=min((best[t][0]+best[total-t][0],t,total-t) for t in range(total+1))
        assert (v<eps)==(total==68)
        print(f'One exact hypergeometric-size deterministic cut, {total} total riffles: phase splits {best[t][1:]} + {best[u][1:]}, certificate {float(v):.10g}')


if __name__=='__main__':
    test_euler_and_labels()
    test_pre_cut_cells()
    test_projection()
    test_optimizer()
