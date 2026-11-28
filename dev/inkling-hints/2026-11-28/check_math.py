"""Independent exact checks for the Nov 28 handoff, not Lean verification.

Run directly with Python 3. Small labeled models are exhaustively enumerated;
99-card calculations use exact rational count formulas, never permutations.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def tv(a, b):
    return sum(abs(a.get(x, 0) - b.get(x, 0)) for x in a.keys() | b.keys()) / 2


def uniform(xs):
    xs = list(xs)
    return {x: F(1, len(xs)) for x in xs}


def hist(owner, color, p, c):
    return tuple(sum(i == a and j == b for i, j in zip(owner, color))
                 for a in range(p) for b in range(c))


def profiles(row, k):
    for a in product(*(range(x + 1) for x in row)):
        if sum(a) == k:
            yield a, prod(comb(x, y) for x, y in zip(row, a))


def row_formula(h, p, c, i, j, k):
    arow, brow = h[i*c:(i+1)*c], h[j*c:(j+1)*c]
    d = comb(sum(arow), k) * comb(sum(brow), k)
    out = defaultdict(F)
    for a, wa in profiles(arow, k):
        for b, wb in profiles(brow, k):
            z = list(h)
            for t in range(c):
                z[i*c+t] += b[t] - a[t]
                z[j*c+t] += a[t] - b[t]
            assert min(z, default=0) >= 0
            out[tuple(z)] += F(wa * wb, d)
    assert sum(out.values()) == 1
    return dict(out)


def exchange(owner, i, j, k):
    left = [x for x, a in enumerate(owner) if a == i]
    right = [x for x, a in enumerate(owner) if a == j]
    out = Counter()
    for a in combinations(left, k):
        for b in combinations(right, k):
            z = list(owner)
            for x in a:
                z[x] = j
            for x in b:
                z[x] = i
            out[tuple(z)] += 1
    d = sum(out.values())
    return {z: F(v, d) for z, v in out.items()}


def push(law, f):
    out = defaultdict(F)
    for x, prob in law.items():
        out[f(x)] += prob
    return dict(out)


def apply(law, kernel):
    out = defaultdict(F)
    for x, prob in law.items():
        for y, w in kernel(x).items():
            out[y] += prob*w
    return dict(out)


def owners(caps):
    return set(permutations(tuple(i for i, n in enumerate(caps) for _ in range(n))))


def check_histograms():
    rows = fibers = tables = 0
    for caps, c in [((2,2),2), ((2,2,1),3), ((0,2,2),3), ((1,2,3),3), ((0,0),2), ((1,),3)]:
        p, n = len(caps), sum(caps)
        aa = owners(caps)
        color = tuple(x % c for x in range(n))
        r = [color.count(j) for j in range(c)]
        obs = lambda x: hist(x, color, p, c)
        hh = Counter(map(obs, aa))
        for h, v in hh.items():
            assert v * prod(factorial(x) for x in h) == prod(factorial(x) for x in r)
            assert F(v, len(aa)) == F(prod(map(factorial, caps))*prod(map(factorial,r)), factorial(n)*prod(map(factorial,h)))
            fibers += 1
        # Enumerate margin-valid tables by enumerating all rows with the right sum.
        rowsets = [[a for a, _ in profiles(tuple(r), ni)] for ni in caps]
        feasible = {sum(h, ()) for h in product(*rowsets)
                    if all(sum(a[j] for a in h) == r[j] for j in range(c))}
        assert feasible == set(hh)
        tables += len(feasible)
        for a in aa:
            for i,j in combinations(range(p),2):
                for k in range(min(caps[i],caps[j])+1):
                    actual = push(exchange(a,i,j,k), obs)
                    assert actual == row_formula(obs(a),p,c,i,j,k)
                    rows += 1
    print(f"profile-law rows={rows}; factorial fibers={fibers}; feasible tables={tables}")


def check_original_owner_reduction():
    caps = (2,2,2)
    aa = owners(caps)
    a0 = (0,0,1,1,2,2)
    obs = lambda a: hist(a, a0, 3, 3)
    u = uniform(aa)
    uh = push(u,obs)
    law = {a0:F(1)}
    h = {obs(a0):F(1)}
    checked = 0
    for i,j,k in [(0,1,1),(1,2,2),(0,2,1),(1,2,1),(0,1,0),(0,1,2)]:
        law = apply(law,lambda a:exchange(a,i,j,k))
        h = apply(h,lambda x:row_formula(x,3,3,i,j,k))
        assert push(law,obs) == h
        assert tv(law,u) == tv(h,uh)
        for a in aa:
            assert law.get(a,0) == h.get(obs(a),0) / sum(obs(b)==obs(a) for b in aa)
            checked += 1
    print(f"original-owner exact TV/fiber checks={checked}")


def act(deck, perm):
    return tuple(deck[i] for i in perm)


def obs_two(deck, m):
    return frozenset(deck[:m])


def check_cut():
    checked = 0
    for n,m,k in [(4,2,1),(5,2,2),(5,3,1),(6,3,2)]:
        a0 = tuple(range(n))
        reset = [a+b for a in permutations(range(m)) for b in permutations(range(m,n))]
        fixed = list(range(n))
        for i in range(k):
            fixed[i],fixed[m+i] = fixed[m+i],fixed[i]
        for d in permutations(range(n)):
            actual = push(uniform(reset),lambda r:obs_two(act(act(d,r),fixed),m))
            owner = tuple(0 if x in d[:m] else 1 for x in a0)
            expected = push(exchange(owner,0,1,k),lambda a:frozenset(x for x,i in enumerate(a) if i==0))
            assert actual == expected
            checked += 1
        if n == 4:
            # Fixed swap twice = identity, no random exchange; terminal reset cannot change membership.
            assert act(act(a0,fixed),fixed)==a0
            law = apply(exchange((0,0,1,1),0,1,k),lambda a:exchange(a,0,1,k))
            assert len(law)>1
    assert obs_two((0,1,2,3),2)==obs_two((1,0,2,3),2)
    assert (0,1,2,3)[0] != (1,0,2,3)[0]  # same allocation, different top draw
    print(f"reset-before-cut rows={checked}; deterministic-cut and top-draw counterexamples OK")


def check_transpositions():
    rows = 0
    for n,caps in [(2,(1,1)),(4,(2,1,1)),(5,(2,0,3))]:
        a0 = tuple(i for i,ni in enumerate(caps) for _ in range(ni))
        pairs = tuple(product(range(n),repeat=2))
        def swap(t, i, j):
            z=list(t); z[i],z[j]=z[j],z[i]; return tuple(z)
        def obs(d):
            return tuple(a0[d.index(x)] for x in range(n))
        for d in permutations(range(n)):
            x = Counter(obs(swap(d,i,j)) for i,j in pairs)
            y = Counter(swap(obs(d),i,j) for i,j in pairs)
            assert x==y
            rows += 1
    print(f"deck-to-allocation transposition rows={rows}")


def pull(labels):
    return tuple(sorted(range(len(labels)), key=lambda i:(labels[i], i)))


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def forward(word):
    # Contiguous packets: kth zero consumes kth card in left packet.
    m=word.count(0); cursors=[0,m]; out=[]
    for bit in word:
        out.append(cursors[bit]); cursors[bit]+=1
    return tuple(out)


def desc(p):
    return sum(x>y for x,y in zip(p,p[1:]))


def p_desc(n,a,d):
    return F(1) if n==0 else (F(comb(a+n-1-d,n),a**n) if a>d else F(0))


def euler(n):
    v=[1]
    for m in range(1,n+1):
        v=[(d+1)*(v[d] if d<len(v) else 0)+(m-d)*(v[d-1] if 0<d<=len(v) else 0) for d in range(m)]
    assert sum(v)==factorial(n)
    return v


def gsr_tv(ns,aa):
    counts=[euler(n) for n in ns]
    u=F(1,prod(map(factorial,ns)))
    return sum(prod(v[d] for v,d in zip(counts,ds))*abs(prod(p_desc(n,a,d) for n,a,d in zip(ns,aa,ds))-u)
               for ds in product(*(range(len(v)) for v in counts)))/2


def check_gsr():
    words=perms=bias=0
    for n in range(6):
        for a in (1,2,3):
            counts=Counter(pull(w) for w in product(range(a),repeat=n))
            for p in permutations(range(n)):
                assert F(counts[p],a**n)==p_desc(n,a,desc(p))
                perms+=1
            assert tv({p:F(v,a**n) for p,v in counts.items()},uniform(permutations(range(n))))==gsr_tv((n,),(a,))
        for w in product(range(2),repeat=n):
            assert forward(w)==inverse(pull(w))
            words+=1
        if n<=4:
            p=F(1,3)
            for t in (1,2):
                histlaw={w:prod(p if b else 1-p for b in w) for w in product(range(2),repeat=t)}
                dist=defaultdict(F)
                for w in product(histlaw,repeat=n):
                    dist[pull(w)]+=prod(histlaw[h] for h in w)
                    bias+=1
                assert sum(dist.values())==1
                assert tv(dist,uniform(permutations(range(n))))<=comb(n,2)*(p*p+(1-p)**2)**t
    print(f"descent probability checks={perms}; forward/inverse words={words}; biased history assignments={bias}")


def check_cost():
    q3=F(172379525755689183991816396516567920780192827919620440221147749,
         6691837923759692633601708022649918108038775216019298375918637677488)
    eps=F(1,1000)
    w=(1225,1176)
    bound=lambda a,b:q3+F(w[0],2**a)+F(w[1],2**b)
    feas=[(a+b,a,b) for a,b in product(range(50),repeat=2) if bound(a,b)<eps]
    assert min(feas)[0]==43
    assert {(a,b) for t,a,b in feas if t==43}=={(22,21),(21,22)}
    cut=q3+4*(F(w[0],2**23)+F(w[1],2**24))
    assert cut<eps
    for weights in [(3,6,10),(0,5,5),(1225,1176),(0,0,0)]:
        r=[0]*len(weights)
        def b(rr): return sum(F(a,2**t) for a,t in zip(weights,rr))
        for total in range(13):
            opts=[x for x in product(range(total+1),repeat=len(weights)) if sum(x)==total]
            assert b(r)==min(map(b,opts))
            i=max(range(len(weights)),key=lambda j:F(weights[j],2**(r[j]+1)))
            r[i]+=1
    sharp=q3+gsr_tv((50,49),(2**16,2**16))
    assert sharp<eps
    print(f"terminal 43-riffle bound={float(bound(22,21)):.12g}; deterministic-cut 188-riffle bound={float(cut):.12g}")
    print(f"proposed exact descent 32-riffle bound={float(sharp):.12g}")
    print("52-card exact GSR TV:",[(t,round(float(gsr_tv((52,),(2**t,))),9)) for t in (7,10,16)])
    print("greedy terminal allocation: 52 exact finite optima checked")


if __name__=='__main__':
    check_histograms()
    check_original_owner_reduction()
    check_cut()
    check_transpositions()
    check_gsr()
    check_cost()
    print("All independent exact checks passed.")
