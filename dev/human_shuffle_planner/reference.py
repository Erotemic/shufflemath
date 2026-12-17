#!/usr/bin/env python3
"""Independent reference controls for the human-time planner (not production).

Only stdlib; exact arithmetic. The tiny search uses literal forward GSR.
The large witnesses use the two explicitly different operation models in the
proof guide. No measurements, no claimed global optimum for large instances.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from heapq import heappop, heappush
from itertools import count, product, permutations
from math import comb, factorial, prod


def add(out, key, mass):
    if mass:
        out[key] = out.get(key, F(0)) + mass


@lru_cache(None)
def forward_noise(s):
    """Physical binary GSR: iid source word, cut at number of L symbols."""
    counts = Counter()
    for word in product((0, 1), repeat=s):
        cut = word.count(0)
        # Source L starts at 0, R starts at the cut.
        left, right = 0, cut
        result = []
        for x in word:
            if x == 0:
                result.append(left)
                left += 1
            else:
                result.append(right)
                right += 1
        counts[tuple(result)] += 1
    return tuple((p, F(v, 2**s)) for p, v in sorted(counts.items()))


def local_step(law, start, s):
    out = {}
    for deck, mass in law.items():
        for perm, w in forward_noise(s):
            result = deck[:start] + tuple(deck[start+i] for i in perm) + deck[start+s:]
            add(out, result, mass*w)
    return out


def tv(law, n):
    assert sum(law.values()) == 1 and all(v >= 0 for v in law.values())
    u = F(1, factorial(n))
    return (sum(abs(v-u) for v in law.values()) + (factorial(n)-len(law))*u)/2


def exact_tiny(n, cap, eps, riffle_cost, cut_cost, stack_cost, swap_cost, limit):
    """Exact Dijkstra on (ordered layout, entire rational law), within limit.

    All contiguous splits, adjacent ordered stacks/swaps, local binary riffles.
    One initial and final stack. Costs are strictly positive rational seconds;
    None disables swaps. A found first feasible state is globally optimal in
    this grammar (all paths cheaper than it lie within limit). None is only
    infeasibility through limit, not global infeasibility.
    """
    assert 1 <= n <= 5 and 1 <= cap <= n and 0 < eps <= 1
    assert cut_cost > 0 and stack_cost > 0 and (swap_cost is None or swap_cost > 0)
    assert all(v > 0 for v in riffle_cost.values())
    counter = count()
    initial = ((n,), ((tuple(range(n)), F(1)),))
    heap = [(F(0), next(counter), initial, ())]
    best = {initial: F(0)}
    while heap:
        cost, _, state, path = heappop(heap)
        if best[state] != cost:
            continue
        layout, packed = state
        law = dict(packed)
        if layout == (n,) and tv(law, n) <= eps:
            return cost, path, tv(law, n)
        def push(new_layout, new_law, c, op):
            new_cost = cost + c
            if new_cost > limit:
                return
            key = (new_layout, tuple(sorted(new_law.items())))
            if key not in best or new_cost < best[key]:
                best[key] = new_cost
                heappush(heap, (new_cost, next(counter), key, path+(op,)))
        start = 0
        for i, s in enumerate(layout):
            for k in range(1, s):
                push(layout[:i]+(k,s-k)+layout[i+1:], law, cut_cost, ('cut',i,k))
            if 2 <= s <= cap and s in riffle_cost:
                push(layout, local_step(law,start,s), riffle_cost[s], ('riffle',i,s))
            if i+1 < len(layout):
                t = layout[i+1]
                push(layout[:i]+(s+t,)+layout[i+2:],law,stack_cost,('stack',i))
                if swap_cost is not None:
                    moved = {d[:start]+d[start+s:start+s+t]+d[start:start+s]+d[start+s+t:]:w
                             for d,w in law.items()}
                    push(layout[:i]+(t,s)+layout[i+2:],moved,swap_cost,('swap',i))
            start += s
    return None


def balanced_sizes(n, cap):
    assert n >= 1 and cap >= 1
    p = (n+cap-1)//cap
    q,r = divmod(n,p)
    return (q+1,)*r+(q,)*(p-r)


@lru_cache(None)
def eulerian(n):
    if n == 0:
        return (1,)
    old = eulerian(n-1)
    return tuple((d+1)*(old[d] if d<len(old) else 0)+(n-d)*(old[d-1] if d else 0)
                 for d in range(n))


def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0


@lru_cache(None)
def local_chi2(s,r):
    """Exact chi-square of a=2**r GSR vs uniform using Eulerian masses.

    Inversion preserves chi-square; this formula applies to physical forward
    GSR as well. The n! permutations are not enumerated.
    """
    a = 2**r
    return F(factorial(s)*sum(c*choose(a+s-1-d,s)**2 for d,c in enumerate(eulerian(s))),a**(2*s))-1


def routing_chi2(sizes,r):
    # Source and destination batches, independent noise coordinates.
    return prod((1+local_chi2(s,r))**2 for s in sizes)-1


def expected_chunks(sizes):
    n = sum(sizes)
    return sum((1-F(choose(n-t,s),choose(n,s)) for s in sizes for t in sizes),F(0))


def randomized_routing(n,cap,eps,seconds):
    """Feasible upper bound with explicitly priced random allocation counts.

    This reference restricts to balanced piles and a common number of local
    riffles. It does NOT optimize over every possible protocol or use the
    deterministic-only support lower bound.
    """
    sizes = balanced_sizes(n,cap)
    r = 0
    while routing_chi2(sizes,r) > 4*eps**2:
        r += 1
    k = expected_chunks(sizes)
    kmax = min(n,len(sizes)**2)
    riffles = 2*r*sum(s>=2 for s in sizes)
    # Cut/stack count includes initial split and final assembly. Each
    # nonempty routed chunk is moved once. RNG/count consultation is priced.
    common = riffles*seconds['riffle']+seconds['sample_counts']
    def duration(chunks):
        return common+(chunks-1)*(seconds['cut']+seconds['stack'])+chunks*seconds['move_chunk']
    return dict(sizes=sizes, r=r, riffles=riffles, chi2=routing_chi2(sizes,r),
                expected_chunks=k, worst_chunks=kmax, expected_seconds=duration(k),
                worst_seconds_bound=duration(kmax))


def ideal_pair_survival(n,partitions):
    """Exact backward survival DP for a swap-disagreement coupling.

    Coordinate positions are fixed abstract slots; changing physical layouts
    must be implemented by charged deterministic routing. Rows are full slot
    partitions, including singleton untouched slots. No full deck enumeration.
    """
    pairs = [(i,j) for i in range(n) for j in range(i+1,n)]
    w = dict.fromkeys(pairs,F(1))
    for blocks in reversed(partitions):
        assert sorted(x for block in blocks for x in block) == list(range(n))
        assert all(blocks)
        new = {}
        for i,A in enumerate(blocks):
            for x in A:
                for y in A:
                    if x<y:
                        new[x,y]=F(0)
            for B in blocks[i+1:]:
                q = sum((w[tuple(sorted((x,y)))] for x in A for y in B),F(0))/(len(A)*len(B))
                for x in A:
                    for y in B:
                        new[tuple(sorted((x,y)))]=q
        w=new
    return max(w.values(),default=F(0))


def uniform_component(s,r):
    a=2**r
    return F(prod(a-i for i in range(s)),a**s) if a>=s else F(0)


def balanced_overlap(sizes):
    """A fixed near-balanced integer transportation table; same margins."""
    p=len(sizes)
    out=[]
    offset=0
    for s in sizes:
        counts=Counter((offset+i)%p for i in range(s))
        out.append(tuple(counts[j] for j in range(p)))
        offset+=s
    assert tuple(map(sum,zip(*out)))==sizes
    return tuple(out)


def finite_macro_q(sizes,r):
    """Uniform-component coalescence lower bound for two block rounds."""
    a=[uniform_component(s,r) for s in sizes]
    if sum(sizes)==1:
        return F(1)
    table=balanced_overlap(sizes)
    vals=[a[i] for i,s in enumerate(sizes) if s>=2]
    for i in range(len(sizes)):
        for j in range(i+1,len(sizes)):
            vals.append(a[i]*a[j]*sum((F(table[i][k]*table[j][k],sizes[i]*sizes[j])*a[k]
                                      for k in range(len(sizes))),F(0)))
    return min(vals,default=F(1))


def deterministic_routing(n,cap,eps,seconds,max_r=22,all_pairs=False):
    """Feasible fixed schedule via two-round coupling; deliberately conservative.

    Only GSR contributes randomness. A->B->A routes split fixed contiguous
    chunks and regroup them. Same p balanced sizes for both partitions.
    Returns the best of the common-r witness family, not a global optimum.

    ``all_pairs=True`` certifies with the coupling's all-pairs coalescence
    rate ``(1-q)^t`` instead of the chained neighbor bound
    ``(n-1)(1-q)^t``.  That replacement is NOT implied by the neighbor-only
    event analysis (scaffold G1 caveat: neighbor coalescence does not give a
    global ``1-q`` coefficient); its support is empirical and structural:
    the exact pair-survival DP (``calibrate_pair_coupling.py``) obeys
    ``s_max(t) <= (1-q)^t`` at every measured instance and horizon, and the
    averaging assembly (Lean ``tv_run_pointMass_le_of_pair_le``) turns a
    verified all-pairs bound into the full-deck bound with no chain factor.
    Measured caveat: at small horizons the full-deck TV can transiently
    exceed the all-pairs rate (n=6, sizes (2,2,2), r=2, t=1: TV 0.911 >
    0.894 = (1-q)^t); every measured certificate horizon (where the bound
    reaches eps) is unaffected.  The chained bound stays the proven
    fallback; report both.
    """
    sizes=balanced_sizes(n,cap)
    p=len(sizes)
    k=sum(x>0 for row in balanced_overlap(sizes) for x in row)
    setup=(p-1)*(seconds['cut']+seconds['stack'])
    route=(k-p)*(seconds['cut']+seconds['stack'])+k*seconds['move_chunk']
    best=None
    for r in range(1,max_r+1):
        # Round down q exactly to keep powers small; no floating proof decisions.
        raw=finite_macro_q(sizes,r)
        q=F(raw*1000000//1,1000000)
        if q<=0:
            continue
        if all_pairs:
            def bound(t):
                return (1-q)**t
        else:
            def bound(t):
                return (n-1)*(1-q)**t
        hi=1
        while bound(hi)>eps and hi<65536:
            hi*=2
        if bound(hi)>eps:
            continue
        lo=0
        while lo+1<hi:
            mid=(lo+hi)//2
            if bound(mid)<=eps:
                hi=mid
            else:
                lo=mid
        riffles=hi*2*r*sum(s>=2 for s in sizes)
        total=setup+hi*2*route+riffles*seconds['riffle']
        result=dict(sizes=sizes, r=r, macros=hi, riffles=riffles, q=q,
                    tv_bound=bound(hi), chunks_per_route=k, seconds=total,
                    all_pairs=all_pairs)
        if best is None or total<best['seconds']:
            best=result
    return best


def support_riffle_lower(n,cap,eps):
    """Global lower count for deterministic-routing, fair-binary-riffle-only.

    Each riffle on s cards has support 2**s-s (s>=1). No deterministic
    action increases support. This bound is NOT for randomized cut sizes.
    """
    threshold=(1-eps)*factorial(n)
    if threshold<=1:
        return 0
    if cap<2:
        return None
    support=2**min(n,cap)-min(n,cap)
    current=1
    r=0
    while current<threshold:
        current*=support
        r+=1
    return r


def one_card_gsr(s,x,y):
    """Exact forward binary GSR position marginal, old x -> new y (zero based)."""
    assert 0<=x<s and 0<=y<s
    return F(choose(y,x),2**(y+1))+F(choose(s-1-y,s-1-x),2**(s-y))


def budget_support_lower(n,eps,action_types):
    """Exact relaxed knapsack lower bound in integer time ticks.

    action_types = (positive integer tick cost, upper support multiplier).
    Ignore all physical legality, layout and final handling. All stochastic
    operations in the declared fixed-sequence grammar must be included.
    Returns None only if the relaxation itself cannot ever meet threshold.
    """
    assert all(isinstance(c,int) and c>0 and isinstance(s,int) and s>=1 for c,s in action_types)
    target=(1-eps)*factorial(n)
    if target<=1:
        return 0
    if not any(s>1 for _,s in action_types):
        return None
    cap=factorial(n)
    dp=[1]
    while dp[-1]<target:
        t=len(dp)
        dp.append(min(cap,max([dp[-1]]+[dp[t-c]*s for c,s in action_types if c<=t])))
    return len(dp)-1
