#!/usr/bin/env python3
"""Independent exact checks of remaining G5/G6/C7 bridges, not Lean proofs.

No enumeration at N=99. Small examples use finite lists of decks/allocations;
99-card comparisons use the existing Eulerian exact-computation evaluator.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import sys


def tv(mu, nu):
    return sum(abs(mu.get(x, 0) - nu.get(x, 0)) for x in mu.keys() | nu.keys()) / 2


def uniform(xs):
    xs = tuple(xs)
    assert xs
    c = Counter(xs)
    return {x: F(w, len(xs)) for x, w in c.items()}


def push(mu, f):
    out = Counter()
    for x, w in mu.items():
        out[f(x)] += w
    return out


def apply(mu, kernel):
    out = Counter()
    for x, w in mu.items():
        for y, q in kernel(x).items():
            out[y] += w * q
    assert sum(out.values()) == 1
    return out


def blocks(cap):
    return tuple(tuple(range(sum(cap[:i]), sum(cap[:i+1]))) for i in range(len(cap)))


def act(d, q):
    return tuple(d[j] for j in q)


def obs(d, cap):
    return tuple(frozenset(d[j] for j in b) for b in blocks(cap))


def embed(cap, i, q):
    p = list(range(sum(cap)))
    b = blocks(cap)[i]
    for j, x in enumerate(b):
        p[x] = b[q[j]]
    return tuple(p)


def family_deck(cap, family):
    p = list(range(sum(cap)))
    for i, q in enumerate(family):
        for j, x in enumerate(blocks(cap)[i]):
            p[x] = blocks(cap)[i][q[j]]
    return tuple(p)


def pull(labels):
    return tuple(sorted(range(len(labels)), key=lambda i: (labels[i], i)))


def inverse(q):
    return tuple(q.index(i) for i in range(len(q)))


@lru_cache(None)
def pull_law(n, a):
    return uniform(pull(labels) for labels in product(range(a), repeat=n))


def binary_local(cap, i, d):
    return push(pull_law(cap[i], 2), lambda q: act(d, embed(cap, i, q)))


def ideal_local(cap, i, d):
    return uniform(act(d, embed(cap, i, q)) for q in permutations(range(cap[i])))


def fiber_reset(cap, d):
    return uniform(tuple(x for b in fam for x in b)
                   for fam in product(*(permutations(sorted(b)) for b in obs(d, cap))))


def check_local():
    embeddings = powers = fibers = update_maps = 0
    # Each 0-capacity case is intentional, including p=0,N=0.
    caps = [(), (0,), (1,), (0, 2, 0), (1, 2, 1), (3, 0, 2), (2, 2, 2)]
    for cap in caps:
        N = sum(cap)
        ident = tuple(range(N))
        families = tuple(product(*(permutations(range(s)) for s in cap)))
        for f in families:
            q = ident
            for i, pi in enumerate(f):
                q = act(q, embed(cap, i, pi))
            assert q == family_deck(cap, f)
            embeddings += 1
        # Update a uniform partial family at a fresh coordinate. The map
        # (old_family, fresh_value) -> new_family has explicit inverse.
        for mask in range(1 << len(cap)):
            S = {i for i in range(len(cap)) if mask >> i & 1}
            old = [f for f in families if all(f[j] == tuple(range(cap[j])) for j in range(len(cap)) if j not in S)]
            for i in range(len(cap)):
                if i in S:
                    continue
                got = []
                for f, q in product(old, permutations(range(cap[i]))):
                    g = f[:i] + (q,) + f[i+1:]
                    assert g[:i] + (tuple(range(cap[i])),) + g[i+1:] == f
                    assert g[i] == q
                    got.append(g)
                    update_maps += 1
                want = [f for f in families if all(f[j] == tuple(range(cap[j])) for j in range(len(cap)) if j not in S | {i})]
                assert Counter(got) == Counter(want)
        for i in range(len(cap)):
            for t in range(4):
                law = {ident: F(1)}
                for _ in range(t):
                    law = apply(law, lambda d: binary_local(cap, i, d))
                collapsed = push(pull_law(cap[i], 2**t), lambda q: embed(cap, i, q))
                assert law == collapsed
                assert tv(law, ideal_local(cap, i, ident)) <= F(comb(cap[i], 2), 2**t)
                powers += 1
        for d in permutations(range(N)):
            law = {d: F(1)}
            for i in range(len(cap)):
                law = apply(law, lambda x: ideal_local(cap, i, x))
            assert law == fiber_reset(cap, d)
            fibers += 1
    rank = push(pull_law(4, 2), inverse)
    assert rank != pull_law(4, 2)
    assert rank.get((1, 3, 0, 2), 0) != pull_law(4, 2).get((1, 3, 0, 2), 0)
    print(f'Local embeddings: {embeddings}; fresh-coordinate bijections: {update_maps}; binary powers/row bounds: {powers}; exact reset rows: {fibers}')
    print('Orientation regression: rank and pullback differ at n=4,a=2; full-order TV to uniform agrees.')
    assert tv(rank, uniform(permutations(range(4)))) == tv(pull_law(4, 2), uniform(permutations(range(4))))


def exchange(d, u, v, reverse=False):
    out = list(d)
    for a, b in zip(sorted(u), sorted(v, reverse=reverse)):
        out[a], out[b] = out[b], out[a]
    return tuple(out)


def exchange_row(d, cap, i, j, k):
    b = blocks(cap)
    return uniform(exchange(d, u, v) for u in combinations(b[i], k) for v in combinations(b[j], k))


def alloc_row(A, i, j, k):
    def target(u, v):
        u, v = frozenset(u), frozenset(v)
        out = list(A)
        out[i] = (A[i] - u) | v
        out[j] = (A[j] - v) | u
        return tuple(out)
    return uniform(target(u, v) for u in combinations(sorted(A[i]), k) for v in combinations(sorted(A[j]), k))


def check_exchange():
    rows = picks = 0
    for cap in [(0, 2, 2), (1, 2, 2), (2, 2, 2), (2, 3)]:
        for d in permutations(range(sum(cap))):
            for i, j in combinations(range(len(cap)), 2):
                for k in range(min(cap[i], cap[j]) + 1):
                    A = obs(d, cap)
                    assert push(exchange_row(d, cap, i, j, k), lambda x: obs(x, cap)) == alloc_row(A, i, j, k)
                    for u, v in product(combinations(blocks(cap)[i], k), combinations(blocks(cap)[j], k)):
                        assert obs(exchange(d, u, v), cap) == obs(exchange(d, u, v, True), cap)
                        picks += 1
                    rows += 1
    cap = (2, 2, 2)
    U = uniform(permutations(range(6)))
    UA = push(U, lambda d: obs(d, cap))
    assert len(UA) == 90
    # Nontrivial terminal exact calculation with varying exchange pairs, k,
    # arbitrary local binary operations, and a final finite local shuffle.
    d = (5, 2, 1, 4, 3, 0)
    mu = {d: F(1)}
    alpha = {obs(d, cap): F(1)}
    for i, j, k in [(0, 1, 1), (1, 2, 1), (0, 2, 2), (1, 2, 0), (0, 1, 1)]:
        mu = apply(mu, lambda x: binary_local(cap, j, x))
        mu = apply(mu, lambda x: exchange_row(x, cap, i, j, k))
        alpha = apply(alpha, lambda x: alloc_row(x, i, j, k))
        assert push(mu, lambda x: obs(x, cap)) == alpha
    ideal = apply(mu, lambda x: fiber_reset(cap, x))
    assert tv(ideal, U) == tv(alpha, UA)
    finite = mu
    for i in range(3):
        for _ in range(3):
            finite = apply(finite, lambda x: binary_local(cap, i, x))
    assert tv(finite, U) <= tv(alpha, UA) + F(3, 8)
    print(f'Physical fixed-pair exchange: {rows} complete rows; {picks} pairing-independent picks; heterogeneous terminal-reset identity passed.')


def check_linked_phases():
    # All-finite physical run vs ideal reference. Backward hybrid replaces
    # suffix with an ideal reset before charging a projected discrepancy.
    cap = (2, 2)
    U = uniform(permutations(range(4)))
    d = (3, 1, 0, 2)
    mu = {d: F(1)}
    cut = lambda d: exchange(d, (1,), (2,))
    def pre(mu):
        for i in range(2):
            mu = apply(mu, lambda d: binary_local(cap, i, d))
        return mu
    def H(mu):
        return apply(mu, lambda d: fiber_reset(cap, d))
    actual_prefix = mu
    ideal_prefix = mu
    budget = F(0)
    for _ in range(3):
        A = push(pre(actual_prefix), cut)
        I = push(H(actual_prefix), cut)
        delta = tv(push(A, lambda d: obs(d, cap)), push(I, lambda d: obs(d, cap)))
        assert tv(H(A), H(I)) == delta
        budget += delta
        actual_prefix = A
        ideal_prefix = push(H(ideal_prefix), cut)
    actual = pre(actual_prefix)
    ideal = H(ideal_prefix)
    terminal_error = tv(actual, H(actual_prefix))
    assert tv(actual, ideal) <= budget + terminal_error
    assert tv(actual, U) <= budget + terminal_error + tv(ideal, U)
    print('Linked fixed-cut phases: projected backward hybrid plus actual terminal error passed.')


def report():
    # Existing Eulerian-grouped exact computation, not an enumeration at 99.
    root = Path(__file__).resolve().parents[3]
    sys.path.insert(0, str(root / 'experiments'))
    from optimizer_report import exact_budget, collision_budget, direct_baseline
    from literature_model_checks import product_tv
    eps = F(1, 1000)
    projected = F(99, 4*2**16) + product_tv(50, 49, 17, 17)
    rd, direct = direct_baseline()
    # Non-Commander witness for a generic physical terminal theorem.
    q = 5 * F(8, 9)**80
    delta = 3 * F(1, 2**14)
    assert q + delta < eps
    print(f'N=6: 80 with-replacement position swaps + 14 binary local riffles per pile; sufficient bound {float(q+delta):.12g} < 0.001')
    budgets = {'43': collision_budget(22, 21), '32': exact_budget(16, 16),
               '66': projected, 'direct': direct}
    assert all(v < eps for v in budgets.values()) and rd == 17
    print('99-card certified budgets: ' + ', '.join(f'{k}={float(v):.12g}' for k,v in budgets.items()))
    # Tuple counts are [exchange,left,right,random cut,full deck] in a
    # declared cost model. These are witnesses, not the entire feasible family.
    counts = {'43':(3,22,21,0,0), '32':(3,16,16,0,0),
              '66':(0,33,33,1,0), 'direct':(0,0,0,0,17)}
    for weights in [(1,1,1,1,1),(1,1,1,1,5),(20,1,1,1,10),(5,1,3,2,8)]:
        costs = {k:sum(a*b for a,b in zip(weights, v)) for k,v in counts.items()}
        best = min(costs.values())
        print(f'  costs {weights}: {costs}; best of four witnesses {[k for k,v in costs.items() if v == best]}')


if __name__ == '__main__':
    check_local()
    check_exchange()
    check_linked_phases()
    report()
