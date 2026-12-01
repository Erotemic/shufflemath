"""Independent exact checks for the corrected projection claim and ordered transfers.

Uses only the Python standard library. Small finite examples are regression
checks, not proofs of arbitrary-size theorems. The 99-card scalar uses grouped
Eulerian counts, never permutations of a 99-card deck.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def inv(p):
    out = [0] * len(p)
    for i, j in enumerate(p):
        out[j] = i
    return tuple(out)


def rank(word, priorities=None):
    n = len(word)
    if priorities is None:
        priorities = tuple(range(n))
    return inv(tuple(sorted(range(n), key=lambda i: (word[i], priorities[i]))))


def prefix(r, k):
    return frozenset(i for i, j in enumerate(r) if j < k)


def tv(p, q):
    assert sum(p.values()) == sum(q.values()) == 1
    return sum(abs(p.get(x, 0) - q.get(x, 0)) for x in p.keys() | q.keys()) / 2


def uniform(xs):
    xs = tuple(xs)
    return dict.fromkeys(xs, F(1, len(xs)))


def rank_law(n, p):
    out = defaultdict(F)
    for w in product(range(len(p)), repeat=n):
        mass = prod(p[j] for j in w)
        if mass:
            out[rank(w)] += mass
    return out


def project_law(law, k):
    out = defaultdict(F)
    for r, mass in law.items():
        out[prefix(r, k)] += mass
    return out


def check_rank_counterexample():
    n, a = 3, 7
    delta = rank_law(n, [F(1)] + [F(0)] * (a - 1))
    fair = rank_law(n, [F(1, a)] * a)
    full_u = uniform(permutations(range(n)))
    assert tv(delta, full_u) == F(5, 6) > F(3, 4)
    assert tv(delta, fair) == 1 - F(comb(a+n-1, n), a**n) == F(37, 49) > F(3, 4)
    for k in (1, 2):
        u = uniform(map(frozenset, combinations(range(n), k)))
        assert tv(project_law(delta, k), u) == F(2, 3) <= F(3, 4)
    r = rank((2, 0, 1))
    assert r == (2, 0, 1) and inv(r) == (1, 2, 0)
    assert prefix(r, 1) == {1} and prefix(inv(r), 1) == {2}
    print('Counterexamples: full uniform TV = 5/6; fair a=7 rank TV = 37/49; projected TV = 2/3.')


def check_projected_laws():
    count = 0
    for n in range(1, 6):
        for a in range(1, 5):
            weights = {
                tuple([F(1, a)]*a),
                tuple([F(1)]+[F(0)]*(a-1)),
                tuple(F(i+1, a*(a+1)//2) for i in range(a)),
                tuple(F(a-i, a*(a+1)//2) for i in range(a)),
            }
            if a >= 3:
                weights.add(tuple([F(1, 4), F(0), F(3, 4)]+[F(0)]*(a-3)))
            for p in sorted(weights):
                law = rank_law(n, p)
                full_u = uniform(permutations(range(n)))
                assert tv(law, full_u) <= min(F(1), comb(n, 2)*sum(x*x for x in p))
                for k in range(n+1):
                    u = uniform(map(frozenset, combinations(range(n), k)))
                    err = tv(project_law(law, k), u)
                    assert err <= min(F(1), F(n, 4)*max(p)), (n, a, p, k, err)
                    if k in (0, n):
                        assert err == 0
                    count += 1
    print(f'Correct projected laws and full-order collision bound: {count} exact cases.')


def check_rank_transport():
    count = 0
    for n in range(1, 5):
        for a in range(1, 4):
            perms = tuple(permutations(range(n)))
            weights = tuple(F(j+1, a*(a+1)//2) for j in range(a))
            for p in (weights, (F(1),)+(F(0),)*(a-1)):
                marginal = defaultdict(F)
                for ell in product(range(a), repeat=n):
                    for sig in perms:
                        eta = tuple(ell[i] for i in inv(sig))
                        R = rank(eta)
                        r = tuple(R[i] for i in sig)
                        assert r == rank(ell, sig)
                        recovered_sig = tuple(inv(R)[i] for i in r)
                        recovered_ell = tuple(eta[i] for i in recovered_sig)
                        assert recovered_sig == sig and recovered_ell == ell
                        mass = prod(p[j] for j in ell) / len(perms)
                        assert mass == prod(p[j] for j in eta) / len(perms)
                        marginal[r] += mass
                        count += 1
                assert marginal == uniform(perms)
    print(f'Biased tie-rank transport (including zero probabilities): {count} exact bijection cases.')


def compositions(n, p):
    if p == 1:
        yield (n,)
    else:
        for x in range(n+1):
            for rest in compositions(n-x, p-1):
                yield (x,)+rest


def new_caps(cap, src, dst, t):
    out = list(cap)
    out[src] -= t
    out[dst] += t
    return tuple(out)


def pullback_offset(i, u, src, dst, t, s, d):
    if i == src:
        return src, u if u < s else u+t
    if i == dst:
        if u < d:
            return dst, u
        if u < d+t:
            return src, s+u-d
        return dst, u-t
    return i, u


def inverse_offset(i, u, src, dst, t, s, d):
    if i == src:
        if u < s:
            return src, u
        if u < s+t:
            return dst, d+u-s
        return src, u-t
    if i == dst:
        return dst, u if u < d else u+t
    return i, u


def run_transfer(deck, cap, src, dst, t, s, d):
    cap2 = new_caps(cap, src, dst, t)
    offsets = [sum(cap[:i]) for i in range(len(cap))]
    q = []
    for i, size in enumerate(cap2):
        for u in range(size):
            j, v = pullback_offset(i, u, src, dst, t, s, d)
            assert 0 <= v < cap[j]
            assert inverse_offset(j, v, src, dst, t, s, d) == (i, u)
            q.append(offsets[j]+v)
    assert sorted(q) == list(range(len(deck)))
    return tuple(deck[j] for j in q), cap2


def check_transfer():
    count = 0
    for N in range(8):
        for p in (3, 4):
            for cap in compositions(N, p):
                deck = tuple(reversed(range(N)))
                orig = [deck[sum(cap[:i]):sum(cap[:i+1])] for i in range(p)]
                for src, dst in permutations(range(p), 2):
                    for t in range(cap[src]+1):
                        for s in range(cap[src]-t+1):
                            for d in range(cap[dst]+1):
                                out, cap2 = run_transfer(deck, cap, src, dst, t, s, d)
                                expected = orig[:]
                                expected[src] = orig[src][:s]+orig[src][s+t:]
                                expected[dst] = orig[dst][:d]+orig[src][s:s+t]+orig[dst][d:]
                                assert out == sum(expected, ())
                                assert cap2 == tuple(map(len, expected))
                                back, cap3 = run_transfer(out, cap2, dst, src, t, d, s)
                                assert (back, cap3) == (deck, cap)
                                count += 1
    deck, cap = tuple(range(12)), (6, 2, 2, 2)
    # draw, deal, discard, recycle; final discard empty
    for action in [(0, 1, 1, 0, 0), (0, 2, 2, 0, 2), (1, 3, 1, 0, 2), (3, 0, 3, 0, 3)]:
        deck, cap = run_transfer(deck, cap, *action)
    assert cap == (6, 2, 4, 0) and sorted(deck) == list(range(12))
    print(f'Ordered slice/insert transfer and inverse: {count} exact cases; mixed run {deck}, {cap}.')


def eulerian(n):
    if n == 0:
        return [1]
    row = [1]
    for s in range(2, n+1):
        row = [(k+1)*(row[k] if k < len(row) else 0) + (s-k)*(row[k-1] if k else 0)
               for k in range(s)]
    assert sum(row) == factorial(n)
    return row


def product_tv(m, n, a, b):
    em, en = eulerian(m), eulerian(n)
    fac = factorial(m)*factorial(n)
    labels = a**m*b**n
    # rank word fiber for d descents: choose(a+n-d-1,n).
    num = sum(cm*cn*abs(fac*comb(a+m-dm-1, m)*comb(b+n-dn-1, n)-labels)
              for dm, cm in enumerate(em) for dn, cn in enumerate(en))
    return F(num, 2*fac*labels)


def check_scalar():
    budget = F(99, 4*2**16) + product_tv(50, 49, 2**17, 2**17)
    assert budget < F(1, 1000)
    assert abs(float(budget)-0.000817193563441) < 1e-15
    print(f'66-riffle scalar budget: {float(budget):.15g} < 0.001 (exact rational comparison).')


if __name__ == '__main__':
    check_rank_counterexample()
    check_projected_laws()
    check_rank_transport()
    check_transfer()
    check_scalar()
