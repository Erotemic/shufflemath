#!/usr/bin/env python3
"""Independent exact checks of the L5 physical cut assembly (not Lean proofs).

Decks are position -> card; rank is old -> new, pullback is its inverse.
No sampling. Small cases deliberately use nonidentity starts, unequal piles,
biased labels, cuts at endpoints, and different pre/post label alphabets.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import comb, factorial


def add(law, x, w):
    if w:
        law[x] += w


def tv(a, b):
    return sum((abs(a.get(x, 0) - b.get(x, 0)) for x in a.keys() | b.keys()), F(0)) / 2


def inv(p):
    r = [0] * len(p)
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)


def pull(labels, priority=None):
    if priority is None:
        priority = range(len(labels))
    return tuple(sorted(range(len(labels)), key=lambda i: (labels[i], priority[i])))


def weights(labels, p):
    w = F(1)
    for j in labels:
        w *= p[j]
    return w


def joint_cut_check(n, p):
    """Average conditional disagreement, including the empty-block branch."""
    perms = list(permutations(range(n)))
    nlabels = len(p)
    uniform = {s: F(1, len(perms)) for s in perms}
    tie = defaultdict(F)
    plain = defaultdict(F)
    expected = [F(0)] * (n + 1)
    mismatch = [F(0)] * (n + 1)
    words = 0
    for ell in product(range(nlabels), repeat=n):
        w = weights(ell, p)
        if not w:
            continue
        words += 1
        q = pull(ell)
        add(plain, q, w)
        blocks = []
        for k in range(n + 1):
            B = {i for i in range(n)
                 if sum(x < ell[i] for x in ell) < k < sum(x <= ell[i] for x in ell)}
            # A single removed coordinate determines membership in B.
            if 0 < k < n:
                for i in range(n):
                    rest = sorted(ell[:i] + ell[i+1:])
                    assert (i in B) == (ell[i] == rest[k-1])
            expected[k] += w * len(B)
            blocks.append(B)
        conditional = [0] * (n + 1)
        for priority in perms:
            z = pull(ell, priority)
            add(tie, z, w / len(perms))
            for k in range(n + 1):
                A, C = set(q[:k]), set(z[:k])
                B = blocks[k]
                assert A ^ C <= B
                conditional[k] += A != C
        for k, B in enumerate(blocks):
            e = F(conditional[k], len(perms))
            if not B:
                assert e == 0
            else:
                t = len(set(q[:k]) & B)
                assert e == 1 - F(1, comb(len(B), t))
            assert e <= F(len(B), 4)
            mismatch[k] += w * e
    assert tie == uniform, (n, p, tie)
    for k in range(n + 1):
        a, b = defaultdict(F), defaultdict(F)
        for q, w in plain.items():
            add(a, frozenset(q[:k]), w)
        for q, w in uniform.items():
            add(b, frozenset(q[:k]), w)
        assert tv(a, b) <= mismatch[k] <= expected[k] / 4
        assert expected[k] <= n * max(p)
        if len(set(p)) == 1 and 0 < k < n:
            assert expected[k] == F(n, len(p))
        if k in (0, n):
            assert mismatch[k] == expected[k] == 0
    return words, words * len(perms), n + 1


@lru_cache(None)
def local_law(n, p):
    law = defaultdict(F)
    for ell in product(range(len(p)), repeat=n):
        add(law, pull(ell), weights(ell, p))
    return dict(law)


@lru_cache(None)
def ideal_law(n):
    return {q: F(1, factorial(n)) for q in permutations(range(n))}


@lru_cache(None)
def pair_law(m, n, pL, pR):
    L = ideal_law(m) if pL is None else local_law(m, pL)
    R = ideal_law(n) if pR is None else local_law(n, pR)
    return {l + tuple(m + i for i in r): wl * wr
            for l, wl in L.items() for r, wr in R.items()}


def act(d, q):
    return tuple(d[i] for i in q)


def cut(d, m, k):
    return d[:m-k] + d[m:m+k] + d[m-k:m] + d[m+k:]


def left(d, m):
    return frozenset(d[:m])


def observe_pair(d, m, k, q):
    """Check the rank/pullback selected-pair identity without allocation casts."""
    e = act(d, q)
    m0 = m
    n = len(d) - m
    l, r = q[:m], tuple(i-m for i in q[m:])
    # q is a pullback, inv(q) is the old -> new rank.
    L = {d[i] for i, rank in enumerate(inv(l)) if rank >= m0-k}
    R = {d[m+i] for i, rank in enumerate(inv(r)) if rank < k}
    expected = (left(d, m) - L) | R
    assert expected == left(cut(e, m, k), m)
    assert len(L) == len(R) == k
    assert len(expected) == m
    return frozenset(expected)


def precut_law(d, m, k, law):
    out = defaultdict(F)
    for q, w in law.items():
        add(out, cut(act(d, q), m, k), w)
    return out


def project(law, m):
    out = defaultdict(F)
    for d, w in law.items():
        add(out, left(d, m), w)
    return out


def mix(d, m, law):
    N = len(d)
    out = defaultdict(F)
    for k in range(min(m, N-m)+1):
        wk = F(comb(m, k)*comb(N-m, k), comb(N, m))
        for e, w in precut_law(d, m, k, law).items():
            add(out, e, wk*w)
    assert sum(out.values()) == 1
    return out


def post(law, noise):
    out = defaultdict(F)
    for d, w in law.items():
        for q, z in noise.items():
            add(out, act(d, q), w*z)
    return out


def one_physical_check(d, m, preL, preR, postL, postR):
    N, n = len(d), len(d)-m
    actual_pre = pair_law(m, n, preL, preR)
    ideal = pair_law(m, n, None, None)
    actual_post = pair_law(m, n, postL, postR)
    U = ideal_law(N)
    projected_budget = F(0)
    cases = 0
    for k in range(min(m, n)+1):
        for q in actual_pre:
            observe_pair(d, m, k, q)
            cases += 1
        f = project(precut_law(d, m, k, actual_pre), m)
        h = project(precut_law(d, m, k, ideal), m)
        # Only each pile's own endpoint vanishes, not necessarily the other.
        eps = ((F(m,4)*max(preL) if 0 < k < m else 0) +
               (F(n,4)*max(preR) if 0 < k < n else 0))
        assert tv(f, h) <= eps
        if k == 0 or (k == m and k == n):
            assert f == h
        projected_budget += F(comb(m,k)*comb(n,k), comb(N,m))*min(F(1),eps)
    A, H = mix(d, m, actual_pre), mix(d, m, ideal)
    assert project(H,m) == project(U,m)
    projected = tv(project(A,m), project(H,m))
    assert projected <= projected_budget
    assert post(H,ideal) == U
    assert tv(post(A,ideal),U) == projected
    assert tv(post(A,actual_post),post(A,ideal)) <= tv(actual_post,ideal)
    assert tv(post(A,actual_post),U) <= projected_budget + tv(actual_post,ideal)
    return cases


def main():
    # Three-cycle: rank and pullback are not interchangeable.
    ell = (2,0,1)
    assert pull(ell) == (1,2,0) and inv(pull(ell)) == (2,0,1)
    # Nonuniform law: projecting rank rather than pull can change TV.
    p = (F(4,5), F(1,5))
    law = local_law(3,p)
    rank = {inv(q): w for q,w in law.items()}
    assert rank != law
    pull_prefix, rank_prefix = defaultdict(F), defaultdict(F)
    for q,w in law.items(): add(pull_prefix, q[0],w)
    for q,w in rank.items(): add(rank_prefix, q[0],w)
    assert pull_prefix != rank_prefix
    laws = [(F(1,2), F(1,2)), (F(4,5),F(1,5)), (F(1),F(0)),
            (F(1,3),)*3, (F(1,2),F(1,3),F(1,6))]
    words = samples = prefixes = 0
    for n in range(1,6):
        for p in laws:
            w,s,k = joint_cut_check(n,p)
            words += w; samples += s; prefixes += k
    print(f'Joint tie coupling: {words} positive-mass words, {samples} priority samples, {prefixes} prefix laws')
    runs = cases = 0
    for N in range(0,7):
        starts = list(permutations(range(N))) if N <= 4 else [tuple(range(N)),tuple(reversed(range(N))),tuple(range(1,N))+(0,)]
        for d in starts:
            for m in range(N+1):
                for preL,preR,postL,postR in [(laws[0],laws[3],laws[3],laws[0]),(laws[1],laws[4],laws[0],laws[3])]:
                    cases += one_physical_check(d,m,preL,preR,postL,postR)
                    runs += 1
    print(f'Physical pre/cut/post assembly: {runs} exact protocols, {cases} selected-pair identities')
    print('All checks passed; exact finite enumeration only, not proof of general theorems.')

if __name__ == '__main__':
    main()
