#!/usr/bin/env python3
"""Independent exact checks of the *new* distribution bridges, not Lean proofs.

Decks are tuples mapping positions to named cards. Every weight is Fraction.
Only small finite examples are enumerated; no production deck is enumerated.
Run with the standard library alone.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial


def uniform(xs):
    xs = tuple(xs)
    assert xs
    return {x: F(1, len(xs)) for x in xs}


def push(law, fn):
    out = defaultdict(F)
    for x, mass in law.items():
        if mass:
            out[fn(x)] += mass
    return dict(out)


def independent(left, right):
    return {(x, y): p * q for x, p in left.items() for y, q in right.items() if p and q}


def mix(law, row):
    out = defaultdict(F)
    for x, mass in law.items():
        if mass:
            for y, py in row(x).items():
                if py:
                    out[y] += mass * py
    return dict(out)


def tv(x, y):
    return sum((abs(x.get(k, F(0)) - y.get(k, F(0))) for k in x.keys() | y.keys()), F(0)) / 2


def word_law(n, p):
    ans = {}
    for ell in product(range(len(p)), repeat=n):
        mass = F(1)
        for symbol in ell:
            mass *= p[symbol]
        if mass:
            ans[ell] = mass
    assert sum(ans.values()) == 1
    return ans


def plain_pull(z):
    ell, _priority = z
    return tuple(sorted(range(len(ell)), key=lambda i: (ell[i], i)))


def tie_pull(z):
    ell, priority = z
    return tuple(sorted(range(len(ell)), key=lambda i: (ell[i], priority[i])))


def pull_pair(deck, pair, m):
    l, r = pair
    return tuple(deck[i] for i in l) + tuple(deck[m+i] for i in r)


def cut(deck, m, k):
    return deck[:m-k] + deck[m:m+k] + deck[m-k:m] + deck[m+k:]


def obs(deck, m):
    # owner function, not just the identities moved across the boundary
    left = set(deck[:m])
    return tuple(0 if c in left else 1 for c in range(len(deck)))


def forget(a):
    return frozenset(i for i, owner in enumerate(a) if owner == 0)


def cut_size_law(N, m):
    return {k: F(comb(m, k)*comb(N-m, k), comb(N, m)) for k in range(min(m, N-m)+1)}


def rank_bridge_checks():
    cases = 0
    fixed = 0
    mixture = 0
    fair = 0
    for N in range(2, 6):
        Udeck = uniform(permutations(range(N)))
        for m in range(1, N):
            n = N - m
            UP = independent(uniform(permutations(range(m))), uniform(permutations(range(n))))
            W = cut_size_law(N, m)
            assert sum(W.values()) == 1
            Ualloc = push(Udeck, lambda d: obs(d, m))
            assert len(Ualloc) == comb(N, m)
            assert set(Ualloc.values()) == {F(1, comb(N, m))}
            starts = [tuple(range(N)), tuple(reversed(range(N))), tuple(range(1, N))+(0,)]
            scenarios = [((F(1,2), F(1,2)), (F(1,2), F(1,2))),
                         ((F(4,5), F(1,5)), (F(2,5), F(3,5))),
                         ((F(1), F(0)), (F(1,3), F(2,3))),
                         ((F(1,3),)*3, (F(1,3),)*3)]
            for pL, pR in scenarios:
                JL = independent(word_law(m, pL), uniform(permutations(range(m))))
                JR = independent(word_law(n, pR), uniform(permutations(range(n))))
                J = independent(JL, JR)
                PP = independent(push(JL, plain_pull), push(JR, plain_pull))
                assert independent(push(JL, tie_pull), push(JR, tie_pull)) == UP
                assert push(J, lambda z: (plain_pull(z[0]), plain_pull(z[1]))) == PP
                assert push(J, lambda z: (tie_pull(z[0]), tie_pull(z[1]))) == UP
                cases += 1
                budget = F(m,4)*max(pL) + F(n,4)*max(pR)
                for d in dict.fromkeys(starts):
                    actual_row = push(PP, lambda u: pull_pair(d, u, m))
                    ideal_row = push(UP, lambda u: pull_pair(d, u, m))
                    fiber = [e for e in Udeck if obs(e, m) == obs(d, m)]
                    assert ideal_row == uniform(fiber)
                    assert len(fiber) == factorial(m)*factorial(n)
                    for k in W:
                        def cutobs(u):
                            return obs(cut(pull_pair(d, u, m), m, k), m)
                        plain = push(J, lambda z: cutobs((plain_pull(z[0]), plain_pull(z[1]))))
                        tie = push(J, lambda z: cutobs((tie_pull(z[0]), tie_pull(z[1]))))
                        assert plain == push(PP, cutobs)
                        assert tie == push(UP, cutobs)
                        assert plain == push(actual_row, lambda e: obs(cut(e, m, k), m))
                        assert tie == push(ideal_row, lambda e: obs(cut(e, m, k), m))
                        assert tv(plain, tie) <= budget
                        fixed += 1
                    actual_deck = mix(actual_row, lambda e: push(W, lambda k: cut(e, m, k)))
                    ideal_deck = mix(ideal_row, lambda e: push(W, lambda k: cut(e, m, k)))
                    actual_alloc = push(actual_deck, lambda e: obs(e, m))
                    ideal_alloc = push(ideal_deck, lambda e: obs(e, m))
                    assert actual_alloc == mix(W, lambda k: push(actual_row, lambda e: obs(cut(e, m, k), m)))
                    assert ideal_alloc == Ualloc
                    assert tv(actual_alloc, Ualloc) <= budget
                    assert push(actual_alloc, forget) == push(actual_deck, lambda e: frozenset(e[:m]))
                    assert tv(push(actual_alloc, forget), push(Ualloc, forget)) <= tv(actual_alloc, Ualloc)
                    # Finite terminal stage, same actual row type; ideal fiber lift
                    post_pair = independent(push(word_law(m, (F(1,2),)*2), lambda ell: plain_pull((ell, None))),
                                            push(word_law(n, (F(1,2),)*2), lambda ell: plain_pull((ell, None))))
                    post_budget = tv(post_pair, UP)
                    post = mix(actual_deck, lambda e: push(post_pair, lambda u: pull_pair(e, u, m)))
                    ideal_post = mix(actual_deck, lambda e: push(UP, lambda u: pull_pair(e, u, m)))
                    assert tv(ideal_post, Udeck) == tv(actual_alloc, Ualloc)
                    assert tv(post, Udeck) <= post_budget + tv(actual_alloc, Ualloc)
                    mixture += 1
                    if pL == pR and len(set(pL)) == 1:
                        assert budget == F(N,4*len(pL))
                        fair += 1
    return cases, fixed, mixture, fair


def owner(deck, sizes):
    out = [None] * len(deck)
    j = 0
    for i, size in enumerate(sizes):
        for card in deck[j:j+size]:
            out[card] = i
        j += size
    return tuple(out)


def swap(deck, a, b):
    result = list(deck)
    result[a], result[b] = result[b], result[a]
    return tuple(result)


def swap_checks():
    pointwise = rows = fixed_pairs = 0
    for N in range(1, 6):
        sizes_list = [(N,), (0,N,0)] + [(a,b,N-a-b) for a in range(N+1) for b in range(N-a+1)]
        U = uniform(product(range(N), repeat=2))
        for sizes in dict.fromkeys(sizes_list):
            decks = [tuple(range(N)), tuple(reversed(range(N))), tuple(range(1,N))+(0,)]
            for d in dict.fromkeys(decks):
                A = owner(d, sizes)
                for a,b in U:
                    assert owner(swap(d,a,b),sizes) == swap(A,d[a],d[b])
                    pointwise += 1
                assert push(U, lambda ab: owner(swap(d,*ab), sizes)) == push(U, lambda ab: swap(A,*ab))
                rows += 1
                offsets = [sum(sizes[:i]) for i in range(len(sizes))]
                for i in range(len(sizes)):
                    for j in range(i+1,len(sizes)):
                        for k in range(min(sizes[i],sizes[j])+1):
                            X = tuple(combinations(range(offsets[i],offsets[i]+sizes[i]),k))
                            Y = tuple(combinations(range(offsets[j],offsets[j]+sizes[j]),k))
                            cards_i = tuple(combinations(sorted(c for c,o in enumerate(A) if o==i),k))
                            cards_j = tuple(combinations(sorted(c for c,o in enumerate(A) if o==j),k))
                            def phys(xy):
                                e = d
                                for a,b in zip(*xy):
                                    e = swap(e,a,b)
                                return owner(e,sizes)
                            def alloc(xy):
                                out = list(A)
                                for x in xy[0]: out[x] = j
                                for y in xy[1]: out[y] = i
                                return tuple(out)
                            assert push(uniform(product(X,Y)),phys) == push(uniform(product(cards_i,cards_j)),alloc)
                            fixed_pairs += 1
    return pointwise, rows, fixed_pairs


def eulerian(n):
    assert n > 0
    row = [1]
    for k in range(2, n + 1):
        row = [(d + 1) * (row[d] if d < len(row) else 0)
               + (k - d) * (row[d-1] if d else 0) for d in range(k)]
    assert sum(row) == factorial(n)
    return row


def exact_product_tv(n, m, r, s):
    # Count by descents, never enumerate the 99-card permutation space.
    a, b = 2**r, 2**s
    size = factorial(n) * factorial(m)
    denom = a**n * b**m
    return F(sum(c*d*abs(size*comb(a+n-1-i,n)*comb(b+m-1-j,m)-denom)
                 for i,c in enumerate(eulerian(n))
                 for j,d in enumerate(eulerian(m))), 2*size*denom)


def scalar_check():
    post = exact_product_tv(50,49,17,17)
    before = 2*post
    after = F(99,4*2**16)+post
    assert 0 < after < before < F(1,1000)
    print(f'99-card grouped exact budgets: 68 riffles {float(before):.15g}; '
          f'66 riffles {float(after):.15g}')


if __name__ == '__main__':
    a,b,c,d = rank_bridge_checks()
    print(f'Pair marginal transports: {a}; fixed-cut identities: {b}; full physical mixture + terminal checks: {c}; fair specializations: {d}')
    a,b,c = swap_checks()
    print(f'Position/card transposition identities: {a}; kernel rows: {b}; fixed-pair physical/alloc rows: {c}')
    scalar_check()
    print('All exact checks passed (small finite models and grouped exact scalar arithmetic).')
