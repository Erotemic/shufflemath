#!/usr/bin/env python3
"""Independent exact checks of the 431c46b capstone recipes, not Lean proofs."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial, prod


def inv(p):
    r = [0] * len(p)
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)


def trans(p, q):
    """Lean Equiv.trans: first p, then q."""
    return tuple(q[i] for i in p)


def rank(labels):
    return inv(tuple(sorted(range(len(labels)), key=lambda i: (labels[i], i))))


def weight(labels, p):
    return prod((p[x] for x in labels), start=Q(1))


def check_tie_rank_bijection():
    cases = 0
    laws = 0
    for n in range(1, 6):
        perms = list(permutations(range(n)))
        for p in [(Q(1, 2), Q(1, 2)), (Q(4, 5), Q(1, 5)),
                  (Q(1), Q(0)), (Q(1, 6), Q(1, 3), Q(1, 2))]:
            words = list(product(range(len(p)), repeat=n))
            image = set()
            rank_law = defaultdict(Q)
            for ell in words:
                for sigma in perms:
                    eta = trans(inv(sigma), ell)
                    r = trans(sigma, rank(eta))
                    # Explicit inverse, not a choice of positive-mass labels.
                    sig2 = trans(r, inv(rank(eta)))
                    ell2 = trans(sig2, eta)
                    assert (ell2, sig2) == (ell, sigma)
                    assert weight(eta, p) == weight(ell, p)
                    image.add((eta, r))
                    rank_law[r] += weight(ell, p) / len(perms)
                    cases += 1
            assert len(image) == len(words) * len(perms)
            assert rank_law == {r: Q(1, len(perms)) for r in perms}
            laws += 1
    print(f'Tie-rank transport: {cases} inverse/mass identities; {laws} exact rank laws')


def cut_perm(N, m, k):
    return tuple(i + k if m-k <= i < m else i-k if m <= i < m+k else i
                 for i in range(N))


def check_direct_owner():
    cases = 0
    equal_prefix_pairs = 0
    for N in range(1, 6):
        for m in range(N+1):
            n = N-m
            for d in permutations(range(N)):
                d_inv = inv(d)
                for k in range(min(m, n)+1):
                    seen = {}
                    for l, r in product(permutations(range(m)), permutations(range(n))):
                        rank_embed = l + tuple(m + x for x in r)
                        e = trans(inv(rank_embed), d)
                        actual = trans(cut_perm(N, m, k), e)
                        left = frozenset(actual[:m])
                        P = frozenset(i for i in range(m) if l[i] < m-k)
                        R = frozenset(i for i in range(n) if r[i] < k)
                        # No dependent allocation is constructed from P and R.
                        for x in range(N):
                            old = d_inv[x]
                            predicted = old in P if old < m else old-m in R
                            assert (x in left) == predicted
                            cases += 1
                        key = (P, R)
                        if key in seen:
                            assert seen[key] == left
                            equal_prefix_pairs += 1
                        else:
                            seen[key] = left
    print(f'Physical cut: {cases} card-owner identities; {equal_prefix_pairs} equal-prefix fiber comparisons')


def check_multipile_orbit():
    cases = 0
    fibers = 0
    for N in range(0, 6):
        decks = list(permutations(range(N)))
        # Noncontiguous, uneven, empty and singleton position blocks.
        owners = list(product(range(3), repeat=N))
        for owner in owners:
            blocks = [tuple(i for i, j in enumerate(owner) if j == s) for s in range(3)]
            all_fibers = defaultdict(set)
            for d in decks:
                all_fibers[tuple(owner[i] for i in inv(d))].add(d)
            for A, fiber in all_fibers.items():
                d = next(iter(fiber))
                out = set()
                for ps in product(*(list(permutations(b)) for b in blocks)):
                    q = list(range(N))
                    for b, pb in zip(blocks, ps):
                        for i, j in zip(b, pb):
                            q[i] = j
                    e = trans(q, d)
                    assert tuple(owner[i] for i in inv(e)) == A
                    out.add(e)
                    cases += 1
                assert out == fiber
                assert len(fiber) == prod(factorial(len(b)) for b in blocks)
                fibers += 1
    print(f'Generic local reset: {cases} action samples; {fibers} exact fibers')


def check_swap_square():
    cases = 0
    rows = 0
    for N in range(1, 6):
        for d in permutations(range(N)):
            d_inv = inv(d)
            # Deliberately retain diagonal choices, as in MixingBound.lean.
            for owner in product(range(3), repeat=N):
                A = tuple(owner[i] for i in d_inv)
                micro, macro = Counter(), Counter()
                for a, b in product(range(N), repeat=2):
                    q = list(range(N))
                    q[a], q[b] = q[b], q[a]
                    e = trans(q, d)
                    obs = tuple(owner[i] for i in inv(e))
                    direct = list(A)
                    direct[d[a]], direct[d[b]] = direct[d[b]], direct[d[a]]
                    assert obs == tuple(direct)
                    micro[obs] += 1
                    direct = list(A)
                    direct[a], direct[b] = direct[b], direct[a]
                    macro[tuple(direct)] += 1
                    cases += 1
                assert micro == macro
                assert sum(micro.values()) == N*N
                rows += 1
    # Distinct-only transpositions are not the same Markov kernel.
    start = (0, 1)
    lazy = Counter()
    distinct = Counter()
    for a, b in product(range(2), repeat=2):
        out = list(start)
        out[a], out[b] = out[b], out[a]
        lazy[tuple(out)] += 1
        if a != b:
            distinct[tuple(out)] += 1
    assert Q(lazy[start], sum(lazy.values())) == Q(1, 2)
    assert distinct[start] == 0
    print(f'Lazy transposition square: {cases} pointwise identities; {rows} exact rows')


if __name__ == '__main__':
    check_tie_rank_bijection()
    check_direct_owner()
    check_multipile_orbit()
    check_swap_square()
