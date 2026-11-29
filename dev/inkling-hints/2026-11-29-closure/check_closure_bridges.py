"""Independent exact checks for the remaining operational interfaces.

These check the proposed constructions on small finite sets, not Lean proofs.
No production imports, no Deck 99 enumeration, no random draws.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def blocks(cap):
    offset = 0
    out = []
    for n in cap:
        assert n >= 0
        out.append(tuple(range(offset, offset + n)))
        offset += n
    return out


def obs(deck, cap):
    return tuple(frozenset(deck[x] for x in b) for b in blocks(cap))


def move_perm(cap, i, j, t, front):
    """New position -> old position, as in Deck.trans action convention."""
    if not (0 <= i < len(cap) and 0 <= j < len(cap) and i != j and
            0 <= t <= cap[i]):
        raise ValueError('illegal move')
    old = blocks(cap)
    moved, old[i] = old[i][:t], old[i][t:]
    old[j] = moved + old[j] if front else old[j] + moved
    new_cap = tuple(map(len, old))
    q = sum(old, ())
    assert sorted(q) == list(range(sum(cap)))
    assert new_cap[i] == cap[i] - t and new_cap[j] == cap[j] + t
    assert all(new_cap[k] == cap[k] for k in range(len(cap)) if k not in (i, j))
    assert sum(new_cap) == sum(cap)
    return new_cap, q


def apply_perm(deck, q):
    return tuple(deck[x] for x in q)


def update_alloc(A, i, j, M):
    out = list(A)
    out[i] = A[i] - M
    out[j] = A[j] | M
    return tuple(out)


def compositions(n, p):
    if p == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for rest in compositions(n - i, p - 1):
                yield (i,) + rest


def normalized(counts):
    z = sum(counts.values())
    assert z > 0
    return {x: Fraction(v, z) for x, v in counts.items()}


def check_ordered_transfer():
    count = 0
    # Exhaust all three-pile layouts including empty piles, and all ordered
    # decks through N=5. Verify conditional laws fiber by fiber.
    for n in range(6):
        decks = list(permutations(range(n)))
        for cap in compositions(n, 3):
            fibers = defaultdict(list)
            for d in decks:
                fibers[obs(d, cap)].append(d)
            for i, j in permutations(range(3), 2):
                for t in range(cap[i] + 1):
                    for front in (False, True):
                        cap2, q = move_perm(cap, i, j, t, front)
                        # Global uniform transports exactly; for t=0, q=id.
                        assert Counter(apply_perm(d, q) for d in decks) == Counter(decks)
                        if t == 0:
                            assert q == tuple(range(n))
                        for A, ds in fibers.items():
                            out = Counter(obs(apply_perm(d, q), cap2) for d in ds)
                            expected = {update_alloc(A, i, j, frozenset(M)):
                                        Fraction(1, comb(cap[i], t))
                                        for M in combinations(sorted(A[i]), t)}
                            assert normalized(out) == expected
                            assert len(ds) == prod(factorial(v) for v in cap)
                            count += 1
    # Same allocation, different top card: no unconditional ordered-draw square.
    cap = (2, 1, 1)
    d, e = (0, 1, 2, 3), (1, 0, 2, 3)
    cap2, q = move_perm(cap, 0, 1, 1, True)
    assert obs(d, cap) == obs(e, cap)
    assert obs(apply_perm(d, q), cap2) != obs(apply_perm(e, q), cap2)
    # Conditional uniform within old allocation is not conditional uniformity
    # within the new destination allocation: the new first slot is always moved.
    A = obs(d, cap)
    ds = [x for x in permutations(range(4)) if obs(x, cap) == A]
    outputs = [apply_perm(x, q) for x in ds]
    y = outputs[0]
    dest = blocks(cap2)[1]
    alt = list(y)
    alt[dest[0]], alt[dest[1]] = alt[dest[1]], alt[dest[0]]
    assert obs(tuple(alt), cap2) == obs(y, cap2)
    assert tuple(alt) not in outputs
    return count


def check_twelve_card_run():
    cap = (6, 2, 2, 2)
    d = tuple(range(12))
    cumulative = d
    expected = [((5, 3, 2, 2), (1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11)),
                ((3, 3, 4, 2), (3, 4, 5, 0, 6, 7, 1, 2, 8, 9, 10, 11)),
                ((3, 2, 4, 3), (3, 4, 5, 6, 7, 1, 2, 8, 9, 0, 10, 11)),
                ((6, 2, 4, 0), (0, 10, 11, 3, 4, 5, 6, 7, 1, 2, 8, 9))]
    for (i, j, t), (want_cap, want_d) in zip(
            [(0, 1, 1), (0, 2, 2), (1, 3, 1), (3, 0, 3)], expected):
        cap, q = move_perm(cap, i, j, t, True)
        d = apply_perm(d, q)
        cumulative = tuple(cumulative[x] for x in q)
        assert (cap, d) == (want_cap, want_d)
        assert d == cumulative
    assert move_perm(cap, 3, 0, 0, True)[1] == tuple(range(12))
    try:
        move_perm(cap, 3, 0, 1, True)
    except ValueError:
        pass
    else:
        raise AssertionError('empty source accepted')
    return len(expected)


def swapped(deck, i, j):
    out = list(deck)
    out[i], out[j] = out[j], out[i]
    return tuple(out)


def swap_alloc(A, a, b):
    return tuple(frozenset(b if x == a else a if x == b else x for x in S) for S in A)


def check_transposition_square():
    checks = 0
    for n in range(1, 6):
        for cap in compositions(n, 3):
            for d in permutations(range(n)):
                A = obs(d, cap)
                lhs, rhs = Counter(), Counter()
                for i, j in product(range(n), repeat=2):
                    x = obs(swapped(d, i, j), cap)
                    assert x == swap_alloc(A, d[i], d[j])
                    lhs[x] += 1
                    rhs[swap_alloc(A, i, j)] += 1
                assert lhs == rhs  # reindex position pair by d x d
                checks += 1
    return checks


def check_fixed_pair_square():
    checks = 0
    for n in range(6):
        for cap in compositions(n, 3):
            P = blocks(cap)
            for d in permutations(range(n)):
                A = obs(d, cap)
                for i, j in combinations(range(3), 2):
                    for k in range(min(cap[i], cap[j]) + 1):
                        physical, abstract = Counter(), Counter()
                        for U in combinations(P[i], k):
                            for V in combinations(P[j], k):
                                q = list(range(n))
                                for u, v in zip(U, V):
                                    q[u], q[v] = v, u
                                assert all(q[q[x]] == x for x in range(n))
                                physical[obs(apply_perm(d, q), cap)] += 1
                        for U in combinations(sorted(A[i]), k):
                            for V in combinations(sorted(A[j]), k):
                                B = list(A)
                                B[i] = (A[i] - frozenset(U)) | frozenset(V)
                                B[j] = (A[j] - frozenset(V)) | frozenset(U)
                                abstract[tuple(B)] += 1
                        assert physical == abstract
                        assert sum(physical.values()) == comb(cap[i], k) * comb(cap[j], k)
                        checks += 1
    return checks


def check_histogram_reachability():
    checks = 0
    for n in range(6):
        for cap in compositions(n, 3):
            for c0 in range(n + 1):
                colors = (0,) * c0 + (1,) * (n - c0)
                C = (c0, n - c0)
                mass = Counter(tuple(tuple(sum(colors[x] == j for x in S) for j in range(2))
                                     for S in obs(d, cap)) for d in permutations(range(n)))
                feasible = set()
                for left_col in compositions(c0, 3):
                    if any(left_col[i] > cap[i] for i in range(3)):
                        continue
                    T = tuple((left_col[i], cap[i] - left_col[i]) for i in range(3))
                    feasible.add(T)
                    # Construct a card assignment one color at a time, without
                    # any profile-count raw subtype bijection.
                    piles = [[] for _ in cap]
                    for j in range(2):
                        identities = [x for x in range(n) if colors[x] == j]
                        start = 0
                        for i in range(3):
                            piles[i].extend(identities[start:start + T[i][j]])
                            start += T[i][j]
                        assert start == C[j]
                    d = tuple(x for pile in piles for x in pile)
                    assert sorted(d) == list(range(n))
                    assert tuple(tuple(sum(colors[x] == j for x in S) for j in range(2))
                                 for S in obs(d, cap)) == T
                    # Stationary mass of the observed table under uniform deck.
                    expect = Fraction(prod(factorial(x) for x in cap + C),
                                      factorial(n) * prod(factorial(x) for row in T for x in row))
                    assert Fraction(mass[T], factorial(n)) == expect
                    checks += 1
                assert set(mass) == feasible
    return checks


if __name__ == '__main__':
    for check in [check_ordered_transfer, check_twelve_card_run,
                  check_transposition_square, check_fixed_pair_square,
                  check_histogram_reachability]:
        print(f'{check.__name__}: {check()} cases passed')
