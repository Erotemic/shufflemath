#!/usr/bin/env python3
"""Independent finite checks for the deterministic-cut proof handoff.

No production imports. Enumerate small named-card orders and subset choices;
compute the 99-card reduced count law via integer weights only. This is not a
replacement for the Lean operational proof or operator acceptance fixtures.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial


def membership(deck, m):
    return frozenset(deck[:m])


def block_swap(deck, m, k):
    return deck[:m-k] + deck[m:m+k] + deck[m-k:m] + deck[m+k:]


def reset_orders(left, n):
    right = set(range(n)) - left
    for a, b in product(permutations(sorted(left)), permutations(sorted(right))):
        yield a + b


def normalized_counts(counts):
    total = sum(counts.values())
    assert total > 0
    return {x: F(w, total) for x, w in counts.items() if w}


def cut_row(left, n, k):
    m = len(left)
    return normalized_counts(Counter(membership(block_swap(d, m, k), m)
                                     for d in reset_orders(left, n)))


def exchange_row(left, n, k):
    right = set(range(n)) - left
    counts = Counter()
    for out, inc in product(combinations(sorted(left), k), combinations(sorted(right), k)):
        counts[(left - frozenset(out)) | frozenset(inc)] += 1
    return normalized_counts(counts)


def lift(law, n):
    ans = {}
    for left, mass in law.items():
        f = factorial(len(left)) * factorial(n - len(left))
        for deck in reset_orders(left, n):
            assert deck not in ans
            ans[deck] = mass / f
    assert sum(ans.values()) == 1
    return ans


def actual_hdh(deck, m, k):
    # Literal reset, contiguous cut, reset. The final order is uniform within
    # each destination fiber; accumulate counts by enumeration, not a formula.
    n = len(deck)
    counts = Counter()
    for d in reset_orders(membership(deck, m), n):
        cut = block_swap(d, m, k)
        counts.update(reset_orders(membership(cut, m), n))
    return normalized_counts(counts)


def actual_sh(deck, m, k):
    # Independently sample position subsets, exchange selected positions using
    # reversed matching on one side (different matching from block_swap), then
    # reset each resulting allocation. No use of cut_row or exchange_row.
    n = len(deck)
    counts = Counter()
    for out, inc in product(combinations(range(m), k), combinations(range(m, n), k)):
        swapped = list(deck)
        for i, j in zip(out, reversed(inc)):
            swapped[i], swapped[j] = swapped[j], swapped[i]
        counts.update(reset_orders(membership(swapped, m), n))
    return normalized_counts(counts)


def advance(law, rows):
    out = Counter()
    for x, p in law.items():
        for y, q in rows[x].items():
            out[y] += p * q
    assert sum(out.values()) == 1
    return dict(out)


def check_small():
    rows_checked = 0
    deck_rows = 0
    repeated = 0
    for n in range(1, 8):
        for m in range(n + 1):
            members = [frozenset(a) for a in combinations(range(n), m)]
            for k in range(min(m, n-m) + 1):
                drows = {a: cut_row(a, n, k) for a in members}
                srows = {a: exchange_row(a, n, k) for a in members}
                assert drows == srows, (n, m, k)
                rows_checked += len(members)
                for a in members:
                    x = y = {a: F(1)}
                    for _ in range(3):
                        x = advance(x, drows)
                        y = advance(y, srows)
                        assert x == y
                    repeated += 1
                # Exhaustive actual full-deck H-D-H and S-H for <= 4 cards;
                # for 5/6 cards use one deliberately non-sorted deck per
                # membership (all other internal orders covered by reset).
                if n <= 4:
                    decks = permutations(range(n))
                elif n <= 6:
                    decks = (tuple(sorted(a, reverse=True)) + tuple(sorted(set(range(n))-a, reverse=True)) for a in members)
                else:
                    decks = ()
                for d in decks:
                    assert actual_hdh(d, m, k) == actual_sh(d, m, k), (n,m,k,d)
                    deck_rows += 1
    return rows_checked, deck_rows, repeated


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def commander_check():
    n, m, r, k = 99, 50, 50, 25
    xs = range(max(0, m-(n-r)), min(m,r)+1)
    den = comb(m,k)*comb(n-m,k)
    rows = {}
    for x in xs:
        w = Counter()
        for u in range(k+1):
            for v in range(k+1):
                mass = (choose(x,u)*choose(m-x,k-u)*choose(r-x,v)
                        *choose(n-m-r+x,k-v))
                if mass:
                    w[x-u+v] += mass
        assert all(y in xs for y in w) and sum(w.values()) == den
        rows[x] = w
    weights = {m: 1}
    D = 1
    for _ in range(3):
        new = Counter()
        for x, w in weights.items():
            for y, t in rows[x].items():
                new[y] += w*t
        weights = new
        D *= den
        assert sum(weights.values()) == D
    Z = comb(n,m)
    target = {x: comb(r,x)*comb(n-r,m-x) for x in xs}
    assert sum(target.values()) == Z
    q3 = F(sum(abs(weights.get(x,0)*Z-target[x]*D) for x in xs), 2*D*Z)
    expected = F(172379525755689183991816396516567920780192827919620440221147749,
                 6691837923759692633601708022649918108038775216019298375918637677488)
    assert q3 == expected
    phases = [(24,23)]*3 + [(23,23)]
    collision = sum(F(comb(50,2),2**l)+F(comb(49,2),2**r) for l,r in phases)
    budget = q3 + collision
    assert budget < F(1,1000)
    assert sum(l for l,r in phases) == 95
    assert sum(r for l,r in phases) == 92
    print(f'Commander q3 = {float(q3):.15g} (exactly matches existing Lean constant)')
    print(f'Four phase collision budget = {float(collision):.15g}')
    print(f'Combined upper bound = {float(budget):.15g}')
    print(f'Slack below 1/1000 = {float(F(1,1000)-budget):.15g}')


if __name__ == '__main__':
    a,b,c = check_small()
    print(f'PASS: {a} exact named-card observation rows; {b} literal full-deck H-D-H/S-H rows; {c} three-round laws')
    commander_check()
