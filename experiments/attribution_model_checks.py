"""Exact small-deck checks of literature-informed redistribution identities.

These are independent checks, not Lean proofs or empirical observations.
Run from the repository root: python experiments/attribution_model_checks.py
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial, prod


def blocks(sizes):
    offset = 0
    result = []
    for size in sizes:
        result.append(tuple(range(offset, offset + size)))
        offset += size
    return result


def resets(sizes):
    """Position pullbacks that preserve every block, in top-to-bottom order."""
    for parts in product(*(permutations(b) for b in blocks(sizes))):
        yield tuple(card for part in parts for card in part)


def table(deck, source, dest):
    owners = [i for i, s in enumerate(source) for _ in range(s)]
    return tuple(sum(owners[deck[pos]] == i for pos in block)
                 for i in range(len(source)) for block in blocks(dest))


def fy(T, source, dest):
    n = sum(source)
    return Fraction(prod(map(factorial, source)) * prod(map(factorial, dest)),
                    factorial(n) * prod(map(factorial, T)))


def apply(deck, pullback):
    return tuple(deck[i] for i in pullback)


def tv(a, b):
    return sum(abs(a.get(k, 0) - b.get(k, 0)) for k in a.keys() | b.keys()) / 2


def check_transport(source, dest):
    n = sum(source)
    assert n == sum(dest)
    decks = list(permutations(range(n)))
    U = {d: Fraction(1, factorial(n)) for d in decks}
    fibers = defaultdict(list)
    for d in decks:
        fibers[table(d, source, dest)].append(d)
    pre = list(resets(source))
    post = list(resets(dest))
    normalizer = len(pre) * len(post)
    w_star = {T: fy(T, source, dest) for T in fibers}
    assert sum(w_star.values()) == 1
    conditional = {}
    outcomes = 0
    for T, fiber in fibers.items():
        assert w_star[T] == Fraction(len(fiber), factorial(n))
        # Use any representative as the fixed position redistribution D_T.
        D = fiber[0]
        counts = Counter(apply(apply(p, D), q) for p in pre for q in post)
        law = {d: Fraction(v, normalizer) for d, v in counts.items()}
        assert law == {d: Fraction(1, len(fiber)) for d in fiber}
        conditional[T] = law
        outcomes += normalizer
    # Full-support Fisher--Yates and deliberately restricted/arbitrary weights.
    tables = list(fibers)
    subset = set(tables[::2])
    w_submass = sum(w_star[T] for T in subset)
    w_cond = {T: w_star[T] / w_submass for T in subset}
    w_unif = {T: Fraction(1, len(tables)) for T in tables}
    for w in (w_star, w_cond, w_unif, {tables[0]: Fraction(1)}):
        mixture = defaultdict(Fraction)
        for T, p in w.items():
            for d, q in conditional[T].items():
                mixture[d] += p * q
        assert sum(mixture.values()) == 1
        assert tv(mixture, U) == tv(w, w_star)
    assert tv(w_cond, w_star) == 1 - w_submass
    return len(fibers), outcomes


def check_commander():
    n, m = 99, 50
    w = {k: Fraction(comb(m, k) * comb(n - m, k), comb(n, m))
         for k in range(min(m, n - m) + 1)}
    assert sum(w.values()) == 1
    mode = max(w, key=w.get)
    assert mode == 25
    ranked = sorted(w, key=w.get, reverse=True)
    eps = Fraction(1, 1000)
    assert 1 - sum(w[k] for k in ranked[:16]) > eps
    assert 1 - sum(w[k] for k in ranked[:17]) < eps
    assert set(ranked[:17]) == set(range(17, 34))
    print('Commander best single deterministic-cut residual:', float(1 - w[mode]))
    print('Commander 17..33 conditional-cut residual:',
          float(1 - sum(w[k] for k in range(17, 34))))


def main():
    cases = [((0,), (0,)), ((1, 0), (0, 1)), ((2, 2), (2, 2)),
             ((3, 2), (2, 3)), ((2, 2, 1), (3, 2)), ((2, 1, 2), (1, 2, 2)),
             ((2, 2, 2), (2, 2, 2)), ((1, 3, 2), (3, 0, 3)),
             ((4, 2), (1, 2, 3))]
    total_fibers = total_outcomes = 0
    for source, dest in cases:
        nf, no = check_transport(source, dest)
        total_fibers += nf
        total_outcomes += no
    check_commander()
    print(f'Checked {len(cases)} capacity pairs, {total_fibers} table fibers, '
          f'{total_outcomes} reset/redistribution outcomes.')


if __name__ == '__main__':
    main()
