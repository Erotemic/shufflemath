"""The mixing potential behind `bounds.min_cuts`, followed on random scripts."""
import random
from fractions import Fraction as F
from itertools import product
from math import log2

import pytest

from experiments.human_shuffle.bounds import min_cuts


def eta(size, p):
    return p * log2(size / p) if p > 1e-15 else 0.0


def riffle_kernel(s):
    """kernel[i][j]: chance that the card at i moves to j in one GSR pass."""
    k = [[0.0] * s for _ in range(s)]
    for word in product((0, 1), repeat=s):
        zeros, seen = word.count(0), [0, 0]
        for j, bit in enumerate(word):
            k[seen[bit] + bit * zeros][j] += 0.5 ** s
            seen[bit] += 1
    return k


def potential(n, cap, piles):
    """Phi + (#never riffled) log2 cap + cap * (#joins); piles hold (label, law)."""
    classes = {}
    for pile in piles:
        for label, law in pile:
            classes.setdefault(label, []).append(law)
    phi = sum(eta(len(laws), sum(law[c] for law in laws))
              for label, laws in classes.items() if label for c in range(n))
    joins = sum(a[0] != b[0] for pile in piles for a, b in zip(pile, pile[1:]))
    return phi + len(classes.get(0, ())) * log2(cap) + cap * joins


@pytest.mark.parametrize("seed", range(40))
def test_potential_budget(seed):
    rng = random.Random(seed)
    n, cap = rng.choice([(5, 3), (6, 3), (7, 4), (8, 4), (6, 2)])
    kernels = {s: riffle_kernel(s) for s in range(2, cap + 1)}
    piles = [[(0, [float(c == i) for c in range(n)]) for i in range(n)]]
    stacks, last = 0, potential(n, cap, piles)
    assert last == pytest.approx(n * log2(cap))
    for step in range(1, 120):
        budget = last
        i = rng.randrange(len(piles))
        pile = piles[i]
        kind = rng.choice("rrcs")
        if kind == "r" and 2 <= len(pile) <= cap:
            k, laws = kernels[len(pile)], [law for _, law in pile]
            piles[i] = [(step, [sum(k[a][b] * laws[a][c] for a in range(len(pile)))
                                for c in range(n)]) for b in range(len(pile))]
        elif kind == "c" and len(pile) > 1:
            cut = rng.randrange(1, len(pile))
            piles[i:i + 1] = [pile[:cut], pile[cut:]]
        elif kind == "s" and len(piles) > 1:
            other = piles.pop(i)
            piles[rng.randrange(len(piles))] += other
            budget += cap
            stacks += 1
        last = potential(n, cap, piles)
        assert last <= budget + 1e-9
    assert last <= n * log2(cap) + cap * stacks + 1e-9


def test_counts():
    small = F(1, 1000)
    assert [min_cuts(n, 50, small) for n in (40, 50, 52, 99, 100, 200, 500, 1000)] == \
        [0, 0, 1, 3, 3, 11, 43, 106]
    assert min_cuts(500, 50, F(1, 100)) == 42
    assert min_cuts(503, 47, small) == 47
    assert min_cuts(500, 50, F(1, 2)) <= min_cuts(500, 50, F(1, 10)) <= 42
