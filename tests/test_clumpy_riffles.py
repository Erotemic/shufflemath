"""Clumpy riffles: each card comes from the same packet as the last one with probability ``stay``.

Lean: ``Shufflemath/HumanTime/Keeping.lean``."""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial

import pytest

from experiments.human_shuffle.bounds import charged_cuts_time_lower_bound, pass_gaps_needed
from experiments.human_shuffle.profile import load_profile


def words(s, stay):
    for w in product((0, 1), repeat=s):
        p = F(1, 2)
        for a, b in zip(w, w[1:]):
            p *= stay if a == b else 1 - stay
        yield w, p


def riffle(w, deck):
    """Letter 0 takes the next card of the upper packet, letter 1 of the lower one."""
    at = [0, w.count(0)]
    out = []
    for b in w:
        out.append(deck[at[b]])
        at[b] += 1
    return tuple(out)


@pytest.mark.parametrize("stay", [F(1, 2), F(3, 5), F(9, 10), F(1, 3)])
def test_every_pair_and_every_place(stay):
    """The two facts behind `WordLaw.Keeps`: both are exactly ``stay``."""
    s = 6
    pair, place = [F(0)] * (s - 1), [F(0)] * (s - 1)
    for w, p in words(s, stay):
        d = riffle(w, tuple(range(s)))
        for g in range(s - 1):
            if d[g + 1] == d[g] + 1 and w[g] == w[g + 1]:
                pair[d[g]] += p
                place[g] += p
    assert pair == place == [stay] * (s - 1)


@pytest.mark.parametrize("stay", [F(1, 2), F(7, 10), F(9, 10)])
def test_bound_is_below_exact_riffling(stay):
    n = 5
    law = {riffle(w, tuple(range(n))): F(0) for w, _ in words(n, stay)}
    for w, p in words(n, stay):
        law[riffle(w, tuple(range(n)))] += p
    decks = list(permutations(range(n)))
    now, checked = {decks[0]: 1.0}, 0
    for passes in range(60):
        tv = sum(abs(now.get(d, 0) - 1 / factorial(n)) for d in decks) / 2
        if tv < F(9, 10):
            assert pass_gaps_needed(n, F(tv) + F(1, 10 ** 9), 0, stay=stay) <= passes * (n - 1)
            checked += 1
        new = {}
        for d, p in now.items():
            for q, w in law.items():
                e = tuple(d[i] for i in q)
                new[e] = new.get(e, 0) + p * float(w)
        now = new
    assert checked > 10


def test_clumps_only_cost_time():
    prof = load_profile("examples/profiles/reference_constant_time.json")
    for n in (52, 200):
        low = [charged_cuts_time_lower_bound(prof, n, F(1, 1000), stay=F(k, 20))[0] for k in (10, 12, 14, 16)]
        assert low == sorted(low) and low[0] < low[-1]
        assert low[0] <= charged_cuts_time_lower_bound(prof, n, F(1, 1000))[0]
