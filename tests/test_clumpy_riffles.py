"""Clumpy riffles: each card comes from the same packet as the last one with probability ``stay``.

Lean: ``Shufflemath/HumanTime/Keeping.lean``."""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial

import pytest

from experiments.human_shuffle import clumpy
from experiments.human_shuffle.bounds import charged_cuts_time_lower_bound, pass_gaps_needed
from experiments.human_shuffle.faulty import pile_tv
from experiments.human_shuffle.planner import plan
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


@pytest.mark.parametrize("n, stay", [(4, F(7, 10)), (5, F(1, 3)), (5, F(3, 5))])
def test_exact_law_against_all_words(n, stay):
    decks, now = list(permutations(range(n))), {tuple(range(n)): F(1)}
    for _, tv in zip(range(4), clumpy.distances(n, stay)):
        assert tv == sum(abs(now.get(d, 0) - F(1, factorial(n))) for d in decks) / 2
        new = {}
        for d, p in now.items():
            for w, q in words(n, stay):
                e = riffle(w, d)
                new[e] = new.get(e, 0) + p * q
        now = new


def test_a_perfect_riffle_is_not_clumpy():
    for r, tv in zip(range(9), clumpy.distances(6, F(1, 2))):
        assert tv == pile_tv(6, r)


def test_planner_for_clumpy_riffles():
    profile = load_profile("examples/profiles/reference_constant_time.json")
    r = plan(profile, 5, F(1, 100), stay=F(7, 10))
    assert len(r.actions) == 18 and r.incumbent_seconds == 54 and r.tv_upper <= F(1, 100)
    assert 0 < r.lower_bound_seconds <= r.incumbent_seconds
    r = plan(profile, 52, F(1, 100), stay=F(7, 10))
    assert r.status == "NO_PLAN_WITHIN_BUDGET" and r.lower_bound_seconds == 42 and r.notes
    with pytest.raises(ValueError):
        plan(profile, 5, F(1, 100), stay=F(7, 10), fault=F(1, 20))


if __name__ == "__main__":        # the gate runs every file as a script
    raise SystemExit(pytest.main([__file__, "-q"]))
