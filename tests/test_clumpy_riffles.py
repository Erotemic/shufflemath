"""Clumpy riffles: each card comes from the same packet as the last one with probability ``stay``.

Lean: ``Shufflemath/HumanTime/Keeping.lean``."""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial

import pytest

from experiments.literature_model_checks import chain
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


@pytest.mark.parametrize("n", [2, 3, 4, 5, 6])
@pytest.mark.parametrize("stay", [F(3, 10), F(1, 2), F(11, 20), F(7, 10), F(9, 10)])
def test_coupling_is_above_the_exact_law(n, stay):
    bounds = clumpy.coupled(n, stay, F(1, 100), r_max=25)
    exact = list(zip(bounds, list(zip(range(len(bounds) + 1), clumpy.distances(n, stay)))[1:]))
    assert len(exact) == len(bounds) > 5 and all(b >= tv for b, (_, tv) in exact)


def test_coupling_for_perfect_riffles_is_the_birthday_bound():
    for r, b in enumerate(clumpy.coupled(50, F(1, 2), F(1, 1000)), 1):
        assert b <= clumpy.MARGIN * F(50 * 49, 2 ** (r + 1)) and (r < 12 or b > F(50 * 49, 2 ** (r + 2)))


def test_piles_against_the_exact_law():
    """Six cards in two piles of three, dealt twice: the bound of the plan is above its exact distance."""
    n, stay, table = 6, F(3, 5), ((2, 1), (1, 2))
    ideal, one = chain(n, 3, 1, 2)[2], [F(1), *clumpy.coupled(3, stay, F(1, 100))]
    pile = list(words(3, stay))

    def add(law, moves):
        new = {}
        for deck, p in law.items():
            for move, q in moves:
                e = move(deck)
                new[e] = new.get(e, 0) + p * q
        return new
    for r in (2, 5):
        law = {tuple(range(n)): 1.0}
        for phase in range(3):
            if phase:       # pile 0 keeps two cards and sends one, pile 1 the other way round
                (a, b), (c, d) = table
                law = add(law, [(lambda x: x[:a] + x[3:3 + c] + x[a:3] + x[3 + c:], 1.0)])
            for _ in range(r):
                law = add(law, [(lambda x, w=w: riffle(w, x[:3]) + x[3:], float(q)) for w, q in pile])
                law = add(law, [(lambda x, w=w: x[:3] + riffle(w, x[3:]), float(q)) for w, q in pile])
        exact = sum(abs(p - 1 / factorial(n)) for p in law.values()) / 2 + (1 - len(law) / factorial(n)) / 2
        assert exact <= ideal + 6 * one[r]


def test_a_perfect_riffle_is_not_clumpy():
    for r, tv in zip(range(9), clumpy.distances(6, F(1, 2))):
        assert tv == pile_tv(6, r)


def test_planner_for_clumpy_riffles():
    profile = load_profile("examples/profiles/reference_constant_time.json")
    r = plan(profile, 5, F(1, 100), stay=F(7, 10))
    assert len(r.actions) == 18 and r.incumbent_seconds == 54 and r.tv_upper <= F(1, 100)
    assert 0 < r.lower_bound_seconds <= r.incumbent_seconds
    r = plan(profile, 52, F(1, 100), stay=F(11, 20))
    assert (r.incumbent_seconds, r.lower_bound_seconds) == (968, 30) and r.tv_upper <= F(1, 100)
    assert "not in Lean" in r.backing["plan"]
    assert plan(profile, 52, F(1, 100), stay=F(1, 2)).incumbent_seconds == plan(profile, 52, F(1, 100)).incumbent_seconds
    with pytest.raises(ValueError):
        plan(profile, 5, F(1, 100), stay=F(7, 10), fault=F(1, 20))


if __name__ == "__main__":        # the gate runs every file as a script
    raise SystemExit(pytest.main([__file__, "-q"]))
