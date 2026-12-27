"""Clumpy riffles: each card comes from the same packet as the last one with probability ``stay``.

Lean: ``Shufflemath/HumanTime/Keeping.lean``."""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial

import pytest

from experiments.human_shuffle import clumpy, clumpy_plans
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
    bounds = clumpy.coupled(n, stay, F(1, 100), r_max=25)[0]
    exact = list(zip(bounds, list(zip(range(len(bounds) + 1), clumpy.distances(n, stay)))[1:]))
    assert len(exact) == len(bounds) > 5 and all(b >= tv for b, (_, tv) in exact)


def test_coupling_for_perfect_riffles_is_the_birthday_bound():
    for r, b in enumerate(clumpy.coupled(50, F(1, 2), F(1, 1000))[0], 1):
        assert b <= clumpy.MARGIN * F(50 * 49, 2 ** (r + 1)) and (r < 12 or b > F(50 * 49, 2 ** (r + 2)))


def test_short_cycles_for_a_full_hand():
    # The old insertion bound still exceeded 0.01038 at pass 90.
    bounds = clumpy.coupled(50, F(11, 20), F(1, 100), r_max=90)[0]
    assert len(bounds) == 90 and bounds[-2] > F(1, 100)
    assert F(9891, 10**6) < bounds[-1] < F(9892, 10**6)


def exact_plan(sizes, table, phases, stay):
    """Exact distance of a plan of riffles and routes, over all orders."""
    n = sum(sizes)
    starts = [sum(sizes[:i]) for i in range(len(sizes))]

    def add(law, moves):
        new = {}
        for deck, p in law.items():
            for move, q in moves:
                e = move(deck)
                new[e] = new.get(e, 0) + p * q
        return new

    def deal(x):
        cells = []
        for start, row in zip(starts, table):
            cells.append([])
            for t in row:
                cells[-1].append(x[start:start + t])
                start += t
        return sum((row[v] for v in range(len(sizes)) for row in cells), ())
    law = {tuple(range(n)): 1.0}
    for k, phase in enumerate(phases):
        if k:
            law = add(law, [(deal, 1.0)])
        for start, s, r in zip(starts, sizes, phase):
            moves = [(lambda x, w=w, a=start, b=start + s: x[:a] + riffle(w, x[a:b]) + x[b:], float(q)) for w, q in words(s, stay)]
            for _ in range(r):
                law = add(law, moves)
    return sum(abs(p - 1 / factorial(n)) for p in law.values()) / 2 + (1 - len(law) / factorial(n)) / 2


@pytest.mark.parametrize("sizes, table, active", [((3, 3), ((2, 1), (1, 2)), 2), ((4, 2), ((2, 2), (2, 0)), 1), ((3, 2), ((1, 2), (2, 0)), 1),
                                                  ((2, 2, 2), ((1, 1, 0), (0, 1, 1), (1, 0, 1)), 3)])
def test_plans_against_the_exact_law(sizes, table, active):
    """Bounds for a few passes per phase, with later phases undoing errors, are above the exact distance of the plan."""
    stay, n = F(3, 5), sum(sizes)
    for routes in (1, 2, 3):
        perfect = exact_plan(sizes, table, [[14] * active] * (routes + 1), F(1, 2))
        rules = clumpy_plans._rules(sizes, table, active, routes)
        for r in ((1, 3, 6), (4, 2, 5), (3, 6, 2)):
            phases, error = [[r[j % 3]] * active for j in range(routes + 1)], F(0)
            for j in range(routes + 1):
                for i in range(active):
                    key = (rules[i, routes - j],) if j < routes else ()
                    error += min(b[r[j % 3] - 1] for b in clumpy.coupled(sizes[i], stay, F(1, 10 ** 6), 14, key)[-1:])
            assert exact_plan(sizes, table, phases, stay) <= perfect + float(error) + 1e-9


def test_a_perfect_riffle_is_not_clumpy():
    for r, tv in zip(range(9), clumpy.distances(6, F(1, 2))):
        assert tv == pile_tv(6, r)


def test_planner_for_clumpy_riffles():
    profile = load_profile("examples/profiles/reference_constant_time.json")
    r = plan(profile, 5, F(1, 100), stay=F(7, 10))
    assert len(r.actions) == 18 and r.incumbent_seconds == 54 and r.tv_upper <= F(1, 100)
    assert 0 < r.lower_bound_seconds <= r.incumbent_seconds
    r = plan(profile, 52, F(1, 100), stay=F(11, 20))
    assert (r.incumbent_seconds, r.lower_bound_seconds) == (677, 30) and r.tv_upper <= F(1, 100)
    assert "not in Lean" in r.backing["plan"]
    assert plan(profile, 52, F(1, 100), stay=F(1, 2)).incumbent_seconds == plan(profile, 52, F(1, 100)).incumbent_seconds
    with pytest.raises(ValueError):
        plan(profile, 5, F(1, 100), stay=F(7, 10), fault=F(1, 20))


if __name__ == "__main__":        # the gate runs every file as a script
    raise SystemExit(pytest.main([__file__, "-q"]))
