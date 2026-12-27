"""The mixing potential behind `bounds.min_cuts`, followed on random scripts."""
import random
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, log2
from pathlib import Path

import pytest

from experiments.human_shuffle.bounds import coin_passes, min_cuts, two_cut_tv_floor
from experiments.human_shuffle.planner import plan
from experiments.human_shuffle.profile import load_profile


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
        [0, 0, 3, 5, 5, 12, 44, 110]
    assert min_cuts(500, 50, F(1, 100)) == 44
    assert min_cuts(100, 50, F(1, 100)) == 5        # packet count obstruction
    assert [min_cuts(100, 50, F(1, i)) for i in (2, 3, 40)] == [4, 5, 5]
    assert [min_cuts(52, 50, F(1, i)) for i in (2, 3, 10, 52, 53)] == [2, 2, 2, 3, 3]
    assert min_cuts(93, 47, small) == 5             # four in Lean, fifth by the count test
    assert min_cuts(93, 47, small, F(1, 20)) == 5   # however the piles are mixed
    assert min_cuts(503, 47, small) == 49
    assert min_cuts(500, 50, F(1, 2)) <= min_cuts(500, 50, F(1, 10)) <= 44


def test_coin_passes_at_equality():
    assert coin_passes(24, 3, F(2, 3)) == 1
    assert coin_passes(24, 3, F(2, 3) - F(1, 10**30)) == 2
    assert coin_passes(24, 3, F(23, 24)) == 0
    assert coin_passes(24, 3, F(1)) == 0


def test_two_cut_threshold():
    floor = two_cut_tv_floor(60, 50)
    assert floor == F(2960079518, 3427001253)
    assert min_cuts(60, 50, floor) == 2
    assert min_cuts(60, 50, floor - F(1, 10**12)) == 3
    assert min_cuts(60, 50, F(1, 10), F(1, 20)) == 3
    assert min_cuts(60, 50, 1 - F(1, factorial(60))) == 0
    assert min_cuts(100, 50, F(99, 100)) == 3
    assert two_cut_tv_floor(52, 52) == 0
    assert two_cut_tv_floor(52, 51) == F(1, 52)


def test_resting_ten():
    profile = load_profile(Path(__file__).resolve().parents[1] / "examples/profiles/reference_constant_time.json")
    for inv, seconds, counts in [(3, 86, [8, 8, 8]), (10, 118, [7, 9, 9, 8])]:
        result = plan(profile, 60, F(1, inv), proved=False)
        assert result.lower_bound_seconds == 30
        assert result.incumbent_seconds == seconds
        assert [a.args[1] for a in result.actions if a.kind == "riffle"] == counts
        assert "paper proof" in result.backing["lower_bound"]


@pytest.mark.parametrize("n", range(2, 7))
def test_two_cut_support(n):
    """Count reachable named orders for every script, allowing all local permutations.

    Mix each pile as soon as it is made. Its next use can be a cut or a
    stack in either order. Pile labels and moves only change those choices.
    """
    def mix(pile):
        return permutations(pile) if len(pile) <= cap else (pile,)

    def largest(states, left):
        sizes = tuple(map(len, next(iter(states))))
        best = len(states) if len(sizes) == 1 else 0
        for i, size in enumerate(sizes):
            if left:
                for k in range(1, size):
                    split = {p[:i] + p[i+1:] + (x, y) for p in states
                             for x in mix(p[i][:k]) for y in mix(p[i][k:])}
                    best = max(best, largest(split, left - 1))
            for j in range(len(sizes)):
                if j != i:
                    joined = {tuple(a for h, a in enumerate(p) if h not in (i, j)) + (x,)
                              for p in states for x in mix(p[i] + p[j])}
                    best = max(best, largest(joined, left))
        return best

    for cap in range(1, n):
        missing = 1 - F(largest({(tuple(range(n)),)}, 2), factorial(n))
        assert missing >= two_cut_tv_floor(n, cap)
        if n <= 2 * cap:
            assert missing == two_cut_tv_floor(n, cap)


def least_tv(n, cap, cuts, riffles):
    """Least TV of any plan with these cuts, at most ``riffles`` passes and no swap; the last
    word on `min_cuts` for tiny decks.  Laws are searched up to renaming the cards."""
    decks = list(permutations(range(n)))
    at = {d: i for i, d in enumerate(decks)}
    move = lambda q: [at[tuple(d[i] for i in q)] for d in decks]
    passes = {}
    for s in range(2, cap + 1):
        for lo in range(n - s + 1):
            passes[lo, s] = []
            for word in product((0, 1), repeat=s):
                seen, q = [0, s - sum(word)], list(range(n))
                for i, b in enumerate(word):
                    q[lo + i] = lo + seen[b]
                    seen[b] += 1
                passes[lo, s].append(move(q))
    names = [[at[tuple(p[c] for c in d)] for d in decks] for p in decks]
    best, seen = 1.0, set()

    def go(sizes, law, cuts, left):
        nonlocal best
        if len(sizes) == 1:
            best = min(best, sum(abs(x - 1 / len(decks)) for x in law) / 2)
        key = (sizes, cuts, left, min(tuple(law[i] for i in name) for name in names))
        if key in seen:
            return
        seen.add(key)
        lo = 0
        for i, s in enumerate(sizes):
            if left and 2 <= s <= cap:
                new = [0.0] * len(decks)
                for q in passes[lo, s]:
                    for a, b in enumerate(q):
                        new[b] += law[a] / 2 ** s
                go(sizes, new, cuts, left - 1)
            for k in range(1, s if cuts else 0):
                go(sizes[:i] + (k, s - k) + sizes[i + 1:], law, cuts - 1, left)
            for j, t in enumerate(sizes):       # pile j under pile i
                if i != j:
                    starts = [sum(sizes[:x]) for x in range(len(sizes) + 1)]
                    spans = [list(range(starts[x], starts[x + 1])) for x in range(len(sizes))]
                    spans[i] += spans[j]
                    q = [c for x, span in enumerate(spans) if x != j for c in span]
                    new = [0.0] * len(decks)
                    for a, b in enumerate(move(q)):
                        new[b] = law[a]
                    go(tuple(y + t * (x == i) for x, y in enumerate(sizes) if x != j),
                       new, cuts, left)
            lo += s

    go((n,), [1.0] + [0.0] * (len(decks) - 1), cuts, riffles)
    return best


def test_two_cuts_are_not_enough():
    assert abs(least_tv(3, 2, 2, 6) - 1 / 3) < 1e-9
    assert least_tv(3, 2, 3, 6) < 0.2
    assert least_tv(4, 3, 2, 4) >= 1 / 4 - 1e-9


def test_fixed_counts_are_far_from_uniform():
    """Three cuts, n >= 2 cap - 1: a final pile of e places with exactly j cards of a block of b."""
    from math import comb
    for cap in (10, 11, 20, 47, 50):
        for n in (2 * cap - 1, 2 * cap):
            for e in range(n - cap, cap + 1):
                for b in range(2, n - 1):
                    top = max(comb(b, j) * comb(n - b, e - j) for j in range(max(0, e + b - n), min(b, e) + 1))
                    assert 5 * top < 3 * comb(n, e)
                # a block of at least n - cap cards leaves at most one of them there
                b = n - cap
                assert 10 * (comb(n - b, e) + b * comb(n - b, e - 1)) < comb(n, e)


if __name__ == "__main__":        # the gate runs every file as a script
    raise SystemExit(pytest.main([__file__, "-q"]))
