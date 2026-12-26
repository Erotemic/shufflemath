"""`bounds.pass_gaps_needed`: its three facts, and the bound against plans with exact laws."""
import pytest
import random
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb

from experiments.human_shuffle.bounds import _uniform_neighbours, pass_gaps_needed, surviving_pairs
from experiments.human_shuffle.small_decks import replay
from experiments.literature_model_checks import single_tv


def test_every_survivor_set_has_two_words():
    """So the pairs of a pile survive a pass by independent fair coins, whatever came before."""
    for s in range(2, 11):
        seen, into = Counter(), Counter()
        for word in product((0, 1), repeat=s):
            heads, cards = [0, word.count(0)], []
            for b in word:
                cards.append(heads[b])
                heads[b] += 1
            alive = [j for j in range(s - 1) if word[j] == word[j + 1]]
            assert all(cards[j + 1] == cards[j] + 1 for j in alive)
            seen[frozenset(cards[j] for j in alive)] += 1
            into.update(alive)
        assert len(seen) == 2 ** (s - 1) and set(seen.values()) == {2}
        # each place receives a survivor half of the time: no place collects them
        assert all(into[j] == 2 ** (s - 1) for j in range(s - 1))


def test_uniform_neighbours():
    for n in range(2, 8):
        counts = Counter(sum(d[i + 1] == d[i] + 1 for i in range(n - 1)) for d in permutations(range(n)))
        total = sum(counts.values())
        assert _uniform_neighbours(n, n) == \
            [F(sum(min(w, m) * k for w, k in counts.items()), total) for m in range(n + 1)]


def test_survivor_caps():
    """Against the definition, by brute force over m."""
    n, eps = 9, F(1, 50)
    uniform = _uniform_neighbours(n, n)
    for r, b in enumerate(surviving_pairs(n, eps)):
        p = F(1, 2 ** r)
        law = [comb(n - 1, k) * p ** k * (1 - p) ** (n - 1 - k) for k in range(n)]
        assert b == min(uniform[m] + m * eps + sum((k - m) * law[k] for k in range(m, n))
                        for m in range(1, n))


def test_plain_riffling_obeys_it():
    for n in (2, 3, 5, 10, 20, 52, 100):
        for passes in range(1, 16):
            tv = single_tv(n, passes)
            if tv < 1 - F(1, n):
                assert pass_gaps_needed(n, tv, 0) <= passes * (n - 1)


def test_random_plans_obey_it():
    rng = random.Random(3)
    tight = 0
    for _ in range(150):
        n = rng.choice((4, 5, 6))
        sizes, path, gaps, cuts = [n], [], 0, 0
        budget = rng.randrange(1, 5)
        while len(sizes) > 1 or budget:
            i = rng.randrange(len(sizes))
            kind = rng.choice(("riffle", "riffle", "cut", "stack")) if budget else "stack"
            if kind == "riffle" and sizes[i] > 1:
                path.append((kind, (i,)))
                gaps += sizes[i] - 1
                budget -= 1
            elif kind == "cut" and sizes[i] > 1 and len(sizes) < 3:
                k = rng.randrange(1, sizes[i])
                path.append((kind, (i, k)))
                sizes[i:i + 1] = [k, sizes[i] - k]
                cuts += 1
            elif kind == "stack" and i + 1 < len(sizes):
                path.append((kind, (i,)))
                sizes[i:i + 2] = [sizes[i] + sizes[i + 1]]
        tv = replay(path, n)
        if tv < 1 - F(1, n):
            need = pass_gaps_needed(n, tv, cuts)
            assert need <= gaps
            tight += need > 0
    assert tight > 20


if __name__ == "__main__":        # the gate runs every file as a script
    raise SystemExit(pytest.main([__file__, "-q"]))
