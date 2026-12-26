"""`few_cuts`: the bound against exact laws of small scripts, and decks of two hands."""
import random
import subprocess
from fractions import Fraction as F
from math import factorial

import pytest

from experiments.human_shuffle.bounds import FEW_CUTS
from experiments.human_shuffle.few_cuts import SOURCE, Script, tv_lower
from experiments.human_shuffle.native import compiled

pytestmark = pytest.mark.skipif(compiled(SOURCE) is None, reason="needs a C++ compiler")


def exact_tv(n, cap, line, passes=3):
    """TV after the script, with ``passes`` GSR passes on every new pile that fits a hand."""
    law, sizes = {tuple(range(n)): 1.0}, [n]

    def move(law, words):
        out = {}
        for deck, p in law.items():
            for word in words:
                new = tuple(deck[i] for i in word)
                out[new] = out.get(new, 0) + p / len(words)
        return out

    ops = list(map(int, line.split()))
    for op, i, x in zip(ops[::3], ops[1::3], ops[2::3]):
        spans = [list(range(sum(sizes[:j]), sum(sizes[:j + 1]))) for j in range(len(sizes))]
        if op == 0:
            spans.append(spans[i][x:])
            spans[i] = spans[i][:x]
            touched = [i, len(spans) - 1]
        else:
            spans[i] += spans[x]
            last = spans.pop()
            touched = [i if i < len(spans) else x]
            if x < len(spans):
                spans[x] = last
        law = move(law, [[c for span in spans for c in span]])
        sizes = [len(span) for span in spans]
        for t in touched:
            s, lo = sizes[t], sum(sizes[:t])
            if 2 <= s <= cap:
                words = []
                for m in range(2 ** s):
                    heads = [lo, lo + s - bin(m).count("1")]
                    word = list(range(n))
                    for j in range(s):
                        b = m >> j & 1
                        word[lo + j] = heads[b]
                        heads[b] += 1
                    words.append(word)
                for _ in range(passes):
                    law = move(law, words)
    u = 1 / factorial(n)
    return (sum(abs(p - u) for p in law.values()) + (factorial(n) - len(law)) * u) / 2


@pytest.mark.parametrize("n, cap, cuts", [(5, 3, 3), (5, 4, 3), (6, 3, 4), (6, 5, 3)])
def test_bound_holds_for_exact_laws(n, cap, cuts):
    run = subprocess.run([str(compiled(SOURCE)), str(n), str(cap), str(cuts)],
                         capture_output=True, text=True, check=True)
    lines = run.stdout.splitlines()
    for line in random.Random(1).sample(lines, 6):
        bound = Script(n, cap, line).tv_lower(1)
        assert bound <= exact_tv(n, cap, line) + 1e-9


def test_two_full_hands():
    assert tv_lower(5, 3, 3) <= F(3, 10)            # the exact least TV, by small_decks.c
    assert tv_lower(13, 10, 3) == 0                 # no obstruction well below two hands
    assert tv_lower(20, 10, 3) == F(1, 10)
    assert tv_lower(20, 10, 4) == F(1, 10)
    assert tv_lower(21, 10, 4) == F(2, 21)
    for n in (80, 100):
        assert n in FEW_CUTS[50][3]
        assert tv_lower(n, 50, 3) >= F(2, n)


if __name__ == "__main__":        # the gate runs every file as a script
    raise SystemExit(pytest.main([__file__, "-q"]))
