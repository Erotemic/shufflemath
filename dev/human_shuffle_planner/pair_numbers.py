#!/usr/bin/env python3
"""Numbers for the mixing rate of 1000 cards when two cheap routes take turns (`PairRates` in
Shufflemath/HumanTime/PilePlans.lean), printed as Lean definitions.  About two minutes.

    python3 dev/human_shuffle_planner/pair_numbers.py

The first route deals inside four groups of five piles, the second one across the groups.  The traces
are those of `side_le_coeff`: the weights of the first piles are bounded by the eight exponentials
`nodes` of ThousandTraces.lean, which are read from there.  Nothing here is trusted: Lean checks every number.
"""
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path

from pile_numbers import distance_pairs, numbers, sizes

N, PILES, CARDS, E, D = 1000, 20, 50, 2 ** 464, 320000


def nodes():
    text = (Path(__file__).parents[2] / "Shufflemath/HumanTime/ThousandTraces.lean").read_text()
    text = text[text.index("def nodes"):]
    return [(int(c), int(a)) for c, a in re.findall(r"\((\d+), (\d+)\)", text[:text.index("]")])]


def times(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def power(a, n):
    out = [1]
    for _ in range(n):
        out = times(out, a)
    return out


def pack(v, w):
    return sum(x << (w * i) for i, x in enumerate(v))


def unpack(x, w, n):
    return [x >> (w * i) & (1 << w) - 1 for i in range(n)]


def cell(t, a=1):
    return [comb(t, k) ** 2 * factorial(k) * a ** k for k in range(t + 1)]


def multisets(kinds, n):
    """(weight, exponents) of the ways to take `n` of the `kinds` nodes."""
    if kinds == 1:
        yield 1, (n,)
        return
    for m in range(n + 1):
        for w, rest in multisets(kinds - 1, n - m):
            yield comb(n, m) * w, (m,) + rest


def product(polys, exps):
    out = [1]
    for p, e in zip(polys, exps):
        for _ in range(e):
            out = times(out, p)
    return out


def middle(come, go, w):
    """Packed polynomial of a middle pile."""
    return pack([factorial(CARDS - r) ** 2 * factorial(r) * come[r] * go[r] for r in range(CARDS + 1)], w)


def group_inside(ns, w):
    go, cells, total = power(times(cell(13), cell(12)), 2), [cell(10, a) for _, a in ns], 0
    for m, e in multisets(len(ns), 5):
        for (c, _), k in zip(ns, e):
            m *= c ** k
        total += m * middle(product(cells, e), go, w) ** 5
    return total


def group_across(ns, w):
    go, big, small = power(cell(10), 5), [cell(13, a) for _, a in ns], [cell(12, a) for _, a in ns]
    half = []
    for m, e in multisets(len(ns), 2):
        for (c, _), k in zip(ns, e):
            m *= c ** k
        half.append((m, product(big, e), product(small, e)))
    total = 0
    for m, x, y in half:
        for k, z, t in half:
            total += m * k * (middle(times(x, t), go, w) * middle(times(y, z), go, w)) ** 2
    return total


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    ns, w, big = nodes(), 7100, 28400
    with ProcessPoolExecutor(2) as pool:
        inside, across = pool.submit(group_inside, ns, w), pool.submit(group_across, ns, w)
        inside, across = inside.result(), across.result()
    inside = pack(unpack(inside, w, 5 * CARDS + 1), big) ** 4
    across = pack(unpack(across, w, 4 * CARDS + 1), big) ** 5
    digit = lambda x, J: x >> (big * J) & (1 << big) - 1
    den = 2 * E ** PILES * factorial(CARDS) ** (2 * PILES)
    tr = {J: F(factorial(J) * (digit(inside, J) + digit(across, J)), den * D ** J) - 1 for J in sizes(N)}
    numbers(N, PILES, tr, [6, 8], distance_pairs, "pair_numbers.py")


if __name__ == "__main__":
    main()
