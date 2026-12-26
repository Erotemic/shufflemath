#!/usr/bin/env python3
"""Certificate by degree for two full piles that exchange half their cards on every route.

    python3 two_full_piles.py                        # the plans in experiments/human_shuffle/full_piles.py (10 minutes)
    python3 two_full_piles.py 100 8,12,8 8,10,11,8   # passes per pile, phase by phase
    python3 two_full_piles.py --check                # against the full law of decks of 6 to 8 cards

Proof: docs/planning/proof-strategies/2026-12-26-two-full-piles.md.  Doubles, and quad precision for the traces.
Needs numpy, gmpy2 and g++.
"""
import subprocess
import sys
import tempfile
from decimal import Decimal, getcontext
from functools import lru_cache
from itertools import permutations
from math import comb, exp, factorial, inf, prod, sqrt
from pathlib import Path

import numpy as np
from gmpy2 import mpq

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "dev/human_shuffle_planner")]
from degree_norms import norm  # noqa: E402
from experiments.human_shuffle.plancherel import log_min_dims  # noqa: E402
from few_card_distance import centred, pairs, powers, shares  # noqa: E402

getcontext().prec = 45
CARDS = 22              # degrees up to here one by one, the rest together
HUNDRED = (50, 50), ((25, 25), (25, 25))
NINETY_NINE = (50, 49), ((25, 25), (25, 24))


@lru_cache(None)
def program():
    exe = Path(tempfile.mkdtemp()) / "two_full_piles"
    subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", str(Path(__file__).with_suffix(".cpp")),
                    "-o", str(exe), "-lquadmath"], check=True)
    return str(exe)


# --- one pile ---------------------------------------------------------------------------------
def shapes(n, m):
    if n == 0:
        yield ()
    for a in range(min(n, m), 0, -1):
        for rest in shapes(n - a, a):
            yield (a, *rest)


@lru_cache(None)
def dimension(shape):
    columns = [sum(x > j for x in shape) for j in range(shape[0])] if shape else []
    return factorial(sum(shape)) // prod(x - j + columns[j] - i - 1 for i, x in enumerate(shape) for j in range(x))


@lru_cache(None)
def frozen(s, k, top):
    """For each irreducible of S_s of degree k: eigenvalues of "freeze j random cards, mix the rest", j = 0..top."""
    out = []
    for low in shapes(k, s - k):
        shape, fixed = (s - k, *low), [0] * (top + 1)

        def strip(i, j, left):          # remove a horizontal strip, j cards stay
            if j > top:
                return
            if i == len(shape):
                fixed[j] += dimension(tuple(x for x in left if x))
                return
            for x in range(shape[i + 1] if i + 1 < len(shape) else 0, min(shape[i], top - j) + 1):
                strip(i + 1, j + x, (*left, x))
        strip(0, 0, ())
        out.append([mpq(x, dimension(shape)) for x in fixed])
    return out


@lru_cache(None)
def kernels(s):
    return powers(s, 13)


@lru_cache(None)
def norms(s, r):
    """Bounds for the norm of r passes on degree 0 to s-1, less the uniform part."""
    one, two = map(centred, kernels(s)[r])
    _, free, order = shares(one, two)
    second = max(sqrt(max(free, 0) / (s * (s - 3) / 2)) if s > 3 else 0, sqrt(order / ((s - 1) * (s - 2) / 2)))
    return (1, float(np.linalg.norm(one, 2)), second, *(norm(s, r, k) for k in range(3, s)))


@lru_cache(None)
def weights(s, r, squared, top):
    """Weights of the frozen averages whose sum is at least the norm (squared) on every degree up to top."""
    nu, w = [mpq(x) ** (1 + squared) for x in norms(s, r)], [mpq(0)] * (top + 1)
    for k in range(min(top, s - 1), -1, -1):
        w[k] = max((nu[k] - sum(w[j] * v[j] for j in range(k + 1, top + 1))) / v[k] for v in frozen(s, k, top))
    w[0] = 1 - sum(w[1:])
    return [str(Decimal(int(x.numerator)) / Decimal(int(x.denominator))) for x in w]


# --- one route --------------------------------------------------------------------------------
@lru_cache(None)
def clean(sizes, cells, p, q, end, top):
    """Clean traces of the route between phases p and q on 0..top cards; `end`: p is the first or the last phase."""
    args = [program(), *map(str, (top, top, *sizes, *cells[0], *cells[1]))]
    for passes, squared in ((p, end), (q, False)):
        for s, r in zip(sizes, passes):
            args += weights(s, r, squared, top)
    return [float(x) for x in subprocess.run(args, capture_output=True, text=True, check=True).stdout.split()]


def whole_trace(sizes, cells, first, second):
    """Bound for the trace on all functions of the deck; `first`, `second`: eigenvalues by degree for each pile."""
    def fixes(s, nu):                   # value at an order of the pile that leaves c cards in place
        return [sum(nu[k] * comb(c, k) / factorial(s - k) for k in range(min(c, s - 1) + 1)) for c in range(s + 1)]
    moved = [1, 0]
    while len(moved) <= max(sizes):
        moved.append((len(moved) - 1) * (moved[-1] + moved[-2]))
    a, b = ([fixes(s, nu) for s, nu in zip(sizes, x)] for x in (first, second))
    ways = [[[comb(t, c) * moved[t - c] for c in range(t + 1)] for t in row] for row in cells]
    out = 0.0
    for i, x in enumerate(ways[0][0]):
        for j, y in enumerate(ways[0][1]):
            for k, z in enumerate(ways[1][0]):
                out += float(x * y) * z * a[0][i + j] * b[0][i + k] * sum(
                    u * a[1][k + m] * b[1][j + m] for m, u in enumerate(ways[1][1]))
    return out * factorial(sum(sizes))


@lru_cache(None)
def least_dimension(n, degree):
    """log of the least dimension of a shape whose rows and columns all have at most n - degree boxes."""
    return min((log_min_dims(n, a)[n - a] for a in range(n - degree, 1, -1) if a * a >= n), default=inf)


def rest(sizes, cells, plan, top):
    """Shares of all degrees above top."""
    n = sum(sizes)
    square = [[[x * x for x in norms(s, r)] for s, r in zip(sizes, p)] for p in plan]
    plain = [[norms(s, r) for s, r in zip(sizes, p)] for p in plan]
    middle = plain if len(plan) == 3 else square        # three phases share the middle one between both routes
    left = whole_trace(sizes, cells, square[0], middle[1])
    right = whole_trace(sizes, cells, square[-1], middle[-2])
    tall = max(x * y for i, x in enumerate(middle[-2][0]) for j, y in enumerate(middle[-2][1]) if i + j >= n - top - 2)
    return left * (right * exp(-least_dimension(n, top + 1)) + tall)


# --- a plan ----------------------------------------------------------------------------------
def few(sizes, cells, plan):
    """Shares of degree 1 and 2, from the kernels of one and two cards."""
    (s1, s2), n = sizes, sum(sizes)
    top, keep, ix = cells[0][0], cells[1][1], pairs(n)
    source = np.r_[0:top, s1 + keep:n, s1:s1 + keep, top:s1]

    def phase(passes):
        one, two = np.zeros((n, n)), np.zeros((n * (n - 1),) * 2)
        parts = [(0, s1, *kernels(s1)[passes[0]]), (s1, s2, *kernels(s2)[passes[1]])]
        for o, s, k1, k2 in parts:
            one[o:o + s, o:o + s] = k1
            i, j = np.array([(i, j) for i in range(s) for j in range(s) if i != j]).T
            at = ix[i + o, j + o]
            two[np.ix_(at, at)] = k2
        for (o, s, k, _), (u, t, m, _) in (parts, parts[::-1]):
            i, j = (x.ravel() for x in np.indices((s, t)))
            at = ix[i + o, j + u]
            two[np.ix_(at, at)] = np.kron(k, m)
        return one, two

    i, j = np.array([(i, j) for i in range(n) for j in range(n) if i != j]).T
    move = ix[source[i], source[j]]
    x1, x2 = map(centred, phase(plan[0]))
    for passes in plan[1:]:
        one, two = phase(passes)
        x1, x2 = x1[:, source] @ one, x2[:, move] @ two
    return sum(shares(x1, x2))


def certify(sizes, cells, plan, top=CARDS):
    """Shares of degrees 1 and 2 together (exact), 3..top one by one, and the rest.  TV <= half the root of the sum."""
    last = len(plan) - 1
    routes = [clean(sizes, cells, plan[0], plan[1], True, top)]
    routes += [clean(sizes, cells, plan[i], plan[i + 1], False, top) for i in range(1, last - 1)]
    routes += [clean(sizes, cells, plan[last], plan[last - 1], True, top)]
    n = sum(sizes)
    return few(sizes, cells, plan), [comb(n, j) * prod(q[j] for q in routes) for j in range(3, top + 1)], rest(
        sizes, cells, plan, top)


def true_square(sizes, cells, plan):
    """Mean square of the likelihood ratio less 1, from the law of all orders."""
    (s1, s2), n = sizes, sum(sizes)
    decks = np.array(list(permutations(range(n))))
    code = n ** np.arange(n)
    order = np.argsort(decks @ code)
    keys = (decks @ code)[order]

    def index(d):
        return order[np.searchsorted(keys, d @ code)]
    top, keep = cells[0][0], cells[1][1]
    goes = np.argsort(np.r_[0:top, s1 + keep:n, s1:s1 + keep, top:s1])
    law = np.zeros(len(decks))
    law[index(np.arange(n)[None])] = 1
    for step, passes in enumerate(plan):
        if step:
            law[index(goes[decks])] = law.copy()
        for o, s, r in ((0, s1, passes[0]), (s1, s2, passes[1])):
            new = np.zeros_like(law)
            for p in permutations(range(s)):
                down = sum(p[i] > p[i + 1] for i in range(s - 1))
                place = np.arange(n)
                place[o:o + s] = np.array(p) + o
                new[index(place[decks])] += law * (comb(2 ** r + s - 1 - down, s) / 2 ** (r * s))
            law = new
    return ((law * len(law) - 1) ** 2).mean()


def check():
    for sizes, cells, top, plans in (
            ((3, 3), ((2, 1), (1, 2)), 3, (((2, 2), (3, 3), (2, 2)), ((3, 2), (4, 3), (2, 3)), ((3, 3),) * 4)),
            ((4, 3), ((2, 2), (2, 1)), 3, (((3, 3), (4, 4), (3, 3)), ((3, 2), (4, 3), (2, 3)), ((3, 3),) * 4)),
            ((4, 4), ((2, 2), (2, 2)), 4, (((3, 3), (5, 5), (3, 3)), ((4, 3), (4, 5), (3, 3)),
                                           ((3, 3), (4, 4), (4, 4), (3, 3))))):
        for plan in plans:
            low, middle, high = certify(sizes, cells, plan, top)
            true = true_square(sizes, cells, plan)
            assert low <= true * (1 + 1e-9) and true <= low + sum(middle) + high
            print(sizes, plan, "exact low part %.3e <= true %.3e <= bound %.3e" % (low, true, low + sum(middle) + high))


def main(argv):
    if argv == ["--check"]:
        return check()
    if argv:
        jobs = [(int(argv[0]), tuple((int(r),) * 2 for r in a.split(","))) for a in argv[1:]]
    else:
        from experiments.human_shuffle.full_piles import PLANS
        jobs = [(n, tuple((r, r) for r in passes)) for n in PLANS for passes, _ in PLANS[n]]
    for n, plan in jobs:
        low, middle, high = certify(*{99: NINETY_NINE, 100: HUNDRED}[n], plan)
        print(n, [p[0] for p in plan], "passes", sum(map(sum, plan)), "| degrees 1, 2: %.1e | 3, 4, ...:" % low,
              *("%.1e" % x for x in middle[:6]), "| above %d: %.1e | TV <= %.4e" % (
                  CARDS, high, sqrt(low + sum(middle) + high) / 2), flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
