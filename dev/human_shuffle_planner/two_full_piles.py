#!/usr/bin/env python3
"""Certificate by degree for two full piles that exchange half their cards on every route.

    python3 two_full_piles.py                        # the plans in experiments/human_shuffle/full_piles.py (5 minutes)
    python3 two_full_piles.py 100 7,11/10,7 7,10,10,7   # passes per pile (first/second), by phase
    python3 two_full_piles.py --check                # against the full law of decks of 6 to 8 cards

Proof: docs/planning/proof-strategies/2026-12-26-two-full-piles.md.  Every number is an upper bound: fractions,
or floating point with a proved bound for its error (section "Rounding" of the note).
Needs numpy, gmpy2 and g++.
"""
import subprocess
import sys
import tempfile
from decimal import Decimal, getcontext
from functools import lru_cache
from itertools import permutations
from math import comb, exp, factorial, inf, isqrt, prod
from pathlib import Path

import numpy as np
from gmpy2 import mpq

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "dev/human_shuffle_planner")]
from degree_norms import chi, dims  # noqa: E402
from experiments.human_shuffle.plancherel import log_min_dims  # noqa: E402
from few_card_distance import pairs, powers  # noqa: E402

getcontext().prec = 45
CARDS = 8               # degrees up to here one by one, the rest together
SOLVED = 14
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


UNIT = 2.0 ** -53
PASS = 6000 * UNIT      # relative error of an entry of one pass: at most 17^3 terms, each a few products of comb / 2^n


@lru_cache(None)
def kernels(s):
    return powers(s, 13)


def kernel_error(s, r):
    """Relative error of every entry of r passes: products of nonnegative matrices, any order of summation."""
    return 1.01 * r * (PASS + s * s * UNIT)


def up(x):
    """A number with 80 binary digits, at least x > 0."""
    x = mpq(x)
    shift = 80 - int(x.numerator).bit_length() + int(x.denominator).bit_length()
    scale = mpq(2) ** shift
    return mpq(int(x * scale) + 1) / scale


def root(x):
    """At least the square root of x > 0."""
    x = up(x)
    scale = 2 ** (100 + abs(int(x.denominator).bit_length() - int(x.numerator).bit_length()))
    return up(mpq(isqrt(int(x * scale * scale)) + 1, scale))


def squares_of(one, two, error):
    """Upper bounds for the squared HS norms of the parts of a kernel: one card; an unordered pair, less one card;
    what depends on the order, less one card.  `error` bounds the relative error of the entries.

    Centring and averaging over the orders are projections, so the error of a norm is at most error * |kernel|, plus a few
    units per entry; a sum of N squares has a relative error of at most N units."""
    n, size = len(one), len(two)
    i, j = np.array([(i, j) for i in range(n) for j in range(n) if i != j]).T
    rev = pairs(n)[j, i]
    even = (two + two[rev] + two[:, rev] + two[rev][:, rev]) / 4 - 1 / size

    def between(m, whole):              # bounds for the square of the true norm of the computed m
        value = float(np.linalg.norm(m))
        slack = (error + 20 * UNIT) * (2 + float(np.linalg.norm(whole))) + 2 * m.size * UNIT * value
        return mpq(max(value - slack, 0)) ** 2, mpq(value + slack) ** 2
    (low1, high1), (low2, high2), (_, high) = between(one - 1 / n, one), between(even, two), between(two - 1 / size, two)
    return high1, max(high2 - low1, 0), max(high - low2 - low1, 0)


def operator_norm(one, error):
    """Upper bound for the norm of the centred kernel of one card: t^2 - A^T A is positive definite, in fractions."""
    n = len(one)
    a = np.array([[mpq(x) - mpq(1, n) for x in row] for row in one.tolist()], dtype=object)
    t = mpq(float(np.linalg.norm(one - 1 / n, 2)) * (1 + 1e-9) + 1e-15)
    m = t * t * np.array([[mpq(i == j) for j in range(n)] for i in range(n)], dtype=object) - a.T @ a
    for k in range(n):
        assert m[k, k] > 0
        m[k + 1:, k + 1:] -= np.outer(m[k + 1:, k], m[k, k + 1:]) / m[k, k]
    return up(t + mpq(error * (2 + float(np.linalg.norm(one)))))


@lru_cache(None)
def both_norms(s, r):
    """Bounds on degree 0 to s-1 for r passes less the uniform part: the norm, and the squared HS norm on an irreducible."""
    one, two = kernels(s)[r]
    error = kernel_error(s, r)
    h1, free, order = squares_of(one, two, error)
    # the squared norms count both irreducibles of degree 2 once in the kernel, so they are their squared HS norms
    square = [mpq(1), up(h1), up(max(free if s > 3 else 0, order))]
    square += [up(chi(s, r, (k + 1) // 2) / dims(s)[k]) for k in range(3, s)]
    return (mpq(1), min(operator_norm(one, error), root(square[1])), *map(root, square[2:])), tuple(square)


def norms(s, r):
    return both_norms(s, r)[0]


def squares(s, r):
    return both_norms(s, r)[1]


def least(t):
    """Least dimension of an irreducible of S_t by degree."""
    return [1] if t == 1 else [dims(t)[k] for k in range(t)]


@lru_cache(None)
def weights(s, bound, top):
    """Weights w of the frozen averages whose sum is at least bound[k] on every degree k up to top, as decimals."""
    nu, w = [mpq(x) * (1 + mpq(1, 10 ** 15)) for x in bound], [mpq(0)] * (top + 1)
    for k in range(min(top, s - 1), -1, -1):
        w[k] = max((nu[k] - sum(w[j] * v[j] for j in range(k + 1, top + 1))) / v[k] for v in frozen(s, k, top))
        w[k] = mpq(text(w[k]))
        assert all(sum(x * y for x, y in zip(w, v)) >= bound[k] for v in frozen(s, k, top))
    return w


@lru_cache(None)
def all_weights(s, bound):
    """The same for every degree: solved up to degree SOLVED, and above it bound * C(s, k), which is not negative."""
    low = min(SOLVED, s - 1)
    w = [mpq(x) * comb(s, k) for k, x in enumerate(bound)]
    for k in range(low, -1, -1):
        w[k] = max((mpq(bound[k]) - sum(w[j] * v[j] for j in range(k + 1, s))) / v[k] for v in frozen(s, k, s - 1))
    return w


# --- one route --------------------------------------------------------------------------------
def text(x):
    """45 digits."""
    return str(Decimal(int(x.numerator)) / Decimal(int(x.denominator)))


def few_card_traces(sizes, cells, first, second, slices, top):
    """Upper bounds for the clean traces of M_0 D T M_1 T on 0..top cards, from the weights of M_0 and M_1 (by pile) and of D (by cell, or none)."""
    args = [program(), *map(str, (top, top, *sizes, *cells[0], *cells[1]))]
    for w in (*first, *second, *slices):
        args += map(text, w)
    out = [mpq(x) for x in subprocess.run(args, capture_output=True, text=True, check=True).stdout.split()]
    return [value + error for value, error in zip(out[::2], out[1::2])]


@lru_cache(None)
def clean(sizes, cells, p, q, end, top):
    """Clean traces of the route between phases p and q on 0..top cards; `end`: p is the first or the last phase."""
    first = [weights(s, squares(s, r) if end else norms(s, r), top) for s, r in zip(sizes, p)]
    slices = [weights(t, tuple(mpq(1, x) for x in least(t)), top) for row in cells for t in row] if end else []
    return few_card_traces(sizes, cells, first, [weights(s, norms(s, r), top) for s, r in zip(sizes, q)], slices, top)


@lru_cache(None)
def gram(t, divide):
    """Sum over the irreducibles of S_t of d (or d^2) times the eigenvalues of "freeze i" and "freeze j", over t!."""
    fixed = []
    for shape in shapes(t, t):
        d, count = dimension(shape), [0] * (t + 1)

        def strip(i, j, left):
            if i == len(shape):
                count[j] += dimension(tuple(x for x in left if x))
                return
            for x in range(shape[i + 1] if i + 1 < len(shape) else 0, shape[i] + 1):
                strip(i + 1, j + x, (*left, x))
        strip(0, 0, ())
        fixed.append([mpq(x, d if divide else 1) for x in count])
    a = np.array(fixed, dtype=object)
    weight = np.array([[dimension(x)] for x in shapes(t, t)], dtype=object) if divide else 1
    return (a * weight).T @ a / factorial(t)


def whole_trace(sizes, cells, first, second, divide=True):
    """The trace of M_0 D T M_1 T on all functions of the deck; D is 1 / dimension on each cell (or 1)."""
    def on_cells(s, cell, w):           # M on the permutations that keep the cells of a pile
        a, b = cell
        return np.array([[w[i + j] * comb(a, i) * comb(b, j) * mpq(factorial(a - i) * factorial(b - j),
                                                                  factorial(s - i - j) * comb(s, i + j))
                          if i + j < s else mpq(0) for j in range(b + 1)] for i in range(a + 1)], dtype=object)
    x, y = (on_cells(s, c, w) for s, c, w in zip(sizes, cells, first))
    u, v = (on_cells(s, c, w) for s, c, w in zip(sizes, zip(*cells), second))
    g = [[gram(t, divide) for t in row] for row in cells]
    left, right = g[0][0].T @ x @ g[0][1], g[1][0].T @ y @ g[1][1]
    return ((u.T @ left @ v) * right).sum() * factorial(sum(sizes))


@lru_cache(None)
def least_dimension(n, degree):
    """log of the least dimension of a shape whose rows and columns all have at most n - degree boxes."""
    return min((log_min_dims(n, a)[n - a] for a in range(n - degree, 1, -1) if a * a >= n), default=inf) - 1e-6


def rest(sizes, cells, plan, top):
    """Shares of all degrees above top."""
    n = sum(sizes)
    power = 1 if len(plan) == 3 else 2                  # three phases share the middle one between both routes
    second, before = ([tuple(x ** power for x in norms(s, r)) for s, r in zip(sizes, plan[i])] for i in (1, -2))

    def trace(end, inner):
        return whole_trace(sizes, cells, [all_weights(s, squares(s, r)) for s, r in zip(sizes, end)],
                           [all_weights(s, x) for s, x in zip(sizes, inner)])
    tall = max((x * y for i, x in enumerate(before[0]) for j, y in enumerate(before[1]) if i + j >= n - top - 2))
    return trace(plan[0], second) * (trace(plan[-1], before) * mpq(exp(-least_dimension(n, top + 1))) + tall)


# --- a plan ----------------------------------------------------------------------------------
def few(sizes, cells, plan):
    """Share of degrees 1 and 2, from the kernels of one and two cards."""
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
    x1, x2 = phase(plan[0])
    for passes in plan[1:]:
        one, two = phase(passes)
        x1, x2 = x1[:, source] @ one, x2[:, move] @ two
    error = 1.01 * sum(2 * max(kernel_error(s, r) for s, r in zip(sizes, p)) + n * n * UNIT for p in plan)
    one, free, order = squares_of(x1, x2, error)
    return (n - 1) * one + mpq(n * (n - 3), 2) * free + mpq((n - 1) * (n - 2), 2) * order


def certify(sizes, cells, plan, top=CARDS):
    """Upper bounds for the shares of degrees 1 and 2 together (sharp), 3..top one by one, and the rest.  TV <= half the root of the sum."""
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


def check_traces():
    """Traces on a few cards and on all orders of six cards, from explicit matrices."""
    from itertools import combinations
    sizes, cells, goes, n = (3, 3), ((2, 1), (1, 2)), [0, 1, 3, 2, 4, 5], 6
    blocks = [[0, 1], [2], [3], [4, 5]]
    piles = [[0, 1, 2], [3, 4, 5]]
    rng = np.random.default_rng(1)

    def mixed(states, places, w):       # sum of w[k] "freeze k random cards of places, mix the rest", as a matrix
        index, out = {x: i for i, x in enumerate(states)}, np.zeros((len(states),) * 2)
        for k, x in enumerate(w[:len(places) + 1]):
            for keep in combinations(places, k):
                free = [i for i in places if i not in keep]
                for image in permutations(free):
                    move = list(range(n))
                    for i, j in zip(free, image):
                        move[i] = j
                    for a, i in index.items():
                        out[i, index[tuple(move[z] for z in a)]] += x / comb(len(places), k) / factorial(len(free))
        return out

    def matrix(states, first, second, slices):
        index = {x: i for i, x in enumerate(states)}
        t = np.zeros((len(states),) * 2)
        for a, i in index.items():
            t[i, index[tuple(goes[z] for z in a)]] = 1
        ops = [mixed(states, p, w) for p, w in zip(piles + blocks, [*first, *slices])]
        out = np.eye(len(states))
        for m in (*ops, t, *(mixed(states, p, w) for p, w in zip(piles, second)), t):
            out = out @ m
        return np.trace(out)
    top = 3
    draw = lambda t: [mpq(int(x), 16) if k <= t else mpq(0) for k, x in enumerate(rng.integers(-9, 17, top + 1))]  # noqa: E731
    first, second = ([draw(s) for s in sizes] for _ in range(2))
    slices = [draw(len(b)) for b in blocks]
    number = [[float(x) for x in w] for w in (*first, *second, *slices)]
    raw = [matrix(list(permutations(range(n), j)), number[:2], number[2:4], number[4:]) for j in range(top + 1)]
    got = few_card_traces(sizes, cells, first, second, slices, top)
    # the trace on j cards holds the clean trace of i cards C(j, i) times
    assert np.allclose([float(sum(comb(j, i) * got[i] for i in range(j + 1))) for j in range(top + 1)], raw), (got, raw)
    # D is 1/dimension on S_2 and S_1, so 1
    ones = [[0.0] * t + [1.0] for t in (2, 1, 1, 2)]
    a, b = ([[mpq(int(x), 16) for x in rng.integers(1, 17, 3)] + [mpq(0)] for _ in range(2)] for _ in range(2))
    f = lambda w: [[float(x) for x in y] for y in w]  # noqa: E731
    full = matrix(list(permutations(range(n))), f(a), f(b), ones)
    assert all(np.isclose(full, float(whole_trace(sizes, cells, a, b, d))) for d in (True, False))
    print("traces on 0..3 cards and on all orders agree with explicit matrices")


def check():
    check_traces()
    for sizes, cells, top, plans in (
            ((3, 3), ((2, 1), (1, 2)), 3, (((2, 2), (3, 3), (2, 2)), ((3, 2), (4, 3), (2, 3)), ((3, 3),) * 4)),
            ((4, 3), ((2, 2), (2, 1)), 3, (((3, 3), (4, 4), (3, 3)), ((3, 2), (4, 3), (2, 3)), ((3, 3),) * 4)),
            ((4, 4), ((2, 2), (2, 2)), 4, (((3, 3), (5, 5), (3, 3)), ((4, 3), (4, 5), (3, 3)),
                                           ((3, 3), (4, 4), (4, 4), (3, 3))))):
        for plan in plans:
            low, middle, high = certify(sizes, cells, plan, top)
            true = true_square(sizes, cells, plan)
            assert low <= true * (1 + 1e-6) and true <= low + sum(middle) + high
            print(sizes, plan, "degrees 1, 2 %.3e <= true %.3e <= bound %.3e" % (low, true, low + sum(middle) + high))


def main(argv):
    if argv == ["--check"]:
        return check()
    if argv:
        jobs = [(int(argv[0]), tuple(tuple(int(x) for x in (r.split("/") * 2)[:2]) for r in a.split(","))) for a in argv[1:]]
    else:
        from experiments.human_shuffle.full_piles import PLANS
        jobs = [(n, passes) for n in PLANS for passes, _ in PLANS[n]]
    for n, plan in jobs:
        low, middle, high = certify(*{99: NINETY_NINE, 100: HUNDRED}[n], plan)
        print(n, plan, "passes", sum(map(sum, plan)), "| degrees 1, 2: %.1e | 3, 4, ...:" % low,
              *("%.1e" % x for x in middle), "| above %d: %.1e | TV <= %.4e" % (
                  CARDS, high, float(root(low + sum(middle) + high) / 2) * (1 + 1e-12)), flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
