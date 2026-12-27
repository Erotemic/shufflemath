#!/usr/bin/env python3
"""Certificate by degree for two full piles that exchange half their cards on every route.

    python3 two_full_piles.py                        # verify the stored bounds (several minutes)
    python3 two_full_piles.py 100 7,10,7 7,8,8,7/6   # passes per pile (first/second), by phase
    python3 two_full_piles.py --check                # against the full law of decks of 6 to 8 cards

Proof: docs/planning/proof-strategies/2026-12-26-two-full-piles.md.  Every number is an upper bound: fractions,
or floating point with a proved bound for its error (section "Rounding" of the note).
Needs numpy, gmpy2 and g++.
"""
import subprocess
import sys
import tempfile
from decimal import Decimal, ROUND_CEILING, ROUND_HALF_EVEN, localcontext
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, exp, factorial, inf, isqrt, prod
from pathlib import Path

import numpy as np
from gmpy2 import mpq

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "dev/human_shuffle_planner")]
from degree_norms import chi, dims, two_row_square  # noqa: E402
from experiments.human_shuffle.actions import flat_deck, route_layout  # noqa: E402
from experiments.human_shuffle.full_piles import PLANS, full_pile_deal  # noqa: E402
from experiments.human_shuffle.plancherel import log_min_dims  # noqa: E402
from experiments.human_shuffle.probability import position_counts  # noqa: E402
from few_card_distance import pairs, powers  # noqa: E402

CARDS = 9               # degrees up to here one by one, the rest together
PACKETS = 7             # also separate the 16 patterns of active packets through this degree
SOLVED = 14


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
def weights(s, bound, top, *, subsets=False):
    """Majorize the given degrees by frozen averages. On subsets only the first shape (s-k,k) occurs."""
    nu, w = [mpq(x) * (1 + mpq(1, 10 ** 15)) for x in bound], [mpq(0)] * (top + 1)
    for k in range(min(top, len(bound) - 1), -1, -1):
        rows = frozen(s, k, top)
        if subsets:
            assert 2 * k <= s
            rows = rows[:1]
        w[k] = max((nu[k] - sum(w[j] * v[j] for j in range(k + 1, top + 1))) / v[k] for v in rows)
        w[k] = mpq(text(w[k]))
        assert all(sum(x * y for x, y in zip(w, v)) >= bound[k] for v in rows)
    return w


def packet_square(s, r, c, last):
    """Squared norm on the unit contrast of the top c places, for A (first end) or A* (last)."""
    counts = position_counts(s, r)  # output by input, i.e. A* in our convention
    rows = counts if last else zip(*counts)
    total = 2 ** (r * s)
    return mpq(sum((s * sum(row[:c]) - c * total) ** 2 for row in rows), s * c * (s - c) * total ** 2)


@lru_cache(None)
def packet_weights(s, r, c, top, end=False, last=False):
    """Pile majorant on vectors invariant under permutations within each of its two packets."""
    bound = list((squares(s, r) if end else norms(s, r))[:min(c, s - c, top) + 1])
    if end and len(bound) > 1:
        bound[1] = packet_square(s, r, c, last)
    for k in range(2, len(bound)):
        square = mpq(two_row_square(s, r, k))
        bound[k] = min(bound[k], square if end else root(square))
    return weights(s, tuple(bound), top, subsets=True)


@lru_cache(None)
def all_weights(s, bound):
    """The same for every degree: solved up to degree SOLVED, and above it bound * C(s, k), which is not negative."""
    low = min(SOLVED, s - 1)
    w = [mpq(x) * comb(s, k) for k, x in enumerate(bound)]
    for k in range(low, -1, -1):
        w[k] = max((mpq(bound[k]) - sum(w[j] * v[j] for j in range(k + 1, s))) / v[k] for v in frozen(s, k, s - 1))
    return w


# --- one route --------------------------------------------------------------------------------
def text(x, digits=45, rounding=ROUND_HALF_EVEN):
    """Convert a rational for the trace program or report, without changing the caller's precision."""
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = digits, rounding
        return str(Decimal(int(x.numerator)) / Decimal(int(x.denominator)))


def few_card_traces(sizes, cells, first, second, slices, top):
    """Upper bounds for clean traces of M_0 D T M_1 T on 0..top cards."""
    args = [program(), *map(str, (top, top, *sizes, *cells[0], *cells[1]))]
    for w in (*first, *second, *slices):
        args += map(text, w)
    out = [mpq(x) for x in subprocess.run(args, capture_output=True, text=True, check=True).stdout.split()]
    return [value + error for value, error in zip(out[::2], out[1::2])]


@lru_cache(None)
def packet_traces(sizes, cells, p, q, end, top, *, last, separate):
    """Bound the squared HS norm at either end, or the squared operator norm in the middle."""
    first = [weights(s, squares(s, r) if end else norms(s, r), top) for s, r in zip(sizes, p)]
    second = [weights(s, norms(s, r), top) for s, r in zip(sizes, q)]
    slices = [weights(t, tuple(mpq(1, x) for x in least(t)), top) for row in cells for t in row]
    if not separate:
        return few_card_traces(sizes, cells, first, second, slices, top)

    left = [packet_weights(s, r, row[0], top, end, last) for s, r, row in zip(sizes, p, cells)]
    right = [packet_weights(s, r, col[0], top) for s, r, col in zip(sizes, q, zip(*cells))]
    # On a nontrivial packet type use D - F_0, on the trivial type F_0.
    # D - F_0 is still positive since D majorizes 1 on constants.
    uniform = [mpq(1)] + [mpq(0)] * top
    active = [[w[0] - 1, *w[1:]] for w in slices]
    assert all(mpq(text(w[0])) == w[0] for w in active)
    blocks = []
    for mask in product((False, True), repeat=4):
        rows = [first[i] if any(mask[2 * i:2 * i + 2]) else left[i] for i in range(2)]
        cols = [second[j] if any(mask[j::2]) else right[j] for j in range(2)]
        packets = [w if on else uniform for on, w in zip(mask, active)]
        blocks.append(few_card_traces(sizes, cells, rows, cols, packets, top))
    # HS squares add. A middle route intertwines Y with its conjugate,
    # so different packet types have orthogonal images.
    aggregate = sum if end else max
    return [aggregate(values) for values in zip(*blocks)]


def clean(sizes, cells, p, q, end, top, last=False):
    """Separate packet types in the first few degrees, using one trace for all types higher up."""
    small = min(top, PACKETS)
    split = packet_traces(sizes, cells, p, q, end, small, last=last, separate=True)
    if small == top:
        return split
    full = packet_traces(sizes, cells, p, q, end, top, last=False, separate=False)
    return [min(x, y) for x, y in zip(split, full)] + full[small + 1:]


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
    ix = pairs(n)
    source = np.array(flat_deck(route_layout((tuple(range(s1)), tuple(range(s1, n))), cells)))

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
    if (len(sizes) != 2 or min(sizes) < 3 or max(sizes) > 50 or
            not 3 <= top <= min(CARDS, sum(sizes) // 2)):
        raise ValueError("need two piles of 3..50 cards and a degree cutoff of 3..min(9, N//2)")
    if (tuple(map(sum, cells)) != sizes or tuple(zip(*cells)) != cells or
            any(x <= 0 for row in cells for x in row)):
        raise ValueError("need a positive symmetric table with the given pile sizes")
    if len(plan) < 3 or any(len(p) != 2 or not 0 <= min(p) <= max(p) <= 13 for p in plan):
        raise ValueError("need at least three phases of 0..13 passes per pile")
    last = len(plan) - 1
    routes = [clean(sizes, cells, plan[0], plan[1], True, top)]
    routes += [clean(sizes, cells, plan[i], plan[i + 1], False, top) for i in range(1, last - 1)]
    routes += [clean(sizes, cells, plan[last], plan[last - 1], True, top, last=True)]
    n = sum(sizes)
    return few(sizes, cells, plan), [comb(n, j) * prod(q[j] for q in routes) for j in range(3, top + 1)], rest(
        sizes, cells, plan, top)


def exact_shares(sizes, cells, plan):
    """Small-deck oracle. Return degrees 1+2, degree 3 and total mean square from integer counts of all orders."""
    (s1, s2), n = sizes, sum(sizes)
    decks = np.array(list(permutations(range(n))))
    code = n ** np.arange(n)
    order = np.argsort(decks @ code)
    keys = (decks @ code)[order]

    def index(d):
        return order[np.searchsorted(keys, d @ code)]
    # Independent of route_layout: swap the middle two packets, of equal size.
    top, cross = cells[0]
    goes = np.r_[0:top, s1:s1 + cross, top:s1, s1 + cross:n]
    law = np.zeros(len(decks), dtype=object)
    total = 1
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
                new[index(place[decks])] += law * comb(2 ** r + s - 1 - down, s)
            law = new
            total *= 2 ** (r * s)
    assert sum(law) == total

    def kernels_squared(k):
        # An ordered tuple, a subset and an oriented subset. For each input
        # subset the k! input orders have rows of the same squared length.
        ordered = subsets = alternating = 0
        for cards in combinations(range(n), k):
            out = decks[:, cards]
            inversions = sum((out[:, i] > out[:, j]).astype(int) for i, j in combinations(range(k), 2))
            ordered_row, subset_row, signed_row = np.zeros((3, n ** k), dtype=object)
            np.add.at(ordered_row, out @ code[:k], law)
            ids = np.sort(out, axis=1) @ code[:k]
            np.add.at(subset_row, ids, law)
            np.add.at(signed_row, ids, law * (-1) ** inversions)
            ordered += factorial(k) * (ordered_row @ ordered_row)
            subsets += subset_row @ subset_row
            alternating += signed_row @ signed_row
        return ordered, subsets, alternating

    den = total ** 2
    one = kernels_squared(1)[0] - den
    _, pairs_free, pairs_signed = kernels_squared(2)
    free, signed = pairs_free - den - one, pairs_signed - one
    low = (n - 1) * one + dimension((n - 2, 2)) * free + dimension((n - 2, 1, 1)) * signed
    ordered, triples_free, triples_signed = kernels_squared(3)
    # The three degree-3 shapes occur 1, 2, 1 times on ordered triples.
    clean3 = ordered - den - 3 * (one + free + signed)
    row, column = triples_free - pairs_free, triples_signed - signed
    mixed, rem = divmod(clean3 - row - column, 2)
    assert not rem and min(row, column, mixed) >= 0
    triples = sum(dimension((n - 3, *mu)) * hs for mu, hs in (
        ((3,), row), ((2, 1), mixed), ((1, 1, 1), column)))
    return mpq(low, den), mpq(triples, den), mpq(len(law) * (law @ law), den) - 1


def check_traces():
    """Traces on a few cards and on all orders of six cards, from explicit matrices."""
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
    # On an uneven split the two orientations of the one-card kernel matter.
    one = kernels(7)[2][0]
    contrast = 7 * (np.arange(7) < 3) - 3
    for last, matrix in ((False, one), (True, one.T)):
        v = matrix @ contrast
        assert np.isclose(float(packet_square(7, 2, 3, last)), (v @ v) / (contrast @ contrast))
    assert packet_square(7, 2, 3, False) != packet_square(7, 2, 3, True)
    for sizes, cells, top, plans in (
            ((3, 3), ((2, 1), (1, 2)), 3, (((2, 2), (3, 3), (2, 2)), ((3, 2), (4, 3), (2, 3)), ((3, 3),) * 4)),
            ((4, 3), ((2, 2), (2, 1)), 3, (((3, 3), (4, 4), (3, 3)), ((3, 2), (4, 3), (2, 3)), ((3, 3),) * 4)),
            ((4, 4), ((2, 2), (2, 2)), 4, (((3, 3), (5, 5), (3, 3)), ((4, 3), (4, 5), (3, 3)),
                                           ((3, 3), (4, 4), (4, 4), (3, 3))))):
        for plan in plans:
            low, middle, high = certify(sizes, cells, plan, top)
            first, triples, true = exact_shares(sizes, cells, plan)
            assert first <= low <= first * (1 + 1e-6)
            assert triples <= middle[0] and true - first - triples <= sum(middle[1:]) + high
            print(sizes, plan, "degree 3 %.3e <= %.3e | total %.3e <= %.3e" % (
                triples, middle[0], true, low + sum(middle) + high))


def upper_decimal(x, digits=5):
    """Report an upper endpoint even when rounding it for display."""
    return text(x, digits, ROUND_CEILING)


def main(argv):
    if argv == ["--check"]:
        return check()
    if argv:
        def phase(r):
            passes = tuple(map(int, r.split("/")))
            return passes * 2 if len(passes) == 1 else passes
        if len(argv) == 1:
            raise SystemExit("give a deck size and one or more plans, e.g. 100 7,8,8,7/6")
        jobs = [(int(argv[0]), tuple(map(phase, a.split(","))), None) for a in argv[1:]]
    else:
        jobs = [(n, passes, limit) for n in PLANS for passes, limit in PLANS[n]]
    for n, plan, limit in jobs:
        low, middle, high = certify(*full_pile_deal(n), plan)
        tv = root(low + sum(middle) + high) / 2
        print(n, plan, "passes", sum(map(sum, plan)), "| degrees 1, 2:", upper_decimal(low, 3),
              "| 3, 4, ...:", *(upper_decimal(x, 3) for x in middle), "| above", CARDS, upper_decimal(high, 3),
              "| TV <=", upper_decimal(tv), flush=True)
        if limit is not None and tv > mpq(limit):
            raise ArithmeticError(f"stored bound {limit} failed for N={n}, {plan}")


if __name__ == "__main__":
    main(sys.argv[1:])
