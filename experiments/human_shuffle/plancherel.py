"""Ideal-chain bound for a word of fixed routes, from traces on S_N representations.

Chain: make every pile uniform, deal by a fixed table, repeat, make every pile
uniform.  A word such as "F5FF" says which table each route uses: F, the full
table; a digit g, a cheap swap inside groups of g piles; or a letter, the swap across
those groups (b for g = 2, c for 3, ...), so that 4d deals in two steps.  Every round commutes
with relabelling cards, so with A_lam the matrix of one round on S^lam,

    chi2(word) = sum_{lam != (N)} d_lam ||product of the A_lam||_HS^2

for every start deck.  Write k = N - lam_1, H_lam = ||A_lam||_HS^2 for F, and R for
the number of F's; single swaps are contractions.  Four facts bound the sum:

* degrees 1 and 2 are the one- and two-card chains of the word itself, so their
  terms are exact;
* degrees 3 to 5, tables with at most two classes: at most C(N,k) times the product
  over the blocks F^r of the word of the exact h_k of F^r (``class_traces``);
* degree k: sum d_lam H_lam <= C(N,k) h_k with h_k <= (T_J - 1) / paths(N,J,k) for
  any J >= k, T_J the trace of F on J marked cards;
* all degrees: sum d_lam H_lam = T_N, so H_lam <= T_N / d_lam.

* a split pair such as 4d counts as one more factor with its own T_J
  (``split_trace_upper``).

Hence degree k contributes, for F's only, at most C(N,k) h_k min(h_k, T_N/d_k)^(R-1), and all
degrees above K at most T_N (T_N/D_K)^(R-1), where d_k and D_K are least
dimensions.  Derivation: docs/planning/proof-strategies/
2026-12-22-plancherel-routing-certificate.md, 2026-12-24-sharper-chain.md and
2026-12-24-swap-routes.md, 2026-12-24-split-routes.md.  Status: paper proof + Python, not Lean.  Traces are exact
rationals rounded up; the sums use double-precision logarithms, whose error is proved to be below ``PAD``.
"""
from __future__ import annotations

from fractions import Fraction as F
import re
from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, exp, expm1, factorial, inf, isqrt, lcm, lgamma, log, log1p, perm, prod
from operator import add, mul

from .routing import balanced_overlap, balanced_sizes_p
from ..literature_model_checks import single_tv

BITS = 400
ONE = 1 << BITS
CLASS_DEGREES = 5
# Rounding.  A logarithm here is a sum of a few hundred lgamma and log values below 6000 for N <= 1000 (``log_min_dims``: at most
# N levels of recursion, ten terms each), and lgamma and log are good to a few units in the last place: the error is below
# 1000 * 10 * 6000 * 2^-50 < 1e-7.
PAD = 1e-6          # relative, on sums of exponentials of such logarithms
LOG_PAD = 1e-6      # on the logarithms of traces: those errors, and those of ``_block_poly``


def up(x: F) -> int:
    """Smallest multiple of 2^-BITS that is >= x, as an integer."""
    return -((-x.numerator << BITS) // x.denominator)


def mul_up(a, b, deg):
    out = [0] * (min(deg, len(a) + len(b) - 2) + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:len(out) - i]):
                out[i + j] += x * y
    return [-((-v) >> BITS) for v in out]


def _row_poly(row, n, scale):
    """sum_r (scale z)^r [sum_{|a|=r} prod_j C(m_j,a_j)^2 a_j!] / ((n)_r)^2."""
    poly = [1]
    for m in row:
        w = [comb(m, a) ** 2 * factorial(a) for a in range(m + 1)]
        new = [0] * (len(poly) + m)
        for i, x in enumerate(poly):
            for a, y in enumerate(w):
                new[i + a] += x * y
        poly = new
    return [up(F(v * scale ** r * factorial(n - r) ** 2, factorial(n) ** 2))
            for r, v in enumerate(poly)]


def trace_upper(sizes, table, jmax):
    """[T_0..T_jmax] upper bounds (F), by Cauchy-Schwarz over rows/columns.

    T_j / j! is a polynomial coefficient of size about 1/j!; scaling the variable
    by N/e keeps all of them above 1, so fixed-point rounding costs nothing.
    """
    scale = max(1, sum(sizes) * 100 // 272)
    def side(rows):
        acc, cache = [ONE], {}
        for row, n in zip(rows, sizes):
            key = (tuple(sorted(row)), n)
            if key not in cache:
                cache[key] = _row_poly(row, n, scale)
            acc = mul_up(acc, cache[key], jmax)
        return acc
    a, b = side(table), side(tuple(zip(*table)))
    out = []
    for j in range(jmax + 1):
        x = a[j] if a[j] == b[j] else isqrt(a[j] * b[j]) + 1
        out.append(F(factorial(j) * x, ONE * scale ** j))
    return out


def _steps(row, z=1):
    """[sum over |a| = r of prod (m_j)_{a_j}^2 / a_j! z^r]_r for one line of a table."""
    poly = [1]
    for m in filter(None, row):
        new = [0] * (len(poly) + m)
        for i, x in enumerate(poly):
            for a in range(m + 1):
                new[i + a] += x * (comb(m, a) ** 2 * factorial(a) * z ** a)
        poly = new
    return poly


@lru_cache(maxsize=None)
def exponentials(n, size):
    """[(c, t)] with sum c t^r >= f(r) = (size^r / (n)_r)^2 for r = 0..n, within 20% for n > 2.

    1/(n)_r is a mixture of exponentials, (n-r)! being a Gamma integral.  Nodes evenly
    spaced in the root of the Gamma variable fit well; Richardson-Lucy steps give the
    weights, and a last scaling makes the sum an upper bound whatever the fit.
    """
    f = [float(F(size ** r, perm(n, r)) ** 2) for r in range(n + 1)]
    top, low = n ** 0.5, min(0.9, 0.7 * n ** 0.5)
    L = max(2, round((top - low) / 0.7) + 1)
    nodes = [(size / (top - (top - low) * i / (L - 1)) ** 2) ** 2 for i in range(L)]
    K = [[t ** r / x for t in nodes] for r, x in enumerate(f)]
    mass = [sum(col) for col in zip(*K)]
    c = [1 / (L * max(col)) for col in zip(*K)]
    for _ in range(1000):
        inv = [1 / sum(map(mul, row, c)) for row in K]
        c = [x * sum(map(mul, col, inv)) / m for x, col, m in zip(c, zip(*K), mass)]
    least = min(sum(map(mul, row, c)) for row in K) * (1 - 1e-12)
    return [(x / least, t) for x, t in zip(c, nodes)]


def _convolve(a, b):
    out = [0.0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def _grid_blocks(first):
    """[(rows, columns)] of the full blocks of a table, or None if a block has over 5 rows."""
    blocks, seen = [], set()
    for row in first:
        cols = tuple(j for j, m in enumerate(row) if m)
        if cols not in seen:
            seen.add(cols)
            rows = tuple(i for i, r in enumerate(first) if any(r[j] for j in cols))
            if len(rows) > 5 or any(not first[i][j] for i in rows for j in cols):
                return None
            blocks.append((rows, cols))
    return blocks


def _block_poly(shapes, first, middle, size, z):
    """Generating polynomial of one block: rows weighted by f of ``exponentials``,
    columns exactly by ``middle``; each card carries z.  In doubles, and nothing is negative:
    fewer than 10^6 roundings lie behind each term, so the relative error is below 10^6 * 2^-52 < 1e-9.  A
    product that underflows loses at most 2^-1074, and what follows multiplies it by at most
    ``growth``; the assertion keeps 10^12 such losses below 1e-10 of every coefficient."""
    p = len(shapes)
    alike = defaultdict(list)
    for i, key in enumerate(zip(shapes, first)):
        alike[key].append(i)

    growth = 0.0                                # logarithm

    @lru_cache(maxsize=None)
    def column(j, nodes):
        poly, grow = [1.0], log(max(1.0, *middle[j]))
        for row, (c, t) in zip(first, nodes):   # c can be 1e-140: spread it over the columns
            factor = [c ** (1 / len(middle)) * x for x in _steps((row[j],), t * z)]
            poly, grow = _convolve(poly, factor), grow + log(max(1.0, sum(factor)))
        return [x * y for x, y in zip(poly, middle[j])], grow

    total = [0.0] * (sum(shapes) + 1)
    for picks in product(*(combinations_with_replacement(exponentials(n, size), len(rows))
                           for (n, _), rows in alike.items())):
        weight, nodes = 1.0, [None] * p
        for rows, pick in zip(alike.values(), picks):
            weight *= factorial(len(rows)) / prod(factorial(pick.count(x)) for x in set(pick))
            for i, node in zip(rows, pick):
                nodes[i] = node
        poly, grow = [weight], log(weight)
        for j in range(len(middle)):
            factor, more = column(j, tuple(nodes))
            poly, grow = _convolve(poly, factor), grow + more
        growth = max(growth, grow)
        total = list(map(add, total, poly))
    assert max(total) < 1e300 and growth < log(min(total)) + 1074 * log(2) - log(1e22), "out of range for doubles"
    return total


@lru_cache(maxsize=None)
def split_trace_upper(sizes, first, second):
    """[log T_0..T_N] upper bounds for the two-step deal E first E second E.

    Needs that a card's first and last pile determine its middle pile, as on a grid of
    piles with one step inside the columns and one inside the rows.  Then P(x -> y) is
    a single product and

        T_J = sum over paths of J cards of (cells of both steps)^2 / (S M^2 L),

    S, M, L the falling factorials of the pile counts at the start, middle and end.
    Cauchy-Schwarz separates S from L.  In what is left the second step only sees how
    many cards M each middle pile has, and 1/S^2 is separated from 1/M^2 in two ways:
    by Cauchy-Schwarz again, good for few cards, or by ``exponentials`` for many.
    """
    n, size = sum(sizes), max(sizes)

    def logs(polys, z):                 # of the coefficients of their product, scale z
        acc, cache = [ONE], {}
        for p in map(tuple, polys):
            if p not in cache:
                cache[p] = [up(x * F(z) ** r) for r, x in enumerate(p)]
            acc = mul_up(acc, cache[p], n)
        return [log(x) - BITS * log(2) - J * flog(F(z)) for J, x in enumerate(acc)]

    def side(first, second):            # paths weighted by cells^2 / (S^2 M^2)
        middle = [[F(factorial(r) * x, perm(s, r) ** 2) for r, x in enumerate(_steps(row))]
                  for s, row in zip(sizes, second)]
        q = max(m[1] for m in middle)
        middle = [[x / q ** r for r, x in enumerate(m)] for m in middle]
        rows = [[x * F(size ** (2 * r), perm(s, r) ** 2) ** 2 for r, x in enumerate(_steps(row))]
                for s, row in zip(sizes, first)]
        cols = [[x * m[r] ** 2 for r, x in enumerate(_steps(col))]
                for m, col in zip(middle, zip(*first))]
        parts = []
        for polys in (rows, cols):      # a scale that keeps the product near 1 throughout
            end = sum(flog(p[-1]) for p in polys) + lgamma(n + 1)
            parts.append(logs(polys, F(exp(-end / n)).limit_denominator(10 ** 9)
                              * F(100 * n, 272)))
        out = [(a + b) / 2 for a, b in zip(*parts)]
        blocks = _grid_blocks(first)
        if blocks:
            # log of the last coefficient, that of a deal of all cards; 0 at scale z
            end = (2 * sum(s * log(size) - lgamma(s + 1) for s in sizes)
                   + sum(lgamma(m + 1) for row in first for m in row)
                   + sum(flog(m[-1]) for m in middle))
            z, cache, polys = exp(-end / n), {}, []
            for rows, cols in blocks:
                key = (tuple(sizes[i] for i in rows),
                       tuple(tuple(first[i][j] for j in cols) for i in rows),
                       tuple(tuple(map(float, middle[j])) for j in cols))
                if key not in cache:
                    cache[key] = [F(x) for x in _block_poly(*key, size, z)]
                polys.append(cache[key])
            out = [min(x, y - J * log(z)) for J, (x, y) in
                   enumerate(zip(out, logs(polys, 1)))]
        unit = flog(q / size ** 2)
        return [x + J * unit + LOG_PAD for J, x in enumerate(out)]

    ends = side(tuple(zip(*second)), tuple(zip(*first)))
    return [(a + b) / 2 + lgamma(J + 1)
            for J, (a, b) in enumerate(zip(side(first, second), ends))]


def h1_exact(sizes, table):
    """T_1 - 1; zero iff one card's next pile is exactly proportional."""
    return sum(F(m * m, sizes[i] * sizes[j]) for i, row in enumerate(table)
               for j, m in enumerate(row)) - 1


def h2_exact(sizes, table):
    """T_2 - 2 T_1 + 1 over the labelled two-card chain."""
    p = len(sizes)
    cells = [(i, j, table[i][j]) for i in range(p) for j in range(p)]
    pair = [F(1, n * (n - 1)) if n > 1 else F(0) for n in sizes]  # one card is no pair
    tot = sum(F(m * m, sizes[i] * sizes[j]) for i, j, m in cells)
    rowsum = [sum(F(table[i][j] ** 2, sizes[j]) for j in range(p)) for i in range(p)]
    colsum = [sum(F(table[i][j] ** 2, sizes[i]) for i in range(p)) for j in range(p)]
    # start from the "all different" product formula, then correct shared lines
    t2 = tot * tot
    for i in range(p):                              # same row, any columns
        t2 += rowsum[i] ** 2 * (pair[i] - F(1, sizes[i] ** 2))
    for j in range(p):                              # same column, any rows
        t2 += colsum[j] ** 2 * (pair[j] - F(1, sizes[j] ** 2))
    for i, j, m in cells:                           # same cell: exact weight
        ni, nj = sizes[i], sizes[j]
        used = F(m ** 4) * (F(1, ni ** 2 * nj ** 2)
                            + F(1, nj ** 2) * (pair[i] - F(1, ni ** 2))
                            + F(1, ni ** 2) * (pair[j] - F(1, nj ** 2)))
        t2 += (m * (m - 1)) ** 2 * pair[i] * pair[j] - used
    return t2 - 2 * (1 + h1_exact(sizes, table)) + 1


def _partitions(n, largest=None):
    if n == 0:
        yield ()
    for a in range(min(n, largest or n), 0, -1):
        for rest in _partitions(n - a, a):
            yield (a,) + rest


def _aut(rho):
    out = 1
    for a in set(rho):
        out *= factorial(rho.count(a))
    return out


def h_exact(p, u, v, kmax):
    """Exact h_0..h_kmax for equal piles of p(u+v)/2 cards and a two-class table.

    Rows and columns split into two halves with signs x, y = +-1; the cell is u if
    x = y and v if not (u = v: constant table, any p).  With
    log sum_a C(m,a)^2 a! t^a = sum_n c_n(m) t^n the table sum is the exponential of

        sum_n  c+_n p_n(x) p_n(y) + c-_n q_n(x) q_n(y),   c+- = (c(u) +- c(v)) / 2,

    p_n plain and q_n signed power sums.  So T_j / j! is a sum over pairs of
    partitions (rho, sigma) of j of prod(c^mult / mult!) L(p_rho q_sigma)^2, where L
    sends t^r to 1/(s)_r in each pile.  Then invert T_j = sum C(j,k) h_k.
    """
    s = p * (u + v) // 2

    def log_coefficients(m):
        w = [F(comb(m, a) ** 2 * factorial(a)) for a in range(kmax + 1)]
        c = [F(0)]
        for n in range(1, kmax + 1):
            c.append((n * w[n] - sum(j * c[j] * w[n - j] for j in range(1, n))) / n)
        return c

    cu, cv = log_coefficients(u), log_coefficients(v)
    plus = [(a + b) / 2 for a, b in zip(cu, cv)]
    minus = [(a - b) / 2 for a, b in zip(cu, cv)]

    def pile(sign):
        out = [{} for _ in range(kmax + 1)]
        for n in range(min(s, kmax) + 1):
            for i in range(n + 1 if u != v else 1):
                for rho in _partitions(n - i):
                    for sig in _partitions(i):
                        out[n][rho, sig] = F(
                            sign ** len(sig) * factorial(s - n),
                            factorial(s) * _aut(rho) * _aut(sig))
        return out

    def mul(x, y):
        out = [{} for _ in range(kmax + 1)]
        for i, xi in enumerate(x):
            for j in range(kmax + 1 - i):
                for (a, b), f in xi.items():
                    for (c, d_), g in y[j].items():
                        key = (tuple(sorted(a + c, reverse=True)),
                               tuple(sorted(b + d_, reverse=True)))
                        out[i + j][key] = out[i + j].get(key, 0) + f * g
        return out

    def power(base, e):
        acc = None
        while e:
            if e & 1:
                acc = base if acc is None else mul(acc, base)
            e >>= 1
            if e:
                base = mul(base, base)
        return acc

    acc = (power(pile(1), p) if u == v
           else mul(power(pile(1), p // 2), power(pile(-1), p // 2)))
    t = []
    for n in range(kmax + 1):
        tot = F(0)
        for (rho, sig), f in acc[n].items():
            z = F(_aut(rho) * _aut(sig)) * f * f
            for a in rho:
                z *= plus[a]
            for a in sig:
                z *= minus[a]
            tot += z
        t.append(tot * factorial(n))
    return [sum((-1) ** (k - j) * comb(k, j) * t[j] for j in range(k + 1))
            for k in range(kmax + 1)]


def _set_partitions(k):
    if k == 0:
        yield ()
        return
    for sp in _set_partitions(k - 1):
        for b in range(max(sp, default=-1) + 2):
            yield sp + (b,)


def _falling(count, types):
    """Ways to give the blocks distinct piles, ``count[t]`` piles of type t."""
    return prod(perm(count[t], types.count(t)) for t in set(types))


@lru_cache(maxsize=None)
def class_traces(u, v, joint, k, R_max):
    """[trace of F^R on k marked cards for R = 1..R_max], exact.

    Equal piles; the cell is u if its row and column have the same class and v if
    not.  joint[x][y] counts the piles whose row has class x and column class y (one
    class if u = v).  A deal then depends only on which marked
    cards share a pile and on the pile classes, so the chain lives on
    patterns (set partition of the cards, class of each block).
    """
    q, p = len(joint), sum(map(sum, joint))
    s = p * (u + v) // 2
    rows = [sum(row) for row in joint]
    cols = [sum(col) for col in zip(*joint)]
    pairs = {(y, x): joint[x][y] for x in range(q) for y in range(q)}
    cell = [[u, v], [v, u]]
    pats = [(sp, t) for sp in _set_partitions(k)
            if max(map(sp.count, sp)) <= s
            for t in product(range(q), repeat=max(sp) + 1)]
    weight = {sp: prod(perm(s, sp.count(b)) for b in range(max(sp) + 1))
              for sp, _ in pats}

    def deal(x, y):                     # weight[x] * P(x -> y)
        cards = list(zip(x[0], y[0]))
        return prod(perm(cell[x[1][a]][y[1][b]], cards.count((a, b)))
                    for a, b in set(cards))

    kernel = {x: [deal(x, y) for y in pats] for x in pats}
    both = {x: [(y, _falling(pairs, tuple(zip(x[1], y[1]))))
                for y in pats if y[0] == x[0]] for x in pats}
    # starts up to relabelling the cards
    starts = defaultdict(list)
    for x in pats:
        starts[tuple(sorted((x[0].count(b), t) for b, t in enumerate(x[1])))].append(x)
    laws = [(len(xs) * _falling(rows, xs[0][1]), xs[0], kernel[xs[0]])
            for xs in starts.values()]
    ends = [_falling(cols, t) for _, t in pats]
    # laws carry the denominator weight[start] * unit^(R-1)
    unit, out = lcm(*weight.values()), []
    for R in range(1, R_max + 1):
        if R > 1:
            new = []
            for c, x, law in laws:
                middle = defaultdict(int)
                for y, f in zip(pats, law):
                    for z, ways in both[y]:
                        middle[z] += f * ways * (unit // weight[y[0]])
                acc = [0] * len(pats)
                for z, f in middle.items():
                    if f:
                        acc = [a + f * b for a, b in zip(acc, kernel[z])]
                new.append((c, x, acc))
            laws = new
        out.append(sum(
            F(c * sum(e * f * f * (unit // weight[y[0]])
                      for e, f, y in zip(ends, law, pats)), weight[x[0]])
            for c, x, law in laws) / unit ** (2 * R - 1))
    return out


def full_table(sizes):
    """Table of an F route: as even as possible, and two-class if one exists.

    Row classes are halves and column classes alternate, so the next route sees
    every column class evenly and two routes make one card exactly uniform.
    """
    p, m = len(sizes), divmod(2 * sizes[0], len(sizes))
    if len(set(sizes)) == 1 and p % 4 == 0 and m[1] == 0 and m[0] % 2:
        low = m[0] // 2
        return tuple(tuple(low + ((i < p // 2) == (j % 2 == 0)) for j in range(p))
                     for i in range(p))
    return tuple(map(tuple, balanced_overlap(sizes)))


def two_classes(table):
    """(u, v, joint) as in ``class_traces`` if ``h_exact`` applies, else None."""
    p, cells = len(table), sorted({m for row in table for m in row})
    if len(cells) == 1:
        return (*cells * 2, ((p,),))
    if len(cells) != 2 or p % 2:
        return None
    first = table[0]
    row = [r != first for r in table]
    col = [m != cells[0] for m in first]
    if sum(row) != p // 2 or sum(col) != p // 2 or any(
            m != cells[row[i] != col[j]] for i, r in enumerate(table) for j, m in enumerate(r)):
        return None
    return (*cells, tuple(tuple(sum((a, b) == (x, y) for a, b in zip(row, col))
                                for y in (0, 1)) for x in (0, 1)))


def flog(x) -> float:
    if x < 0:
        raise ArithmeticError("a sum of squares came out negative")
    return log(x.numerator) - log(x.denominator) if x else -inf


def log_choose(n, k):
    return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)


def log_paths(n, J, k):
    """log of a lower bound on (multiplicity of S^lam on J marked cards) / f^mu.

    The multiplicity counts the standard fillings of lam/(n-J).  Interleave a
    standard filling of mu with the J-k cells added to row 1.  It is legal if mu's
    first row never overtakes row 1, and that is hardest when mu fills its first
    row, of length at most b = min(k, n-k), first.  The reflection principle counts
    the interleavings that survive this:

        C(J-k+b, b) - C(J-k+b, b-(n-J)-1),    which is C(J,k) for J <= n-k.
    """
    b = min(k, n - k)
    m, bad = J - k + b, b - (n - J) - 1
    top = log_choose(m, b)
    if bad < 0:
        return top
    lost = log_choose(m, bad) - top
    return top + log1p(-exp(lost)) if lost < -1e-3 else -inf


@lru_cache(maxsize=None)
def log_min_dims(n, p):
    """[log of a lower bound on dim S^lam over lam_1 = n - k, <= p rows]_k.

    Removing the first row, of length a, leaves mu |- k with column lengths
    mu'_j, and by the hook formula

        f^lam = C(n,k) f^mu prod_{j<=a} c_j / (c_j + mu'_j),  c_j = a - j + 1.

    All of mu lies in the first w = min(a,k) columns.  The log of the product is
    convex in mu', its gradient at the constant point mu'_j = t = k/w decreases in
    j, and mu'_j is nonincreasing, so by Chebyshev's sum inequality the constant
    point is the minimum: prod_{j<=w} c_j / (c_j + t), exact for two rows.
    Recurse on mu, whose first row has length between k/(p-1) and a.  Entries are
    inf if no such lam exists.
    """
    def first_row(m, a):
        k = m - a
        if k == 0:
            return 0.0
        w = min(a, k)
        t = k / w
        return (log_choose(m, k) + lgamma(a + 1) - lgamma(a - w + 1)
                + lgamma(a - w + 1 + t) - lgamma(a + 1 + t) + least[k][w])

    least = [[0.0]]                 # least[m][a]: over mu |- m with mu_1 <= a
    for m in range(1, n):
        row, low = [inf] * (m + 1), -(-m // max(1, p - 1))
        for a in range(low, m + 1):
            row[a] = min(row[a - 1], max(0.0, first_row(m, a)))
        least.append(row)
    return [first_row(n, n - k) if p * (n - k) >= n else inf for k in range(n)]


class _Marked:
    """Exact traces of words on one or two marked cards.

    ``w`` counts placements by pile (a single column for one card), and
    ``step(v, table)`` deals.  Laws carry the common denominator lcm^(2R+1).
    """

    def __init__(self, w, step, tables):
        self.w, self.step, self.tables = w, step, tables
        cells = [(i, j) for i, row in enumerate(w) for j, x in enumerate(row) if x]
        self.lcm = lcm(*(w[i][j] for i, j in cells))
        self.scale = [[self.lcm // x if x else 0 for x in row] for row in w]
        one = len(w[0]) == 1
        self.states = {"": [
            (w[a][b] * (1 if one else 1 + (a != b)),
             [[int((i, j) == (a, b)) for j in range(len(row))]
              for i, row in enumerate(w)])
            for a, b in cells if one or a <= b]}

    def _law(self, word):
        if word not in self.states:
            table = self.tables[word[-1]]
            self.states[word] = [
                (c, self.step([[a * b for a, b in zip(r, q)]
                               for r, q in zip(v, self.scale)], table))
                for c, v in self._law(word[:-1])]
        return self.states[word]

    def trace(self, word) -> F:
        """sum_x sum_y w_x P(x,y)^2 / w_y, w the number of placements."""
        total = sum(c * sum(a * a * b for r, q in zip(v, self.scale)
                            for a, b in zip(r, q)) for c, v in self._law(word))
        return F(total, self.lcm ** (2 * len(word) + 1))


def _deal_one(v, table):
    return [[sum(a[0] * b for a, b in zip(v, col))] for col in zip(*table)]


def _deal_two(v, table):            # m^T v m, less pairs using one card twice
    columns = [[(i, m) for i, m in enumerate(col) if m] for col in zip(*table)]
    half = [[sum(m * row[c] for i, m in col for row in (v[i],))
             for c in range(len(v))] for col in columns]
    out = [[sum(row[i] * m for i, m in col) for col in columns] for row in half]
    for j, col in enumerate(columns):
        out[j][j] -= sum(v[i][i] * m for i, m in col)
    return out


def swap_table(sizes, g):
    """Exchange cards inside groups of g (or a few more) neighbouring piles."""
    p, out, lo = len(sizes), [[0] * len(sizes) for _ in sizes], 0
    for width in balanced_sizes_p(p, max(1, p // g)):
        for i, row in enumerate(balanced_overlap(sizes[lo:lo + width])):
            out[lo + i][lo:lo + width] = row
        lo += width
    return tuple(map(tuple, out))


def cross_table(sizes, g):
    """Exchange cards across the groups of g neighbouring piles, place by place."""
    p, out = len(sizes), [[0] * len(sizes) for _ in sizes]
    for i in range(g):
        for a, row in enumerate(balanced_overlap(sizes[i::g])):
            out[a * g + i][i::g] = row
    return tuple(map(tuple, out))


def split_pairs(p):
    """Two-letter words that deal p piles on a grid, in either order."""
    return [w for g in range(2, min(9, p // 2) + 1) if p % g == 0
            for w in (f"{g}{chr(ord('`') + g)}", f"{chr(ord('`') + g)}{g}")]


def _exp(x):
    return exp(x) if x < 100 else inf


class RoutingBound:
    def __init__(self, sizes, table=None):
        self.sizes = tuple(sizes)
        self.table = tuple(map(tuple, table or full_table(self.sizes)))
        self.tables = {"F": self.table}
        if max(self.sizes) - min(self.sizes) <= 1:         # near-equal piles only
            self.tables.update((str(g), swap_table(self.sizes, g)) for g in range(2, 10))
            self.tables.update((w[1], cross_table(self.sizes, int(w[0])))
                               for w in split_pairs(len(self.sizes)) if w[0].isdigit())
        self.n, self.p = sum(self.sizes), len(self.sizes)
        n = self.n
        if n < 4:
            raise ValueError("degree 2 needs at least 4 cards")
        self.h = [F(1), h1_exact(self.sizes, self.table),
                  h2_exact(self.sizes, self.table)]      # the exact ones
        T = trace_upper(self.sizes, self.table, n)
        self.classes = two_classes(self.table) if len(set(self.sizes)) == 1 else None
        if self.classes:
            cells = self.classes[:2]
            self.h = h_exact(self.p, *cells, min(12 if cells[0] == cells[1] else 7,
                                                 n // 2))
        # log(T_J - 1), less degrees 1 and 2 where their multiplicity is exact
        self.log_h = self._degrees([flog(h) for h in self.h], [
            flog(t - 1 - (J * self.h[1] + comb(J, 2) * self.h[2] if J <= n - 2 else 0))
            for J, t in enumerate(T)])
        num, den = 1, factorial(n)
        for s in self.sizes:
            num *= factorial(s) ** 2
        for row in self.table:
            for m in row:
                den *= factorial(m)
        self.log_full = flog(F(den, num))      # T_N = 1 / P(overlap table = m)
        self.log_dim = log_min_dims(n, self.p)
        self._marked = None

    def _degrees(self, known, rest):
        """log h_k for all k < N, from the known ones and the logs ``rest`` of T_J - 1."""
        n = self.n
        return known + [min(rest[J] - log_paths(n, J, k) for J in range(k, n + 1))
                        for k in range(len(known), n)]

    @lru_cache(maxsize=None)
    def split(self, pair):
        """(log h_k, log T_N) of a split pair such as 4d."""
        n, (one, two) = self.n, self.low_degrees(pair)
        traces = split_trace_upper(self.sizes, *(self.tables[w] for w in pair))
        # the traces are floats here: LOG_PAD covers their error
        rest = [t if t > 30 else log(LOG_PAD + max(0.0, expm1(t) - float(
                    J * one + comb(J, 2) * two if J <= n - 2 else 0)))
                for J, t in enumerate(traces)]
        return self._degrees([0.0, flog(one), flog(two)], rest), traces[-1]

    def low_degrees(self, word) -> tuple:
        """sum f^mu ||A_lam(word)||_HS^2 over degree 1 and over degree 2, exactly."""
        if self._marked is None:
            s = self.sizes
            self._marked = [
                _Marked([[x] for x in s], _deal_one, self.tables),
                _Marked([[x * y - (i == j) * x for j, y in enumerate(s)]
                         for i, x in enumerate(s)], _deal_two, self.tables)]
        t1, t2 = (m.trace(word) for m in self._marked)
        return t1 - 1, t2 - 2 * t1 + 1

    @lru_cache(maxsize=None)
    def block_h(self, k, R) -> F:
        """Exact sum f^mu ||A_lam^R||_HS^2 over degree k, for class tables."""
        return sum((-1) ** (k - j) * comb(k, j)
                   * (class_traces(*self.classes, j, 3)[R - 1] if j else 1)
                   for j in range(k + 1))

    @lru_cache(maxsize=None)
    def high_degrees(self, blocks, pairs=()) -> float:
        """Bound on the chi^2 of degrees >= 3 for blocks F^r, r in ``blocks``, and split
        pairs: one factor gives its Hilbert-Schmidt norm, all others their norm."""
        n, full, R = self.n, self.log_full, sum(blocks)
        splits = [self.split(w) for w in pairs]
        fulls = [full] * R + [top for _, top in splits]
        best, low, least = inf, 0.0, [inf] * (n + 1)
        for k in range(n - 1, 0, -1):
            least[k] = min(least[k + 1], self.log_dim[k])
        for k in range(3, n + 1):              # degrees >= k by the full traces
            tail = 0.0 if k == n else _exp(sum(fulls) - (len(fulls) - 1) * least[k])
            best = min(best, low + tail)
            if k == n or self.log_dim[k] == inf:
                continue
            h = self.log_h[k]
            term, norm = inf, 0.0              # of all F's: Hilbert-Schmidt, operator
            if R:
                one = min(h, full - self.log_dim[k])
                term, norm = h + (R - 1) * one, R * min(0.0, one)
                if self.classes and k <= min(CLASS_DEGREES, n // 2):
                    parts = [m for r in blocks for m in [3] * (r // 3) + [r % 3] if m]
                    term = min(term, sum(flog(self.block_h(k, m)) for m in parts))
            for hs, top in splits:             # one more factor on the right
                one = min(0.0, hs[k], top - self.log_dim[k])
                term, norm = min(term + one, norm + hs[k]), norm + one
            low += _exp(log_choose(n, k) + term)
        return best

    @lru_cache(maxsize=None)
    def l2(self, *words):
        """Half the L2 norm of the product of the ideal chains of ``words``, whatever
        contractions stand between them; inf if there is no bound.  It is at least
        their TV distance."""
        parts = [b for word in words for b in
                 re.findall("F+|" + "|".join(split_pairs(self.p) or ["F+"]), word)]
        if not parts:
            return inf
        blocks = tuple(sorted(len(b) for b in parts if b[0] == "F"))
        high = self.high_degrees(blocks, tuple(sorted(b for b in parts if b[0] != "F")))
        if high == inf:
            return inf
        one = two = F(1)
        for low in map(self.low_degrees, filter(None, words)):
            one, two = one * low[0], two * low[1]
        chi2 = (self.n - 1) * one + comb(self.n, 2) * two + F(high * (1 + PAD))
        return sqrt_up(chi2 + F(1, 10 ** 30)) / 2

    def tv(self, word) -> F:
        """Upper bound on the TV distance after the routes in ``word``."""
        x = self.l2(word)
        return F(1) if x >= 1 else x


def sqrt_up(x: F) -> F:
    if x == 0:
        return F(0)
    s = 10 ** 30
    return F(isqrt(x.numerator * s * s // x.denominator) + 1, s)


@lru_cache(maxsize=None)
def d(s, r):
    return single_tv(s, r)
