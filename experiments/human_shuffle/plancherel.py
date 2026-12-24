"""Ideal-chain bound for a word of fixed routes, from traces on S_N representations.

Chain: make every pile uniform, deal by a fixed table, repeat, make every pile
uniform.  A word such as "F5FF" says which table each route uses: F, the full
table, or a digit g, a cheap swap inside groups of g piles.  Every round commutes
with relabelling cards, so with A_lam the matrix of one round on S^lam,

    chi2(word) = sum_{lam != (N)} d_lam ||product of the A_lam||_HS^2

for every start deck.  Write k = N - lam_1, H_lam = ||A_lam||_HS^2 for F, and R for
the number of F's; swaps are contractions.  Four facts bound the sum:

* degrees 1 and 2 are the one- and two-card chains of the word itself, so their
  terms are exact;
* degrees 3 to 5, tables with at most two classes: at most C(N,k) times the product
  over the blocks F^r of the word of the exact h_k of F^r (``class_traces``);
* degree k: sum d_lam H_lam <= C(N,k) h_k with h_k <= (T_J - 1) / paths(N,J,k) for
  any J >= k, T_J the trace of F on J marked cards;
* all degrees: sum d_lam H_lam = T_N, so H_lam <= T_N / d_lam.

Hence degree k contributes at most C(N,k) h_k min(h_k, T_N/d_k)^(R-1), and all
degrees above K at most T_N (T_N/D_K)^(R-1), where d_k and D_K are least
dimensions.  Derivation: docs/planning/proof-strategies/
2026-12-22-plancherel-routing-certificate.md, 2026-12-24-sharper-chain.md and
2026-12-24-swap-routes.md.  Status: paper proof + Python, not Lean.  Traces are exact
rationals rounded up; the sums use double-precision logarithms padded by ``PAD``.
"""
from __future__ import annotations

from fractions import Fraction as F
import re
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb, exp, factorial, inf, isqrt, lcm, lgamma, log, log1p, perm, prod

from .routing import balanced_overlap, balanced_sizes_p
from ..literature_model_checks import single_tv

BITS = 400
ONE = 1 << BITS
CLASS_DEGREES = 5
PAD = 1e-6          # far above the rounding error of the log arithmetic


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


def h1_exact(sizes, table):
    """T_1 - 1; zero iff one card's next pile is exactly proportional."""
    return sum(F(m * m, sizes[i] * sizes[j]) for i, row in enumerate(table)
               for j, m in enumerate(row)) - 1


def h2_exact(sizes, table):
    """T_2 - 2 T_1 + 1 over the labelled two-card chain."""
    p = len(sizes)
    cells = [(i, j, table[i][j]) for i in range(p) for j in range(p)]
    ff = [n * (n - 1) for n in sizes]
    tot = sum(F(m * m, sizes[i] * sizes[j]) for i, j, m in cells)
    rowsum = [sum(F(table[i][j] ** 2, sizes[j]) for j in range(p)) for i in range(p)]
    colsum = [sum(F(table[i][j] ** 2, sizes[i]) for i in range(p)) for j in range(p)]
    # start from the "all different" product formula, then correct shared lines
    t2 = tot * tot
    for i in range(p):                              # same row, any columns
        t2 += rowsum[i] ** 2 * (F(1, ff[i]) - F(1, sizes[i] ** 2))
    for j in range(p):                              # same column, any rows
        t2 += colsum[j] ** 2 * (F(1, ff[j]) - F(1, sizes[j] ** 2))
    for i, j, m in cells:                           # same cell: exact weight
        ni, nj = sizes[i], sizes[j]
        used = F(m ** 4) * (F(1, ni ** 2 * nj ** 2)
                            + F(1, nj ** 2) * (F(1, ff[i]) - F(1, ni ** 2))
                            + F(1, ni ** 2) * (F(1, ff[j]) - F(1, nj ** 2)))
        t2 += F((m * (m - 1)) ** 2, ff[i] * ff[j]) - used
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


class RoutingBound:
    def __init__(self, sizes, table=None):
        self.sizes = tuple(sizes)
        self.table = tuple(map(tuple, table or full_table(self.sizes)))
        self.tables = {"F": self.table}
        self.tables.update((str(g), swap_table(self.sizes, g)) for g in range(2, 10))
        self.n, self.p = sum(self.sizes), len(self.sizes)
        n = self.n
        self.h = [F(1), h1_exact(self.sizes, self.table),
                  h2_exact(self.sizes, self.table)]      # the exact ones
        T = trace_upper(self.sizes, self.table, n)
        self.classes = two_classes(self.table) if len(set(self.sizes)) == 1 else None
        if self.classes:
            cells = self.classes[:2]
            self.h = h_exact(self.p, *cells, min(12 if cells[0] == cells[1] else 7,
                                                 n // 2))
        # log(T_J - 1), less degrees 1 and 2 where their multiplicity is exact
        rest = [flog(t - 1 - (J * self.h[1] + comb(J, 2) * self.h[2]
                              if J <= n - 2 else 0)) for J, t in enumerate(T)]
        self.log_h = [flog(h) for h in self.h]
        for k in range(len(self.h), n):
            self.log_h.append(min(rest[J] - log_paths(n, J, k)
                                  for J in range(k, n + 1)))
        num, den = 1, factorial(n)
        for s in self.sizes:
            num *= factorial(s) ** 2
        for row in self.table:
            for m in row:
                den *= factorial(m)
        self.log_full = flog(F(den, num))      # T_N = 1 / P(overlap table = m)
        self.log_dim = log_min_dims(n, self.p)
        self._marked = None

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
    def high_degrees(self, blocks) -> float:
        """Bound on the chi^2 of degrees >= 3 for blocks F^r, r in ``blocks``."""
        n, full, R = self.n, self.log_full, sum(blocks)
        best, low, least = inf, 0.0, [inf] * (n + 1)
        for k in range(n - 1, 0, -1):
            least[k] = min(least[k + 1], self.log_dim[k])
        for k in range(3, n + 1):              # degrees >= k by the full trace
            tail = 0.0 if k == n else exp(min(9.0, R * full - (R - 1) * least[k]))
            best = min(best, low + tail)
            if k == n or self.log_dim[k] == inf:
                continue
            h = self.log_h[k]
            term = h + (R - 1) * min(h, full - self.log_dim[k])
            if self.classes and k <= min(CLASS_DEGREES, n // 2):
                parts = [m for r in blocks for m in [3] * (r // 3) + [r % 3] if m]
                term = min(term, sum(flog(self.block_h(k, m)) for m in parts))
            low += exp(min(9.0, log_choose(n, k) + term))
        return best

    def tv(self, word) -> F:
        """Upper bound on the TV distance after the routes in ``word``."""
        blocks = tuple(sorted(len(b) for b in re.findall("F+", word)))
        if not blocks:
            return F(1)
        one, two = self.low_degrees(word)
        chi2 = ((self.n - 1) * one + comb(self.n, 2) * two
                + F(self.high_degrees(blocks) * (1 + PAD)))
        return min(F(1), sqrt_up(chi2 + F(1, 10 ** 30)) / 2)


def sqrt_up(x: F) -> F:
    if x == 0:
        return F(0)
    s = 10 ** 30
    return F(isqrt(x.numerator * s * s // x.denominator) + 1, s)


@lru_cache(maxsize=None)
def d(s, r):
    return single_tv(s, r)
