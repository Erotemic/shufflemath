"""Ideal-chain bound for fixed routes, from traces on S_N representations.

Chain: make every pile uniform, deal by the fixed table m, repeat R times, make
every pile uniform.  It commutes with relabelling cards, so with A_lam the matrix
of one round on S^lam and H_lam = ||A_lam||_HS^2,

    chi2(R) = sum_{lam != (N)} d_lam ||A_lam^R||_HS^2   for every start deck.

Write k = N - lam_1.  Three facts bound the sum:

* degrees 1 and 2 are the one- and two-card chains, so their terms are exact;
* degree k: sum d_lam H_lam <= C(N,k) h_k with h_k <= (T_J - 1)/C(J,k) for any
  J >= k, T_J the trace on J marked cards;
* all degrees: sum d_lam H_lam = T_N, so H_lam <= T_N / d_lam.

Hence degree k contributes at most C(N,k) h_k min(h_k, T_N/d_k)^(R-1), and all
degrees above K at most T_N (T_N/D_K)^(R-1), where d_k and D_K are least
dimensions.  Derivation: docs/planning/proof-strategies/
2026-12-22-plancherel-routing-certificate.md and 2026-12-24-sharper-chain.md.
Status: paper proof + Python, not Lean.  h_k and T_N are exact rationals rounded
up; the final sum uses double-precision logarithms padded by ``PAD``.
"""
from __future__ import annotations

from fractions import Fraction as F
from functools import lru_cache
from math import comb, exp, factorial, inf, isqrt, lcm, lgamma, log

from .routing import balanced_overlap
from ..literature_model_checks import single_tv

BITS = 400
ONE = 1 << BITS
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


def h_exact_constant(p, m, kmax):
    """Exact h_0..h_kmax for the constant p x p table m (pile size s = p m).

    log sum_a C(m,a)^2 a! x^a = sum c_n x^n turns the table sum into a sum
    over partitions rho of j:  T_j / j! = sum_rho prod(c_n^{m_n}/m_n!) L(p_rho)^2,
    L the functional t^r -> prod 1/(s)_{r_i}; then invert T_j = sum C(j,k) h_k.
    """
    s = p * m
    w = [F(comb(m, a) ** 2 * factorial(a)) for a in range(m + 1)]
    w += [F(0)] * kmax
    c = [F(0)] * (kmax + 1)
    for n in range(1, kmax + 1):
        c[n] = (n * w[n] - sum(j * c[j] * w[n - j] for j in range(1, n))) / n

    def parts(n, mx):
        if n == 0:
            yield ()
        for a in range(min(n, mx), 0, -1):
            for rest in parts(n - a, a):
                yield (a,) + rest

    def aut(rho):
        out = 1
        for a in set(rho):
            out *= factorial(rho.count(a))
        return out

    phi = [{rho: F(factorial(s - n), factorial(s) * aut(rho))
            for rho in parts(n, n)} if n <= s else {} for n in range(kmax + 1)]

    def mul(x, y):
        out = [{} for _ in range(kmax + 1)]
        for i in range(kmax + 1):
            for j in range(kmax + 1 - i):
                for a, u in x[i].items():
                    for b, v in y[j].items():
                        key = tuple(sorted(a + b, reverse=True))
                        out[i + j][key] = out[i + j].get(key, 0) + u * v
        return out

    acc, base, e = None, phi, p
    while e:
        if e & 1:
            acc = base if acc is None else mul(acc, base)
        e >>= 1
        if e:
            base = mul(base, base)
    t = []
    for n in range(kmax + 1):
        tot = F(0)
        for rho, v in acc[n].items():
            z = F(aut(rho)) * v * v
            for a in rho:
                z *= c[a]
            tot += z
        t.append(tot * factorial(n))
    return [sum((-1) ** (k - j) * comb(k, j) * t[j] for j in range(k + 1))
            for k in range(kmax + 1)]


def flog(x) -> float:
    return log(x.numerator) - log(x.denominator) if x > 0 else -inf


def log_choose(n, k):
    return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)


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


class _Run:
    """Exact trace of the R-step chain with counts w and integer step."""

    def __init__(self, w, step):
        cells = [(i, j) for i, row in enumerate(w) for j, x in enumerate(row) if x]
        self.w, self.step, self.lcm = w, step, lcm(*(w[i][j] for i, j in cells))
        self.states = [(w[a][b] * (1 if len(w[0]) == 1 else 1 + (a != b)),
                        [[int((i, j) == (a, b)) for j in range(len(w[0]))]
                         for i in range(len(w))])
                       for a, b in cells if a <= b or len(w[0]) == 1]
        self.traces = []

    def trace(self, R) -> F:
        while len(self.traces) < R:
            scale = [[self.lcm // x if x else 0 for x in row] for row in self.w]
            self.states = [
                (c, self.step([[a * b for a, b in zip(r, q)]
                               for r, q in zip(v, scale)]))
                for c, v in self.states]
            total = sum(c * sum(a * a * b for r, q in zip(v, scale)
                                for a, b in zip(r, q)) for c, v in self.states)
            self.traces.append(F(total, self.lcm ** (2 * len(self.traces) + 3)))
        return self.traces[R - 1]


class RoutingBound:
    def __init__(self, sizes, table=None):
        self.sizes = tuple(sizes)
        self.table = table or balanced_overlap(self.sizes)
        self.n, self.p = sum(self.sizes), len(self.sizes)
        n, self.k2 = self.n, self.n // 2
        T = trace_upper(self.sizes, self.table, n)
        self.h = [F(1), h1_exact(self.sizes, self.table),
                  h2_exact(self.sizes, self.table)]
        rest = [t - 1 - j * self.h[1] - comb(j, 2) * self.h[2]
                for j, t in enumerate(T)]          # degrees >= 3
        for k in range(3, self.k2 + 1):
            self.h.append(min(rest[j] / comb(j, k) for j in range(k, n - k + 1)))
        cells = {m for row in self.table for m in row}
        if len(cells) == 1:
            ex = h_exact_constant(self.p, cells.pop(), min(12, self.k2))
            self.h[:len(ex)] = ex
        num = 1
        for s in self.sizes:
            num *= factorial(s) ** 2
        den = factorial(n)
        for row in self.table:
            for m in row:
                den *= factorial(m)
        self.log_full = flog(F(den, num))      # T_N = 1 / P(overlap table = m)
        self.log_h = [flog(h) for h in self.h]
        self.log_dim = log_min_dims(n, self.p)
        self._runs = []

    def low_degrees(self, R) -> tuple:
        """sum f^mu ||A_lam^R||_HS^2 over degree 1 and over degree 2, exactly.

        Runs the one- and two-card chains through R routes from every start x:
        T_j^(R) = sum_x sum_y w_x P^R(x,y)^2 / w_y, w the number of placements.
        """
        if not self._runs:
            s, p, m = self.sizes, self.p, self.table
            columns = list(zip(*m))
            w1 = [[x] for x in s]
            w2 = [[x * y - (i == j) * x for j, y in enumerate(s)]
                  for i, x in enumerate(s)]

            def step1(v):
                return [[sum(a[0] * b for a, b in zip(v, col))] for col in columns]

            def step2(v):               # m^T v m, less pairs using one card twice
                half = [[sum(a * b for a, b in zip(col, c)) for c in zip(*v)]
                        for col in columns]
                out = [[sum(a * b for a, b in zip(row, col)) for col in columns]
                       for row in half]
                for j in range(p):
                    out[j][j] -= sum(v[i][i] * m[i][j] for i in range(p))
                return out

            self._runs = [_Run(w1, step1), _Run(w2, step2)]
        t1, t2 = (run.trace(R) for run in self._runs)
        return t1 - 1, t2 - 2 * t1 + 1

    def tv(self, R) -> F:
        """Upper bound on the TV distance after R >= 1 routes, from any deck."""
        n, full = self.n, self.log_full
        tail, least = [0.0] * (self.k2 + 1), inf
        for k in range(n - 1, 0, -1):
            least = min(least, self.log_dim[k])
            if k <= self.k2 + 1:               # all degrees >= k
                tail[k - 1] = exp(min(9.0, R * full - (R - 1) * least))
        one, two = self.low_degrees(R)
        low = float((n - 1) * one + comb(n, 2) * two)
        best = min(9.0, low + tail[min(2, self.k2)])
        for k in range(3, self.k2 + 1):
            h = self.log_h[k]
            low += exp(min(9.0, log_choose(n, k) + h
                           + (R - 1) * min(h, full - self.log_dim[k])))
            best = min(best, low + tail[k])
        return min(F(1), sqrt_up(F(best * (1 + PAD)) + F(1, 10 ** 30)) / 2)


def sqrt_up(x: F) -> F:
    if x == 0:
        return F(0)
    s = 10 ** 30
    return F(isqrt(x.numerator * s * s // x.denominator) + 1, s)


@lru_cache(maxsize=None)
def d(s, r):
    return single_tv(s, r)
