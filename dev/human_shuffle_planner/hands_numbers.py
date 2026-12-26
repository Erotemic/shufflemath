"""Numbers for `Shufflemath/HumanTime/HandOfFifty.lean`: for each deck the parameters of `Rated` with the least `handsFactor`.

    python hands_numbers.py            # the Lean tables for N = 101..750, hand 50, thresholds 1/1024 to 1/128
    python hands_numbers.py 300 300    # another range of decks

The search is in floating point with a margin; Lean checks every row, so a wrong number here only fails the build.
"""
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, exp, factorial, floor, lgamma, log as ln

from pile_numbers import table, times

CAP, STRICT, LOOSE = 50, 10, 7
MOST, PILES = 750, 15
SMALL = -2 * STRICT * ln(2)  # log of (2 d)^2


def log(n):
    return n.bit_length() - 1


def ceil_div(a, b):
    return -(-a // b)


def lg(n):
    return lgamma(n + 1)


def lg_comb(n, k):
    return lg(n) - lg(k) - lg(n - k)


def lg_sum(a):
    m = max(a)
    return m + ln(sum(exp(x - m) for x in a))


def digits(x):
    """(a, e) with exp(x) a little below a / 10 ** e, three digits."""
    e = 2 - floor(x / ln(10))
    return ceil(exp(x + e * ln(10)) * 1.001), e


@lru_cache(None)
def row_poly(p, q, n):
    """Logarithms of the coefficients of a row, over those of its orders."""
    poly = [1]
    for t in [q] * (p - 1) + [n - (p - 1) * q]:
        poly = times(poly, [comb(t, k) ** 2 * factorial(k) for k in range(t + 1)])
    return [ln(c) + 2 * lg(n - k) - 2 * lg(n) for k, c in enumerate(poly)]


@lru_cache(None)
def part_trace(piles, q, J):
    """(log of the bound, x): the generating function of the traces at the best whole x."""
    def value(x):
        y = ln(x)
        return lg(J) - J * y + sum(piles.count(n) * lg_sum([c + k * y for k, c in enumerate(row_poly(len(piles), q, n))]) for n in set(piles))
    lo, hi = 1, 10 ** 6
    while hi - lo > 2:
        a = max(lo + 1, round((lo * hi) ** .5))
        if value(a) <= value(a + max(1, a // 50)):
            hi = min(hi - 1, a + max(1, a // 50))
        else:
            lo = a
    x = min(range(lo, hi + 1), key=value)
    return value(x), x


def full_trace(piles, q):
    p = len(piles)
    return lg(sum(piles)) + sum(lg(n - (p - 1) * q) + (p - 1) * lg(q) - 2 * lg(n) for n in piles)


@lru_cache(None)
def dimensions():
    """Quarter bits of the dimension that n cards must give, at most n // 2 of them free."""
    D = table(MOST, PILES, MOST // 2)
    return [D[n // 2][n] for n in range(MOST + 1)]


def cuts(n):
    a, s = n // 2 ** LOOSE + 2, 0
    while CAP ** n * 2 ** (CAP * (s + 1)) * (2 ** LOOSE + n) ** a < n ** n * 2 ** n * 2 ** (LOOSE * a):
        s += 1
    return s


def factor(n, p, extra, s):
    riffles = (3 * log(n - 1) + 4) // 2 + STRICT + 2 + ((extra + 2) * p - 1).bit_length()
    orders = log(factorial(n)) - log(n - 1) - 1
    return max(ceil_div((extra + 2) * p * riffles * CAP, orders), ceil_div(3 * (p - 1) * (1 + 2 * p * (extra + 1)), s))


def few_cards(n, p, m, g, R):
    """The largest K whose statistics use at most half of what is allowed."""
    K, used = 0, 0
    while K + 1 < m and g + K <= m - K:
        k, d, a, b = K + 1, m - K, 1, 1
        for _ in range(k):
            a, b = (g * a + K * b) / d, a
        used += exp(min(9, lg_comb(n, k) + k * ln(p) + 2 * (R + 1) * ln(a))) if a else 0
        if used > .49 * exp(SMALL):
            break
        K = k
    return K


def ranges(n, piles, q, c, first, last, T):
    """Ranges [(b, J, x, t, e)] of numbers of cards from `first` to `last`, or None."""
    out = []
    while first <= last:
        best = None
        for J in [*range(first + first % 2, n, 2), n]:
            t, x = (T, 1) if J == n else part_trace(piles, q, J)

            def ok(k):
                return k <= J and k * (J - k) <= (n - k) ** 2 and 4 * k <= 2 * n + J and t + .01 + lg(k) + lg(J + 1 - k) - lg(J) <= c
            if not ok(first):
                continue
            b = first
            while b < last and ok(b + 1):
                b += 1
            if best is None or b > best[0]:
                best = b, J, x, *digits(t)
            if b == last:
                break
        if best is None:
            return None
        out.append(best)
        first = best[0] + 1
    return out


def row_with(n, p, s, best):
    """`best`, or a smaller row with p piles."""
    piles = tuple((n + u) // p for u in range(p))
    m = piles[0]
    for q in range(m // p, max(1, m // p - 2), -1):
        T = full_trace(piles, q)
        g = max(sum(abs((x - (p - 1) * q if i == j else q) - F(q * x, m)) for i, x in enumerate(piles)) for j in range(p))
        g = ceil_div(g.numerator * 100, g.denominator)
        for R in range(1, 60):
            f = factor(n, p, R, s)
            if best and f >= best[0]:
                break
            c = (SMALL - ln(2) - T - .01) / R
            if T + .01 > c + dimensions()[n] / 4 * ln(2):
                continue
            K = few_cards(n, p, m, g / 100, R)
            l = K and ranges(n, piles, q, c - .01, K + 1, n - n // 2 - 1, T)
            if K and l is not None:
                a, e = digits(c - .003)
                best = f, p, q, K, R, g, a, e, *digits(T), s, l
                break
    return best


def row(n):
    """(factor, p, q, K, R, 100 g, c, e, T, E, s, ranges), or None.  More piles than hands may deal more evenly."""
    best, least = None, ceil_div(n, CAP)
    for p in range(least, min(PILES, least + 2) + 1):
        best = row_with(n, p, cuts(n), best)
    return best


def show(name, rows, width=4):
    word = lambda x: str(x).replace("'", "")
    lines = ["  " + ", ".join(map(word, rows[i:i + width])) for i in range(0, len(rows), width)]
    return f"def {name} := [\n" + ",\n".join(lines) + "]"


if __name__ == "__main__":
    first, last = map(int, sys.argv[1:3]) if len(sys.argv) > 2 else (101, MOST)
    dimensions()
    with ProcessPoolExecutor() as pool:
        rows = list(pool.map(row, range(first, last + 1), chunksize=4))
    print("no plan:", [n for n, x in enumerate(rows, first) if x is None], file=sys.stderr)
    for a in range(first, last + 1, 50):
        part = [(x[0], n) for n, x in enumerate(rows, first) if x and a <= n < a + 50]
        print(f"{a}..: largest factor {max(part)}, last {part[-1]}", file=sys.stderr)
    if first == 101:
        print(show("dims : List ℕ", dimensions(), 25), "\n")
    for a in range(first, last + 1, 50):
        print(show(f"from{a} : List Row", [x[1:] for x in rows[a - first:a - first + 50] if x], 2), "\n")
