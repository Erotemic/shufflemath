"""Numbers for `Shufflemath/HumanTime/HandOfFifty.lean`: for each deck the parameters of `Rated` with the least `handsFactor`.

    python hands_numbers.py            # the Lean tables for N = 101..1000, hand 50, thresholds 1/1024 to 1/128
    python hands_numbers.py 300 300    # another range of decks

The search is in floating point with a margin; Lean checks every row, so a wrong number here only fails the build.
"""
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, exp, factorial, floor, lgamma, log as ln, sumprod

from pile_numbers import table, times

CAP, STRICT, LOOSE = 50, 10, 7
MOST, PILES = 1000, 21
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


def partners(p, b, i, j):
    """Pile i sends q + 1 cards to b piles j and q to the others."""
    d = abs(i - j)
    return 0 < d and (2 * d <= b or 2 * (p - d) <= b or b % 2 == 1 and 2 * d == p)


def cells(p, q, b, n):
    return [q] * (p - 1 - b) + [q + 1] * b + [n - (p - 1) * q - b]


@lru_cache(None)
def row_poly(p, q, b, n):
    """Logarithms of the coefficients of a row, over those of its orders."""
    poly = [1]
    for t in cells(p, q, b, n):
        poly = times(poly, [comb(t, k) ** 2 * factorial(k) for k in range(t + 1)])
    return [ln(c) + 2 * lg(n - k) - 2 * lg(n) for k, c in enumerate(poly)]


@lru_cache(None)
def part_trace(piles, q, b, J):
    """(log of the bound, x): the generating function of the traces at the best whole x."""
    rows = [(piles.count(n), row_poly(len(piles), q, b, n)) for n in set(piles)]
    degree = [float(k) for k in range(max(piles) + 1)]
    square = [k * k for k in degree]

    def value(y):
        """The bound at x = exp(y) and its first two derivatives in y; it is convex."""
        total, mean, spread = lg(J) - J * y, -J, 0
        for number, row in rows:
            a = [c + k * y for k, c in enumerate(row)]
            top = max(a)
            w = [exp(z - top) for z in a]
            w0, w1, w2 = sum(w), sumprod(w, degree[:len(w)]), sumprod(w, square[:len(w)])
            total += number * (top + ln(w0))
            mean += number * w1 / w0
            spread += number * (w2 / w0 - (w1 / w0) ** 2)
        return total, mean, spread
    low, high, y = 0, ln(10 ** 6), ln(50)
    while high - low > 1e-7:
        _, slope, bend = value(y)
        low, high = (low, y) if slope > 0 else (y, high)
        new = y - slope / bend
        if abs(new - y) < 1e-7:
            break
        y = new if low < new < high else (low + high) / 2
    return min((value(ln(x))[0], x) for x in (max(1, floor(exp(y))), ceil(exp(y))))


def full_trace(piles, q, b):
    return lg(sum(piles)) + sum(sum(map(lg, cells(len(piles), q, b, n))) - 2 * lg(n) for n in piles)


def error(piles, q, b):
    """A hundred times the error of the table: how far the columns are from one share of each pile."""
    p, m = len(piles), piles[0]
    share = q + (p < 2 * b)
    kept = [n - (p - 1) * q - b for n in piles]
    g = max(sum(abs(m * (kept[i] if i == j else q + partners(p, b, i, j)) - share * n) for i, n in enumerate(piles)) for j in range(p))
    return ceil_div(100 * g, m)


@lru_cache(None)
def dimensions():
    """[c][m]: quarter bits of the dimension that m cards must give, at most c of them free."""
    return table(MOST, PILES, MOST // 2)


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


def ranges(n, piles, q, b0, c, first, last, T):
    """Ranges [(b, J, x, t, e)] of numbers of cards from `first` to `last`, or None."""
    out = []
    while first <= last:
        best = None
        for J in [*range(first + first % 2, n, 2), n]:
            t, x = (T, 1) if J == n else part_trace(piles, q, b0, J)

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


def tops(n, piles, q, b0, c, T):
    """Ranges [(J, x, t, e)] of statistics that leave at most n // 2 cards free, or None: they need many dimensions among J cards."""
    out, first = [], n - n // 2
    while first <= n:
        need = dimensions()[n - first]
        for J in [n, *range(n - n % 10, first - 1, -10)]:
            t, x = (T, 1) if J == n else part_trace(piles, q, b0, J)
            if t + .01 <= c + need[J] / 4 * ln(2):
                break
        else:
            return None
        out.append((J, x, *digits(t)))
        first = J + 1
    return out


def row_with(n, p, s, best):
    """`best`, or a smaller row with p piles."""
    piles = tuple((n + u) // p for u in range(p))
    m = piles[0]
    for q in range(m // p, max(0, m // p - 2), -1):
        room = m - (p - 1) * q - 2          # a pile keeps two cards at least
        for b in range(min(p - 1, room), -1, -1):
            if b * p % 2 or b < min(p - 1, room) - q - 2 and b:
                continue
            T = full_trace(piles, q, b)
            g = error(piles, q, b)
            for R in range(1, 60):
                f = factor(n, p, R, s)
                if best and f >= best[0]:
                    break
                c = (SMALL - ln(2) - T - .01) / R
                top = tops(n, piles, q, b, c, T)
                if top is None:
                    continue
                K = few_cards(n, p, m, g / 100, R)
                l = K and ranges(n, piles, q, b, c - .01, K + 1, n - n // 2 - 1, T)
                if K and l is not None:
                    a, e = digits(c - .003)
                    best = f, p, q, b, K, R, g, a, e, *digits(T), s, l, top
                    break
    return best


def row(n):
    """(factor, p, q, b, K, R, 100 g, c, e, T, E, s, ranges, ranges of nearly all cards), or None.  More piles than hands may deal more evenly."""
    best, least = None, ceil_div(n, CAP)
    for p in range(least, min(PILES, least + 2) + 1):
        best = row_with(n, p, cuts(n), best)
    return best


def needs(found):
    """[c]: the dimensions [(J, quarter bits)] that the rows {n: row} ask of J cards with at most c free."""
    out = [set() for _ in range(MOST // 2 + 1)]
    for n, x in found.items():
        first = n - n // 2
        for J, *_ in x[-1]:
            out[n - first].add((J, dimensions()[n - first][J]))
            first = J + 1
    return list(map(sorted, out))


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
        print(show("needs : List (List (ℕ × ℕ))", needs(dict(enumerate(rows, first))), 6), "\n")
    for a in range(first, last + 1, 50):
        print(show(f"from{a} : List Row", [x[1:] for x in rows[a - first:a - first + 50] if x], 2), "\n")
