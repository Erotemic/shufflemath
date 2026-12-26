"""Numbers for `Shufflemath/HumanTime/HandOfFifty.lean`: for each deck the parameters of `Rated` with the least `handsFactor`.

    python hands_numbers.py            # the Lean table for N = 101..250, hand 50, thresholds 1/1024 to 1/128
    python hands_numbers.py 300 300    # another range of decks

Lean checks every row; a wrong number here only fails the build.
"""
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from math import comb, factorial, floor, log10

CAP, STRICT, LOOSE = 50, 10, 7


def log(n):
    return n.bit_length() - 1


def ceil_div(a, b):
    return -(-a // b)


def round_up(x):
    """x <= a / 10 ** e with three digits."""
    e = max(0, 2 - floor(log10(x)))
    return ceil_div((x * 10 ** e).numerator, (x * 10 ** e).denominator), e


def trace(piles, q):
    num, den = factorial(sum(piles)), 1
    for n in piles:
        num *= factorial(n - (len(piles) - 1) * q) * factorial(q) ** (len(piles) - 1)
        den *= factorial(n)
    return F(num, den * den)


def share(n_cards, k):
    """Bound for the squared eigenvalue of a statistic of k cards, over the trace."""
    left = n_cards - k
    x = min(left, left ** 2 // k)
    first = F(x + 1, comb(k + x, k))
    x = left * 3 // 5
    if first < F(1, 10 ** 30):
        return first
    copies = sum(F(comb(k, j) * comb(x, j), comb(left, j) ** 2) for j in range(min(k, x) + 1))
    return min(first, copies / comb(k + x, k))


def cuts(n):
    a, s = n // 2 ** LOOSE + 2, 0
    while CAP ** n * 2 ** (CAP * (s + 1)) * (2 ** LOOSE + n) ** a < n ** n * 2 ** n * 2 ** (LOOSE * a):
        s += 1
    return s


def factor(n, p, extra, s):
    riffles = (3 * log(n - 1) + 4) // 2 + STRICT + 2 + ((extra + 2) * p - 1).bit_length()
    orders = log(factorial(n)) - log(n - 1) - 1
    return max(ceil_div((extra + 2) * p * riffles * CAP, orders), ceil_div(3 * (p - 1) * (1 + 2 * p * (extra + 1)), s))


def row(n):
    """(factor, q, K, R, 100 g, c, e, s), or None."""
    p = ceil_div(n, CAP)
    piles, s, best = [(n + u) // p for u in range(p)], cuts(n), None
    m = piles[0]
    shares = {k: share(n, k) for k in range(1, n - m + 1)}
    for q in range(1, (m - 2) // p + 1):
        total = trace(piles, q)
        g = max(sum(abs((x - (p - 1) * q if i == j else q) - F(q * x, m)) for i, x in enumerate(piles)) for j in range(p))
        g = F(ceil_div(g.numerator * 100, g.denominator), 100)
        worst, tail = 0, {}
        for k in range(n - m, 0, -1):
            tail[k] = worst
            worst = max(worst, shares[k])
        few = []
        for K in range(1, m):
            if g + K - 1 > m - K + 1:
                break
            few.append((comb(n, K) * p ** K, ((g + K - 1) / (m - K + 1)) ** (2 * ((K + 1) // 2))))
            c, e = round_up(tail[K] * total)
            if c >= 10 ** e:
                continue
            for extra in range(1, 60):
                f = factor(n, p, extra, s)
                if best and f >= best[0]:
                    break
                if sum(a * float(b) ** (extra + 1) for a, b in few) + (c / 10 ** e) ** extra * float(total) > 4.0 ** -STRICT:
                    continue
                if sum(a * b ** (extra + 1) for a, b in few) + F(c, 10 ** e) ** extra * total <= F(1, 4 ** STRICT):
                    best = f, q, K, extra, int(100 * g), c, e, s
                    break
    return best


if __name__ == "__main__":
    first, last = map(int, sys.argv[1:3]) if len(sys.argv) > 2 else (101, 250)
    with ProcessPoolExecutor() as pool:
        rows = list(pool.map(row, range(first, last + 1)))
    print("no plan:", [n for n, x in enumerate(rows, first) if x is None], "largest:", max((x, n) for n, x in enumerate(rows, first) if x),
          file=sys.stderr)
    print("\n".join("  " + ", ".join(str(x[1:]) for x in rows[i:i + 4] if x) + "," for i in range(0, len(rows), 4)))
