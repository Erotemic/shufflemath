#!/usr/bin/env python3
"""Mixing of 1000 cards in 20 piles by blocks of cards (floating point, not a proof).

Prints, for degrees k (number of cards a clean statistic sees), log10 of two bounds on the
squared eigenvalue of one round, each the best over J: `few` from copies on J cards
(`Fair.eigen_low`), and `blocks` from peeling blocks off J cards, always with the largest free
set, which is at most N - k and never grows.  See "1000 cards" in
docs/planning/proof-strategies/2026-12-24-elementary-mixing.md.
"""
from fractions import Fraction
from math import comb, factorial, lgamma, log, log10

N, P, S = 1000, 20, 50
ROW = (2,) * 10 + (3,) * 10  # cards that one pile sends to each pile


def lc(n, k):
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(10)


def log_sum(xs):
    top = max(xs)
    return top + log10(sum(10 ** (x - top) for x in xs if x > top - 20))


def times(a, b, size):
    out = [0] * min(size + 1, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[: len(out) - i]):
            out[i + j] += x * y
    return out


def log_traces(sizes):
    """log10 of the trace on J cards, less 1."""
    row = [1]
    for t in ROW:
        row = times(row, [comb(t, k) ** 2 * factorial(k) for k in range(t + 1)], S)
    pile, total = [c * factorial(S - n) ** 2 for n, c in enumerate(row)], [1]
    for _ in range(P):
        total = times(total, pile, N)
    out = {}
    for J in sizes:
        t = Fraction(factorial(J) * total[J], factorial(S) ** (2 * P)) - 1
        out[J] = (log(t.numerator) - log(t.denominator)) / log(10)
    return out


def dimensions(cap):
    """D[m][c]: log10 of the least dimension m cards give, free sets at most c, never growing."""
    D = [[0.0] * (cap + 1)]
    for m in range(1, N + 1):
        best, line = float("inf"), []
        for f in range(cap + 1):
            if f and P * f >= m >= f:
                q = min(f, m - f)
                best = min(best, lc(f + q, q) - log10(q + 1) + D[m - f - q][f])
            line.append(best)
        D.append(line)
    return D


def main():
    sizes = range(20, N + 1, 20)
    trace, D = log_traces(sizes), dimensions(400)
    print("log10 of the full trace", round(trace[N], 1))
    worst = -1e9
    for k in range(50, N - S + 1, 50):
        few = min(trace[J] - lc(J, k) + log_sum(
            [lc(k, j) + lc(J - k, j) - 2 * lc(N - k, j) for j in range(min(k, J - k) + 1)])
            for J in sizes if k <= J < N)
        blocks = min((trace[J] - D[J][N - k] for J in sizes if J >= k), default=0) if k >= 600 else 0
        if k >= 200:
            worst = max(worst, min(few, blocks))
        print(f"k={k:4d}  few {few:7.1f}  blocks {blocks:7.1f}")
    print("worst for k >= 200:", round(worst, 1))


if __name__ == "__main__":
    main()
