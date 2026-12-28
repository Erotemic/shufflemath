"""How far a plan with two equal piles is from uniform on statistics of one and two cards (floating point).

Not a bound on the full TV: statistics of three and more cards are left out.  It shows how few passes a sharper
certificate could hope for.  See docs/planning/proof-strategies/2026-12-25-degree-by-degree.md.

    python few_card_distance.py 50 8,9,8 6,7,7,6     # two piles of 50, half of each exchanged between phases
    python few_card_distance.py 50                   # the error of r passes over one pile, split by degree

An L2 distance splits over the irreducibles of S_n.  Those of degree 1 and 2 (first row n-1, n-2) all occur in the
ordered pairs of cards, so the two-card kernel gives their share exactly.
"""
import sys
from fractions import Fraction as F
from math import comb, factorial, sqrt

import numpy as np


def pairs(n):
    """Index of the ordered pair (i, j)."""
    i, j = np.indices((n, n))
    return np.where(i == j, -1, i * (n - 1) + j - (j > i))


def one_pass(s, *, counts=False):
    """Kernels of one GSR pass on one card and on ordered pairs: every output place draws a fair coin, heads take the
    top packet in order. With counts=True return exact integer numbers
    of binary words, with input positions indexing rows and output positions
    indexing columns. Each entry is then at most 2**s.
    """
    if counts and not 1 <= s <= 62:
        raise ValueError("integer word counts require 1 to 62 cards")
    dtype = np.int64 if counts else float
    ix = pairs(s)
    one, two = np.zeros((s, s), dtype=dtype), np.zeros((s * (s - 1),) * 2, dtype=dtype)
    def coefficient(n, k):
        return comb(n, k) if counts else comb(n, k) / 2**n
    b = [[coefficient(n, k) for k in range(n + 1)] for n in range(s + 1)]
    for i in range(s):
        for z in range(i + 1):                      # heads above place i
            for w in range(s - i):                  # heads below
                p = b[i][z] * b[s - 1 - i][w]
                if not counts:
                    p /= 2
                one[z, i] += p
                one[w + i, i] += p
        for j in range(i + 1, s):
            for z in range(i + 1):
                for u in range(j - i):              # heads between
                    for w in range(s - j):
                        p = b[i][z] * b[j - i - 1][u] * b[s - 1 - j][w]
                        if not counts:
                            p /= 4
                        for x in (0, 1):            # tails at place i, at place j
                            for y in (0, 1):
                                heads = z + u + w + 2 - x - y
                                top = z + u + 1 - x
                                a, c = (heads + i - z if x else z), (heads + j - top if y else top)
                                two[ix[a, c], ix[i, j]] += p
                                two[ix[c, a], ix[j, i]] += p
    return one, two


def shares(one, two):
    """L2 shares of degree 1, degree 2 (order free) and degree 2 (order matters) of centred kernels."""
    n = len(one)
    i, j = np.array([(i, j) for i in range(n) for j in range(n) if i != j]).T
    rev = pairs(n)[j, i]
    h1, all2 = (one ** 2).sum(), (two ** 2).sum()
    free = (((two + two[rev] + two[:, rev] + two[rev][:, rev]) / 4) ** 2).sum()
    return (n - 1) * h1, n * (n - 3) / 2 * (free - h1), (n - 1) * (n - 2) / 2 * (all2 - free - h1)


def centred(m):
    return m - 1 / len(m)


def two_piles(s, one, two):
    """One phase on piles of s and s cards."""
    n = 2 * s
    ix, big1, big2 = pairs(n), np.zeros((n, n)), np.zeros((n * (n - 1),) * 2)
    i, j = np.array([(i, j) for i in range(s) for j in range(s) if i != j]).T
    k, m = (a.ravel() for a in np.indices((s, s)))
    for o in (0, s):
        big1[o:o + s, o:o + s] = one
        a, c = ix[i + o, j + o], ix[k + o, m + s - o]
        big2[np.ix_(a, a)] = two
        big2[np.ix_(c, c)] = np.kron(one, one)
    return big1, big2


def plan(s, passes, powers):
    """As in route_fixed, stack top packets together and bottom packets together, in source order."""
    n = 2 * s
    h = s // 2
    src = np.r_[0:s - h, s:s + h, s - h:s, s + h:n]
    i, j = np.array([(i, j) for i in range(n) for j in range(n) if i != j]).T
    move = pairs(n)[src[i], src[j]]
    x1, x2 = (centred(m) for m in two_piles(s, *powers[passes[0]]))
    for r in passes[1:]:
        a1, a2 = two_piles(s, *powers[r])
        x1, x2 = x1[:, src] @ a1, x2[:, move] @ a2
    return shares(x1, x2)


def powers(s, top):
    one, two = one_pass(s)
    out = {0: (np.eye(s), np.eye(s * (s - 1)))}
    for r in range(1, top + 1):
        out[r] = out[r - 1][0] @ one, out[r - 1][1] @ two
    return out


def total(s, r):
    """Mean square of the likelihood ratio less 1, all degrees, exact."""
    a, orders = 2 ** r, [1]
    for m in range(2, s + 1):                       # orders with d descents
        orders = [(d + 1) * (orders[d] if d < m - 1 else 0) + (m - d) * (orders[d - 1] if d else 0) for d in range(m)]
    return float(sum(c * (F(factorial(s) * comb(a + s - 1 - d, s), a ** s) - 1) ** 2
                     for d, c in enumerate(orders)) / factorial(s))


def main(argv):
    s = int(argv[0])
    plans = [[int(r) for r in a.split(",")] for a in argv[1:]]
    if not plans:
        print(" r   degree 1  2, order free  2, order  3 and more  its norm (sign aside) at most")
        for r, (one, two) in powers(s, 10).items():
            if r >= 4:
                low = shares(centred(one), centred(two))
                rest = total(s, r) - sum(low)
                print("%2d   %.2e      %.2e  %.2e    %.2e          %.2e" % (
                    r, *low, rest, sqrt(max(rest, 0) / (s * (s - 1) * (s - 5) / 6))))
        return
    pw = powers(s, max(map(max, plans)))
    for p in plans:
        low = plan(s, p, pw)
        print(p, "passes", 2 * sum(p), "| shares %.1e %.1e %.1e | half the root %.2e" % (*low, sqrt(sum(low)) / 2),
              flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
