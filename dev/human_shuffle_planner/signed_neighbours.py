"""Signed neighbours (task E2): #(c above c+1) - #(c+1 above c) at the end of any legal script.

Follow a gap of the final deck backwards.  The riffle that separates its two cards had different letters there, and both orders of the
two letters are equally likely, so these gaps count 0 on average.  What is left are gaps that no riffle separated: pairs of the new deck
(`mark` 0, each counts +1) and joints of stacks (`mark` 1, the bottom card of one pile above the top card of another).

    python signed_neighbours.py           # exact check of this on random scripts for 5 and 6 cards
    python signed_neighbours.py --bias 52 # bias of a joint of any two places after j passes of one pile (numpy, floating point)

Notes: docs/planning/proof-strategies/2026-12-26-signed-neighbours.md
"""
import random
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import product
from math import comb


def riffle(cards, marks, word):
    k = word.count(0)
    at, out, place = [0, k], [], []
    for b in word:
        place.append(at[b])
        out.append(cards[at[b]])
        at[b] += 1
    return tuple(out), tuple(marks[place[g]] if word[g] == word[g + 1] else None for g in range(len(word) - 1))


def steps(law, action):
    """`law` maps (piles, marks of the gaps of each pile) to probabilities."""
    out = {}
    for (piles, marks), pr in law.items():
        kind, i, x = action
        P, M = list(piles), list(marks)
        if kind == "riffle":
            new = []
            for w in product((0, 1), repeat=len(P[i])):
                c, m = riffle(P[i], M[i], w)
                new.append((tuple(P[:i] + [c] + P[i + 1:]), tuple(M[:i] + [m] + M[i + 1:]), pr / 2 ** len(w)))
        elif kind == "cut":
            c, m = P[i], M[i]
            P[i:i + 1], M[i:i + 1] = [c[:x], c[x:]], [m[:x - 1], m[x:]]
            new = [(tuple(P), tuple(M), pr)]
        else:  # pile x under pile i
            P[i], M[i] = P[i] + P[x], M[i] + (1,) + M[x]
            del P[x], M[x]
            new = [(tuple(P), tuple(M), pr)]
        for p, m, q in new:
            out[p, m] = out.get((p, m), 0) + q
    return out


def signed(a, b):
    return (b == a + 1) - (b == a - 1)


def random_script(n, length, rng):
    """Actions and the law at the end; one pile at the end."""
    law = {((tuple(range(n)),), ((0,) * (n - 1),)): F(1)}
    done, sizes = [], [n]

    def do(a):
        nonlocal law
        law = steps(law, a)
        done.append(a)
    while len(done) < length or len(sizes) > 1:
        kinds = ["stack"] if len(done) >= length else ["riffle", "riffle"] + ["cut"] * (len(sizes) < 3) + ["stack"] * (len(sizes) > 1)
        kind = rng.choice(kinds)
        if kind == "stack":
            i, j = rng.sample(range(len(sizes)), 2)
            do(("stack", i, j))
            sizes[i] += sizes[j]
            del sizes[j]
        else:
            big = [i for i, s in enumerate(sizes) if s > 1]
            if not big:
                continue
            i = rng.choice(big)
            if kind == "riffle":
                do(("riffle", i, 0))
            else:
                x = rng.randrange(1, sizes[i])
                do(("cut", i, x))
                sizes[i:i + 1] = [x, sizes[i] - x]
    return done, law


def parts(law):
    """Mean of the signed count over the gaps with mark None, 0 and 1."""
    out = {None: F(0), 0: F(0), 1: F(0)}
    for ((deck,), (marks,)), pr in law.items():
        for a, b, m in zip(deck, deck[1:], marks):
            out[m] += pr * signed(a, b)
    return out


def binom(m): return np.array([comb(m, i) for i in range(m + 1)]) / 2.0 ** m

def rows(job):
    """Law of the two places (p, q), q > p, one pass earlier."""
    n, p = job; B = [binom(m) for m in range(n)]; out = np.zeros((n, n * n))
    for q in range(p + 1, n):
        a, b, c = np.ix_(range(p + 1), range(q - p), range(n - q))   # zeros before p, between, after q
        w = (B[p][a] * B[q-p-1][b] * B[n-q-1][c] / 4)
        for x in (0, 1):
            for y in (0, 1):
                K = a + b + c + (x == 0) + (y == 0)
                sp = a if x == 0 else K + p - a
                z = a + b + (x == 0)
                sq = z if y == 0 else K + q - z
                idx = np.broadcast_to(sp * n + sq, w.shape)
                out[q] += np.bincount(idx.ravel(), w.ravel(), n * n)
    return p, out

def bias(n):
    """P(card at q is card at p, plus 1) - P(minus 1) after j passes, for p < q."""
    T = np.zeros((n, n, n * n))
    with ProcessPoolExecutor(20) as ex:
        for p, o in ex.map(rows, [(n, p) for p in range(n)]): T[p] = o
    iu = np.triu_indices(n, 1); T = T[iu]          # start states p<q only
    f = np.zeros((n, n)); i = np.arange(n - 1); f[i, i+1] = 1; f[i+1, i] = -1
    print('n =', n, ' all values times 2^j')
    for j in range(1, 15):
        g = np.zeros((n, n)); g[iu] = T @ f.ravel(); f = g - g.T
        v = f[iu] * 2 ** j; adj = f[i, i+1] * 2 ** j; far = (iu[1] - iu[0]) > 1
        a, b = v[far].argmin(), v[far].argmax()
        P = lambda k: (int(iu[0][far][k]), int(iu[1][far][k]))
        print('%2d adjacent %.6f..%.6f | others min %+.3f at %s max %+.3f at %s | mean of |others| %.3f'
              % (j, adj.min(), adj.max(), v[far][a], P(a), v[far][b], P(b), abs(v[far]).mean()))
def distance_bias(n, passes):
    """g[d] = P(the card d places lower is the next one) - P(it is the previous one), exact; the note proves |g| <= 2^-passes."""
    g = [F(0), F(1)] + [F(0)] * (n - 2)

    def mean(at, m):
        return sum(comb(m, i) * g[at + i] for i in range(m + 1)) / F(2 ** m)
    for _ in range(passes):
        g = [F(0)] + [mean(1, d - 1) / 2 + (mean(d, n - d - 1) - mean(1, n - d - 1)) / 4 for d in range(1, n)]
    return g


def main():
    if "--bias" in sys.argv:
        global np
        import numpy as np
        return bias(int(sys.argv[-1]))
    rng = random.Random(1)
    for n, count in ((5, 150), (6, 40)):
        for _ in range(count):
            done, law = random_script(n, rng.randrange(3, 9), rng)
            assert parts(law)[None] == 0, done
        print(f"{n} cards: {count} random scripts, separated gaps count exactly 0")


if __name__ == "__main__":
    main()
