"""Numbers for the Lean certificate by degree (`Shufflemath/HumanTime/RestDegree.lean`): 50 cards riffled, two at rest.

    python dev/human_shuffle_planner/by_degree_numbers.py 6 10 8

For passes per phase in the order of play: the constants of `CardOk` and `PairOk` in units of 2^-K, and the resulting bound.
Needs numpy.  Doubles with a margin; Lean checks the results exactly.
"""
import sys
from itertools import combinations
from math import ceil, sqrt
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from fractions import Fraction as F

from experiments.human_shuffle.resting import one_pass
from experiments.human_shuffle.two_sided import pile_moments

S, N, K = 50, 52, 50
NORM = {6: 84482460, 7: 7331400, 8: 1434180, 9: 337760, 10: 83197, 11: 20723, 12: 5176}      # `normFifty`
TURN = np.arange(N)[::-1]                # `mirror`: between phases the deck is read from the other end


def kernels():
    one, even, odd = (np.array(m, float) for m in one_pass(S))
    card = np.eye(N)
    card[:S, :S] = one
    pair = np.zeros((N, N, N, N))
    prs = np.array(list(combinations(range(S), 2)))
    i, j = prs.T
    for a, b, m in ((i, j, (even + odd) / 2), (j, i, (even - odd) / 2)):
        pair[i[:, None], j[:, None], a[None], b[None]] = m
        pair[j[:, None], i[:, None], b[None], a[None]] = m
    for r in (S, S + 1):
        pair[:S, r, :S, r] = pair[r, :S, r, :S] = one
    pair[S, S + 1, S, S + 1] = pair[S + 1, S, S + 1, S] = 1
    return card, pair.reshape(N * N, N * N)


CARD, PAIR = kernels()


def law(phases, u, kernel, turn):
    """Weights ``u`` moved through the phases, the last one first."""
    for r in phases:
        u = u[..., turn]
        for _ in range(r):
            u = u @ kernel
    return u


def certificate(passes):
    last_first = list(passes)[::-1]
    card = ceil(np.linalg.norm(N * law(last_first, np.eye(N), CARD, TURN) - 1) * 2 ** K * (1 + 1e-6)) + 1
    pairs, turn = {}, (TURN[:, None] * N + TURN).ravel()
    off = ~np.eye(N, dtype=bool)
    for k in range(1, len(last_first)):
        tail = tuple(last_first[k:])
        u = np.zeros(N * N)
        u[S * N + S + 1] = 1
        w = law(tail, u, PAIR, turn).reshape(N, N)
        rows, cols, total = w.sum(1), w.sum(0), w.sum()
        shift = total / ((N - 1) * (N - 2)) / 2
        alpha = ((N - 1) * rows + cols) / (N * (N - 2)) - shift
        beta = ((N - 1) * cols + rows) / (N * (N - 2)) - shift
        rest = np.linalg.norm((w - alpha[:, None] - beta[None])[off])
        pairs[tail] = ([round(x * 2 ** K) for x in alpha], [round(x * 2 ** K) for x in beta], ceil(rest * 2 ** K * (1 + 1e-6)) + 100)
    return card, pairs


def tv(passes, card, pairs):
    last_first = tuple(passes)[::-1]
    room = N * N / 2 ** K
    s1 = (N - 1) * (card / N / 2 ** K + room * sum(passes)) ** 2
    c = sqrt(N * (N - 1))

    def flat(l):
        if len(l) == 1:
            return c * sqrt(1 + float(pile_moments(S, l[0], F(0))[0]))
        return c * (pairs[l[1:]][2] / 2 ** K + room * sum(l[1:])) + sqrt(NORM[l[0]] / 1e10) * flat(l[1:])

    return s1, flat(last_first), sqrt(s1 + flat(last_first) ** 2) / 2


if __name__ == "__main__":
    plan = tuple(map(int, sys.argv[1:]))
    numbers = certificate(plan)
    print("card", numbers[0])
    for tail, (alpha, beta, c) in numbers[1].items():
        print("pair", list(tail), "c", c, "=", c / 2 ** K, "\n  alpha", alpha, "\n  beta", beta)
    print("S %.4e, X %.4e, TV <= %.6f" % tv(plan, *numbers))
