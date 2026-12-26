"""Clumpy riffles of one small pile: the exact law, pass by pass.

The next card comes from the same packet as the last one with probability ``stay`` (1/2 is GSR).
No formula for the law after several passes is known here, so it is followed over all n! decks,
in integers, for n <= 7.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import permutations, product
from math import factorial
from typing import Dict, Iterator, Optional, Tuple

MAX_N = 7


def one_pass(n: int, stay: F) -> Tuple[Dict[Tuple[int, ...], int], int]:
    """``{places: weight}`` and the total weight: place i receives the card of place places[i]."""
    same, other = stay.numerator, stay.denominator - stay.numerator
    law: Dict[Tuple[int, ...], int] = {}
    for word in product((0, 1), repeat=n):
        weight, at, look = 1, [0, n - sum(word)], []
        for a, b in zip(word, word[1:]):
            weight *= same if a == b else other
        for a in word:
            look.append(at[a])
            at[a] += 1
        law[tuple(look)] = law.get(tuple(look), 0) + weight
    return law, 2 * stay.denominator ** (n - 1)


def distances(n: int, stay: F) -> Iterator[F]:
    """Exact TV from uniform after 0, 1, 2, ... passes."""
    if not 0 <= stay < 1:
        raise ValueError("stay must be in [0, 1)")
    if not 1 <= n <= MAX_N:
        raise ValueError(f"the exact law is followed for at most {MAX_N} cards")
    decks = list(permutations(range(n)))
    index = {deck: k for k, deck in enumerate(decks)}
    step, unit = one_pass(n, stay)
    # a deck is reached from the decks it becomes under the inverse rearrangements
    steps = []
    for look, weight in step.items():
        back = sorted(range(n), key=look.__getitem__)
        steps.append((weight, [index[tuple([deck[i] for i in back])] for deck in decks]))
    law, total, M = [1] + [0] * (len(decks) - 1), 1, factorial(n)
    while True:
        yield F(sum(abs(M * x - total) for x in law), 2 * M * total)
        new = [0] * M
        for weight, source in steps:
            new = [x + weight * law[k] for x, k in zip(new, source)]
        law, total = new, total * unit


def fewest_passes(n: int, eps: F, stay: F, r_max: int = 400) -> Optional[Tuple[int, F]]:
    """Fewest passes over one pile with TV <= eps, and that TV."""
    return next(((r, tv) for r, tv in zip(range(r_max + 1), distances(n, stay)) if tv <= eps), None)
