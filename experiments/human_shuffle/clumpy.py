"""Clumpy riffles: how far from uniform a pile is, pass by pass (plans: ``clumpy_plans.py``).

The next card comes from the same packet as the last one with probability ``stay`` (1/2 is GSR).
No formula for the law after several passes is known here.  For n <= 7 cards it is followed over all
n! decks, in integers (:func:`distances`).  For a full hand a coupling bounds it (:func:`coupled`,
``pair_coupling.c``; proof: docs/planning/proof-strategies/2026-12-26-clumpy-coupling.md).
"""
from __future__ import annotations

import subprocess
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import factorial
from pathlib import Path
from typing import Dict, Iterator, Optional, Tuple

from .native import compiled

MAX_N = 7
MAX_PILE = 63
#: Rounding in ``pair_coupling.c``: every pass adds a relative error below 1e-12.
MARGIN = 1 + F(1, 10 ** 8)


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


@lru_cache(maxsize=None)
def _coupled(n: int, stay: F, depth: int, r_max: int, rules) -> Tuple[Tuple[F, ...], ...]:
    program = compiled(Path(__file__).with_name("pair_coupling.c"))
    if program is None:
        return ()
    out = subprocess.run([str(program), str(n), repr(float(stay)), repr(10.0 ** -depth), str(r_max)],
                         input="\n".join(" ".join(f"{x} {float(w)!r}" for x, w in rule) for rule in rules),
                         capture_output=True, text=True, check=True).stdout
    return tuple(zip(*(tuple(F(float(x)) * MARGIN for x in line.split()) for line in out.splitlines())))


def coupled(n: int, stay: F, eps: F, r_max: int = 1000, rules: Tuple = ()) -> Tuple[Tuple[F, ...], ...]:
    """Bounds after 1, 2, ... passes over n cards, down to eps or for ``r_max`` passes: first on TV, then for every rule.

    A rule lists all places with weights: how likely an exchange of that place with a random earlier one still
    matters after later phases.
    """
    if not 1 < n <= MAX_PILE:
        raise ValueError(f"the coupling is for 2 to {MAX_PILE} cards")
    depth = 3
    while 10 ** depth * eps < 2:
        depth += 1
    return _coupled(n, stay, depth, r_max, rules)
