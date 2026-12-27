"""Exact rational full-deck TV machinery for small decks (H1).

A law is an ordered sparse map from named-card permutations (tuples of card
labels) to exact ``Fraction`` masses.  The stochastic primitive is the
**literal forward binary GSR**: an iid uniform binary source word of length
s, cut at the number of L symbols, consuming the designated source card on
each symbol.  Every source word has mass ``2**-s``; no permutation of the
whole deck is ever enumerated except through this literal word semantics.

``forward_noise`` here is an independent implementation validated against
the reference control module ``dev/human_shuffle_planner/reference.py``
(its ``forward_noise``/``tv`` semantics and the goal-supplied tiny controls).
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial
from typing import Dict, Tuple

Law = Dict[Tuple[int, ...], Fraction]


def add_mass(law: Law, key: Tuple[int, ...], mass: Fraction) -> None:
    if mass:
        law[key] = law.get(key, Fraction(0)) + mass


def point_mass(deck: Tuple[int, ...]) -> Law:
    return {tuple(deck): Fraction(1)}


def uniform_law(n: int) -> Law:
    u = Fraction(1, factorial(n))
    from itertools import permutations
    return {p: u for p in permutations(range(n))}


def is_law(law: Law) -> bool:
    return all(isinstance(v, Fraction) and v >= 0 for v in law.values()) \
        and sum(law.values()) == 1


def tv(law: Law, n: int) -> Fraction:
    """Exact TV to uniform on S_n, including the missing-mass term."""
    assert is_law(law), "law must be a normalized nonnegative rational law"
    u = Fraction(1, factorial(n))
    return (sum(abs(v - u) for v in law.values())
            + (factorial(n) - len(law)) * u) / 2


def word_positions(word: Tuple[int, ...]) -> Tuple[int, ...]:
    """Input position at each output, consuming the top then bottom source in order."""
    at = [0, word.count(0)]
    order = []
    for source in word:
        if source not in (0, 1):
            raise ValueError("source symbols must be 0 or 1")
        order.append(at[source])
        at[source] += 1
    return tuple(order)


@lru_cache(maxsize=None)
def forward_noise(s: int) -> Tuple[Tuple[Tuple[int, ...], Fraction], ...]:
    """Literal forward binary GSR on a pile of size s.

    Enumerates all ``2**s`` source words; cuts at the number of 0 (L)
    symbols; source L starts at 0, source R starts at the cut.  Returns the
    aggregated position permutation law ``(perm_word_count, mass)`` sorted.
    """
    from collections import Counter
    counts = Counter()
    for word in product((0, 1), repeat=s):
        counts[word_positions(word)] += 1
    return tuple((p, Fraction(v, 2 ** s)) for p, v in sorted(counts.items()))


def riffle_positions(deck: Tuple[int, ...], start: int, s: int,
                     perm: Tuple[int, ...]) -> Tuple[int, ...]:
    """Deterministic position application of a GSR word to a deck segment."""
    return (deck[:start]
            + tuple(deck[start + i] for i in perm)
            + deck[start + s:])


def riffle_step(law: Law, start: int, s: int) -> Law:
    """Apply one forward binary GSR pass to positions [start, start+s)."""
    out: Law = {}
    noise = forward_noise(s)
    for deck, mass in law.items():
        for perm, w in noise:
            add_mass(out, riffle_positions(deck, start, s, perm), mass * w)
    return out


def riffle_steps(law: Law, start: int, s: int, r: int) -> Law:
    """Apply r consecutive independent forward GSR passes (r charged ops)."""
    for _ in range(r):
        law = riffle_step(law, start, s)
    return law


def deterministic_step(law: Law, perm_cards: Tuple[int, ...]) -> Law:
    """Relabel cards: card label ``perm_cards[c]`` replaces label ``c``.

    This is a deterministic *card* permutation of the deck (a charged
    repositioning of chunks realizes the same law effect); used by search
    moves that reorder whole piles.
    """
    out: Law = {}
    for deck, mass in law.items():
        add_mass(out, tuple(perm_cards[c] for c in deck), mass)
    return out