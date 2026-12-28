"""One-sided evidence against uniform order from independent whole runs.

The pilot selects one event. Only fresh runs supply the binomial count.
The runs may include arbitrarily dependent passes. See the packet note
for the sampling assumptions and finite-sample coverage proof.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import comb
from typing import Sequence, Tuple

from .probability import neighbour_tail


def binomial_lower(hits: int, runs: int, alpha: Fraction) -> Fraction:
    """One-sided lower confidence endpoint, rounded down on a dyadic grid."""
    alpha = Fraction(alpha)
    if not 0 <= hits <= runs or runs < 1 or not 0 < alpha < 1:
        raise ValueError("need 0 <= hits <= positive runs and 0 < alpha < 1")
    if hits == 0:
        return Fraction(0)
    unit = 1 << 24
    cutoff = alpha.numerator * unit**runs // alpha.denominator
    # Invert the upper tail using integers. Move down from the all-hit
    # term, including the binomial coefficients in the recurrence.
    lo, hi = 0, unit
    while hi-lo > 1:
        mid = (lo+hi)//2
        term = total = mid**runs
        for k in range(runs, hits, -1):
            if total > cutoff:
                break
            term = term*k*(unit-mid)//(mid*(runs-k+1))
            total += term
        if total <= cutoff:
            lo = mid
        else:
            hi = mid
    return Fraction(lo, unit)


def neighbours(order):
    """How many original consecutive pairs remain together in order?"""
    return sum(y == x+1 for x, y in zip(order, order[1:]))


@dataclass(frozen=True)
class Event:
    """A tagged card in selected positions, or a threshold on neighbours."""
    uniform: Fraction
    tag: int | None = None
    positions: Tuple[int, ...] = ()
    threshold: int = 0

    def occurs(self, order):
        if self.tag is None:
            return neighbours(order) >= self.threshold
        return order.index(self.tag) in self.positions

    def describe(self):
        if self.tag is None:
            return f"at least {self.threshold} original adjacent pairs still together in order"
        places = ", ".join(str(i+1) for i in self.positions)
        return f"card starting at {self.tag+1} ends in {{{places}}}"


def _select_event(pilot: Sequence[Tuple[int, ...]]) -> Event:
    """Maximize the observed positive excess on the pilot alone."""
    n, m = len(pilot[0]), len(pilot)
    counts = [Counter() for _ in range(n)]
    pairs = Counter()
    for order in pilot:
        for j, name in enumerate(order):
            counts[name][j] += 1
        pairs[neighbours(order)] += 1
    best = None
    score = -1
    for name, row in enumerate(counts):
        places = tuple(sorted(j for j, x in row.items() if n*x > m))
        event = Event(Fraction(len(places), n), name, places)
        excess = Fraction(sum(row[j] for j in places), m) - event.uniform
        if excess > score:
            best, score = event, excess
    hits = 0
    for k in sorted(pairs, reverse=True):
        hits += pairs[k]
        fair = neighbour_tail(n, k)
        excess = Fraction(hits, m) - fair
        if excess > score:
            best, score = Event(fair, threshold=k), excess
    return best


@dataclass(frozen=True)
class HeldOut:
    event: Event
    hits: int
    runs: int
    alpha: Fraction
    lower: Fraction


def held_out(orders: Sequence[Tuple[int, ...]], runs: int,
             alpha: Fraction = Fraction(1, 20)) -> HeldOut:
    """Use the last runs as a single validation set fixed before collection."""
    if not 0 < runs < len(orders):
        raise ValueError("need at least one pilot and one held-out run")
    n = len(orders[0])
    if n < 2 or any(sorted(order) != list(range(n)) for order in orders):
        raise ValueError("need permutations of one common deck of at least two cards")
    alpha = Fraction(alpha)
    event = _select_event(orders[:-runs])
    hits = sum(event.occurs(order) for order in orders[-runs:])
    low = binomial_lower(hits, runs, alpha)
    return HeldOut(event, hits, runs, alpha, max(Fraction(0), low-event.uniform))
