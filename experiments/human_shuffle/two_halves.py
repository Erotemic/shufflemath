"""Plans for a deck that fits in two hands: riffle both halves, swap about half of each, riffle again, and so on.

:func:`plans` finds riffle counts and the numbers that ``two_piles_work`` (``Shufflemath/HumanTime/AnswerTwoPiles.lean``) asks for.
The bound is `planTV` in ``Damping.lean``; Lean checks every number again.  :func:`ends_plan` does the same for ``sharp_swaps_work`` (``SharpSwaps.lean``),
which needs fewer riffles at loose thresholds.
"""
from __future__ import annotations

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import ceil, comb, factorial, isqrt
from operator import add
from typing import Iterator, NamedTuple, Sequence, Tuple

from .faulty import pile_tv
from .packet_damping import marginal_middle_error, middle_error
from .packet_moments import packet_moment
from .probability import gsr_weights, joint_tv, sqrt_upper

Pair = Tuple[int, int]

#: changes of the riffles in three or four phases that save some, the largest saving first
MOVES = {p: sorted((d for d in product(range(-4, 5), repeat=p) if sum(d) < 0), key=sum) for p in (3, 4)}


class Halves(NamedTuple):
    top: int                                # cards in the top pile
    swap: int
    riffles: Tuple[Pair, ...]               # of both piles, phase by phase
    junction: F
    errors: Tuple[Tuple[F, F], ...]
    chains: Tuple[F, ...]                   # distance of two, three, ... ideal swaps
    bits: int                               # numbers in the check of `chains` stay below 2 ^ bits
    bound: F


def up(x: F, scale: int = 10**6) -> F:
    """``x`` rounded up; small numbers keep their digits."""
    while x and x * scale < 1000:
        scale *= 10
    return F(ceil(x * scale), scale)


@lru_cache(maxsize=None)
def sliced_tv(s: int, v: F, r: int) -> F:
    """`slicedTV` in ``Slices.lean``."""
    a, f = 2**r, factorial(s)
    off = sum(c * abs(2 * f * w - 2 * a**s - a**(s - 1) * s * (s - 1 - 2 * d)) for d, (c, w) in enumerate(gsr_weights(s, r)))
    return s * v / (4 * a) + F(off, 4 * a**s * f)


@lru_cache(maxsize=None)
def chain_tv(n: int, m: int, k: int, swaps: int) -> F:
    """Distance from uniform of which cards are on top, after ideal swaps of ``k``."""
    law = {m: 1}                            # cards on top that began there
    for _ in range(swaps):
        new: dict = {}
        for x, w in law.items():
            for a in range(max(0, k - (m - x)), min(k, x) + 1):
                part = w * comb(x, a) * comb(m - x, k - a)
                for b in range(max(0, k - (n - 2 * m + x)), min(k, m - x) + 1):
                    y = x - a + b
                    new[y] = new.get(y, 0) + part * comb(m - x, b) * comb(n - 2 * m + x, k - b)
        law = new
    total, ways = (comb(m, k) * comb(n - m, k)) ** swaps, comb(n, m)
    return F(sum(abs(law.get(x, 0) * ways - total * comb(m, x) * comb(n - m, m - x)) for x in range(max(0, 2 * m - n), m + 1)), 2 * total * ways)


def plan_tv(far: Sequence, errors: Sequence[Tuple]) -> F:
    """`planTV` in ``Damping.lean``; ``far[n]``: distance after ``n`` ideal swaps."""
    def reach(n):
        return 1 if n == 0 else min(1, 2 * far[n - 1])

    size, drifts = len(errors), {}

    def drift(n, i):
        if i == size:
            return 0
        if (n, i) not in drifts:
            weight = errors[i][0] if n == 0 else reach(n) * errors[i][1]
            drifts[n, i] = weight * min(1, reach(size - i - 1) + 2 * drift(0, i + 1)) + drift(n + 1, i + 1)
        return drifts[n, i]

    return far[size - 1] + drift(0, 0)


def plans(n: int, cap: int, eps: F, most: int = 4) -> Iterator[Halves]:
    """For three to ``most`` phases, a plan with few riffles, if there is one."""
    m = (n + 1) // 2
    if m > cap or n < 12:
        return
    for phases in range(3, most + 1):
        k = min(range(max(2, m // 2 - 2), min(n - m, m // 2 + 3)), key=lambda k: chain_tv(n, m, k, 2))
        chains = tuple(up(chain_tv(n, m, k, i)) for i in range(2, phases))
        far = (1, 1, *chains)
        if far[-1] >= eps:
            continue
        spread = max(F(a + b + 1, 3 * a * b) for a, b in ((m - k, k), (k, n - m - k)))
        v = F(isqrt(ceil(spread * 10**6)) + 1, 10**3)

        @lru_cache(maxsize=None)
        def error(both: int) -> Tuple[F, F]:
            a, b = both - both // 2, both // 2
            return up(pile_tv(m, a) + pile_tv(n - m, b)), up(sliced_tv(m, v, a) + sliced_tv(n - m, v, b))

        # local search on the totals of both piles; Lean checks what comes out, so floats will do
        rough_far = tuple(map(float, far))

        def fits(totals) -> bool:
            return min(totals) >= 4 and plan_tv(rough_far, [tuple(map(float, error(t))) for t in totals]) <= float(eps) * (1 - 1e-9)

        same = next((t for t in range(4, 99) if fits((t,) * phases)), None)
        if same is None:
            continue
        totals, better = (same,) * phases, True
        while better:
            better = next((new for step in MOVES[phases] if fits(new := tuple(map(add, totals, step)))), None)
            totals = better or totals
        errors = tuple(error(t) for t in totals)
        bound = plan_tv(far, errors)
        if bound <= eps:
            ways = (comb(m, k) * comb(n, k)) ** (phases - 1)     # `ways` in PackedChain.lean
            yield Halves(m, k, tuple((t - t // 2, t // 2) for t in totals), v, errors, chains, ways.bit_length(), bound)


#: `normFifty` in ``FiftyNorm.lean``: the share that riffles leave of a statistic of a pile of up to 50 cards
NORM = {6: 84482460, 7: 7331400, 8: 1434180, 9: 337760, 10: 83197, 11: 20723, 12: 5176}


class Ends(NamedTuple):
    """Two swaps, with the first and the last phase bounded in mean square (``SharpSwaps.lean``)."""
    top: int
    swap: int
    riffles: Tuple[Pair, Pair, Pair]
    exchange: F
    ends: F
    middle: F
    bound: F


def root_up(x: F, scale: int = 10**5) -> F:
    """A number whose square is at least ``x``."""
    return F(isqrt(ceil(x * scale**2)) + 1, scale)


@lru_cache(maxsize=512)
def ahead_bound(s: int, t: int, r: int) -> F:
    """First-phase second moment after forgetting order inside the two packets."""
    if not 2 <= s or not 0 <= t <= s or r < 0:
        raise ValueError("invalid split or pass count")
    words, orders = 2**(r*s), factorial(s)
    beta = F(s, 2**(r+1))
    rows = gsr_weights(s, r)
    rest = [F(orders * w, words) - 1 - beta * (s-1-2*d)
            for d, (_, w) in enumerate(rows)]
    variance = F(2*t*(s-t), s*(s-1))
    error = sum(c * (x*x + beta * abs(x-y))
                for (c, _), x, y in zip(rows, rest, reversed(rest)))
    return 1 + beta**2 * variance + error / orders


def ends_plan(n: int, cap: int, eps: F) -> Iterator[Ends]:
    """Two swaps with the reversal estimate checked by Lean."""
    yield from _ends_plan(n, cap, eps, ahead_bound)


def packet_plan(n: int, cap: int, eps: F) -> Iterator[Ends]:
    """Use the full middle distance. Lean checks two cases in PacketSwaps."""
    yield from _ends_plan(n, cap, eps, packet_moment)


def damped_packet_plan(n: int, cap: int, eps: F) -> Iterator[Ends]:
    """Commander with the residual middle error bounded after the last phase.

    Keep both players on identical counts. Lean checks 5/7/7 and
    5/9/7. Tighter bounds here use exact Python.
    """
    yield from _damped_plans(n, cap, eps, stagger=False)


def staggered_packet_plans(n: int, cap: int, eps: F) -> Iterator[Ends]:
    """Search both orientations so size-dependent prices can break a tie.

    Lean checks both choices at 1/3. The catalogue breaks ties in favor of A.
    """
    yield from _damped_plans(n, cap, eps, stagger=True)


def _damped_plans(n: int, cap: int, eps: F, *, stagger: bool) -> Iterator[Ends]:
    if n not in (99, 100) or cap < 50:
        return
    exchange = F(471, 10**6)
    focus = F(comb(n, 50), comb(50, 25)*comb(n-50, 25))
    front = focus*packet_moment(50, 25, 5)*packet_moment(n-50, 25, 5)
    ends = sqrt_upper((front-1)*(exchange + F(NORM[7], 10**10)) / 4)
    if ends >= eps:
        return
    for left, right in ([(0, 1), (1, 0)] if stagger else [(0, 0)]):
        for r in range(7, 12):
            counts = (r-left, r-right)
            middle = (marginal_middle_error(50, n-50, 25, counts, 7) if stagger
                      else middle_error(50, n-50, 25, r, 7))
            if ends + middle <= eps:
                yield Ends(50, 25, ((5, 5), counts, (7, 7)), exchange, ends, middle,
                           min(eps, up(ends+middle)))
                break


def _ends_plan(n: int, cap: int, eps: F, moment) -> Iterator[Ends]:
    """Fewest certified passes in the searched range with a balanced middle."""
    m, k = (n + 1) // 2, (n + 1) // 4
    low = n - m
    if m > min(cap, 50) or low < 6:
        return
    focus = F(comb(n, m), comb(m, k) * comb(low, k))
    exchange = up(max(F(1, low**2), F(low + 1, (low - 1)**2)**2, 4 * (focus - 1) / comb(n, 3)), 10**7)
    # Each packet second moment is at least one, and every final norm
    # in this family is positive. Avoid counting runs on impossible targets.
    if (focus - 1) * exchange >= 4 * eps**2:
        return
    cuts = ((m, m - k), (low, k))
    best = None
    for a in range(5, 13):
        front = focus
        for s, t in cuts:
            front *= moment(s, t, a)
        for c, norm in NORM.items():
            ends = sqrt_upper((front - 1) * (exchange + F(norm, 10**10)) / 4)
            for both in range(8, 40):
                riffles = 2 * a + both + 2 * c
                if ends >= eps or best and riffles >= best[0]:
                    break
                b = both - both // 2, both // 2
                middle = joint_tv(m, low, *b)
                if ends + middle <= eps:
                    best = riffles, Ends(m, k, ((a, a), b, (c, c)), exchange, ends, middle, min(eps, up(ends + middle)))
                    break
    if best:
        yield best[1]


def script(p) -> str:
    """`twoPiles` in ``TwoPiles.lean``, in the format of ``catalogue.tsv``."""
    a, b, c, d = 0, 2, 1, 3
    out = [f"c{a},{b},{p.top}"]
    for i, (x, y) in enumerate(p.riffles):
        if i:
            out += [f"c{b},{d},{p.swap}", f"c{a},{c},{p.top - p.swap}", f"s{a},{b}", f"s{c},{d}"]
            b, c = c, b
        out += [f"r{a}*{x}", f"r{b}*{y}"]
    return " ".join([*out, f"s{a},{b}"])


class Overlap(NamedTuple):
    """One large pile and a smaller packet that rests for one round."""
    hand: int
    rest: int
    passes: Tuple[int, ...]
    junction: F
    ideal: F
    bits: int
    bound: F

    def script(self) -> str:
        """Rotate the bottom packet into the spare slot before stacking."""
        at, spare = 2, 1
        words = [f"c0,{at},{self.hand}"]
        for i, r in enumerate(self.passes):
            if i:
                words.extend([f"c0,{spare},{self.hand - self.rest}", f"s0,{at}"])
                at, spare = spare, at
            words.append(f"r0*{r}")
        return " ".join([*words, f"s0,{at}"])


def overlap_plans(n: int, hand: int, eps: F, max_swaps: int = 5) -> Iterator[Overlap]:
    """One candidate per exchange count using the bound in Overlap.lean.

    The first two phases pay full one-pile TV. From then on both slices
    arrive in uniform order in the comparison chain. Search equal counts
    within each class, using exact rationals throughout.
    """
    rest = n - hand
    if not 0 < rest < hand:
        return
    keep = hand - rest
    v = root_up(F(hand + 1, 3 * keep * rest))
    ways = comb(hand, rest) * comb(n, rest)
    for swaps in range(2, max_swaps + 1):
        ideal = up(chain_tv(n, hand, rest, swaps))
        if ideal >= eps:
            continue
        # Both costs go to zero. Once the same count works in both
        # classes, no better plan can use more passes than that total.
        tail = swaps - 1
        common = 1
        while ideal + 2 * pile_tv(hand, common) + tail * sliced_tv(hand, v, common) > eps:
            common += 1
        best = (common * (swaps + 1), common, common)
        for first in range(1, (best[0] - tail) // 2 + 1):
            slack = eps - ideal - 2 * pile_tv(hand, first)
            if slack <= 0:
                continue
            for later in range(1, (best[0] - 2 * first) // tail + 1):
                if tail * sliced_tv(hand, v, later) <= slack:
                    best = min(best, (2 * first + tail * later, first, later))
                    break
        _, a, c = best
        bound = ideal + 2 * pile_tv(hand, a) + tail * sliced_tv(hand, v, c)
        yield Overlap(hand, rest, (a, a) + (c,) * tail, v, ideal,
                      (ways ** swaps).bit_length(), bound)
