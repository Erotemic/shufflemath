"""How a final GSR batch damps errors inside the incoming packets.

Paper proof and exact rational calculation. See
docs/planning/proof-strategies/2026-12-27-packet-damping.md.
"""
from __future__ import annotations

from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, prod
from typing import Tuple

from .packet_moments import packet_moment
from .probability import eulerian, gsr_weights, independent_chi2, likelihoods, local_chi2, sqrt_upper


@lru_cache(maxsize=64)
def first_rank(t: int) -> Tuple[Tuple[int, ...], ...]:
    """Eulerian counts refined by the zero-based rank of the first entry."""
    if t < 1:
        raise ValueError("need a nonempty permutation")
    if t == 1:
        return ((1,),)
    # Delete first rank h. A descent disappears exactly when the new
    # first rank is below h.
    shorter = first_rank(t-1)
    rows = []
    for h in range(t):
        row = [0] * t
        for k, counts in enumerate(shorter):
            for i, x in enumerate(counts):
                row[i + (k < h)] += x
        rows.append(tuple(row))
    return tuple(rows)


@lru_cache(maxsize=128)
def one_packet_chi2(t: int, u: int, r: int) -> F:
    """Shuffle the last u input names uniformly, then do r GSR passes on t+u.

    Return chi-square against a uniform order with the first t input
    names individually distinguished. Reversal gives the other packet.
    """
    s = t+u
    weights = [w for _, w in gsr_weights(s, r)]
    # Fix the output positions of the first t names. They have i
    # descents. Exactly b unused positions precede the last of these.
    mass = [[sum(weights[i+j+(k < b)] * x for k, row in enumerate(first_rank(u))
                 for j, x in enumerate(row)) for b in range(u+1)] for i in range(t)]
    total = 0
    for h, row in enumerate(first_rank(t)):
        # Reversing those t positions puts their last entry first
        # and replaces i descents by t-1-i.
        for b in range(u+1):
            choices = comb(h+b, h) * comb(s-1-h-b, t-h-1)
            total += choices * sum(x * mass[t-1-i][b]**2 for i, x in enumerate(row))
    return F(total * factorial(s), factorial(u) * (1 << (2*r*s))) - 1


def input_moment_bound(t: int, u: int, r: int) -> F:
    """Second moment bound after randomizing both incoming packets."""
    if min(t, u) < 1:
        raise ValueError("need two nonempty packets")
    ratios = [x for _, x in likelihoods(t+u, r)]
    # Ignore only the single comparison across the cut.
    hi, lo = (sum(x*y*ratios[i+j+k] for i, x in enumerate(eulerian(t))
                  for j, y in enumerate(eulerian(u))) / (factorial(t)*factorial(u))
              for k in (0, 1))
    return 1 + (1-lo)*(hi-1)


@lru_cache(maxsize=64)
def packet_factors(t: int, u: int, r: int) -> Tuple[F, F]:
    """Squared operator norm bounds on constants and on centered, unsigned inputs."""
    if min(t, u) < 17:
        raise ValueError("the dimension estimate here requires at least 17 cards per packet")
    raw = local_chi2(t+u, r)
    constant = min(input_moment_bound(t, u, r), 1+raw)
    first, second = one_packet_chi2(t, u, r), one_packet_chi2(u, t, r)
    # Subtract the two orthogonal averages by inclusion-exclusion.
    # Apply packet_operator_avg on whichever packet is larger.
    mixed = raw - first - second + constant - 1
    centered = max(first/(t-1), second/(u-1), mixed/(max(t, u)-1))
    return constant, centered


def sign_mass(s: int, t: int, r: int) -> F:
    """L1 bound for the sign projection on t consecutive output slots."""
    if not 2 <= t <= s:
        raise ValueError("need at least two slots inside the pile")
    rare = prod(F(2, s-2*i-1) for i in range(t//2))
    return min(F(1), rare * likelihoods(s, r)[0][1])


@lru_cache(maxsize=64)
def input_sign_sq(s: int, r: int) -> F:
    """Squared sign projection bound for any first or last packet of size ≥ 6.

    The swaps (0,1) and (3,4) give a second difference or cancel.
    When all three weights vanish the comparison holds automatically.
    """
    if s < 6:
        raise ValueError("the two swaps need a six-card packet")
    w = [x for _, x in gsr_weights(s, r)]
    ratios = (F(abs(x-2*y+z), x+2*y+z) for x, y, z in zip(w, w[1:], w[2:])
              if x+2*y+z)
    return (1+local_chi2(s, r)) * max(ratios, default=F(0))**2


@lru_cache(maxsize=128)
def middle_error(top: int, bottom: int, take: int, middle: int, last: int) -> F:
    """TV cost of substituting uniform middle piles, after the final passes.

    Swap the last take of the top pile with the first take of the
    bottom pile. Both new piles put the top source first.
    """
    a, b = packet_factors(top-take, take, last)
    c, d = packet_factors(take, bottom-take, last)
    raw = independent_chi2((top, bottom), middle)
    folded = packet_moment(top, top-take, middle)*packet_moment(bottom, take, middle)-1
    square = a*c*folded + max(a*d, b*c, b*d)*(raw-folded)
    # The sign terms have orthogonal outputs. If the last passes
    # already absorb them, no separate L1 allowance is needed.
    if input_sign_sq(top, last) <= b and input_sign_sq(bottom, last) <= d:
        return min(F(1), sqrt_upper(square) / 2)
    # Otherwise use the earlier estimate on the middle piles.
    packets = [(top, top-take), (top, take), (bottom, take), (bottom, bottom-take)]
    signs = sum(2**i * sign_mass(s, t, middle) for i, (s, t) in enumerate(packets))
    return min(F(1), (sqrt_upper(square) + signs) / 2)


@lru_cache(maxsize=128)
def marginal_middle_error(top: int, bottom: int, take: int,
                          middle: Tuple[int, int], last: int) -> F:
    """Keep both destination marginals in MomentBound.tensor_marginals.

    After the exchange the first destination sees the two ordered
    prefixes. The second sees the suffixes, counted by reversal.
    """
    def factors(t, u):
        w, z = packet_factors(t, u, last)
        z = max(z, input_sign_sq(t+u, last))
        return max(w, z), z

    w, z = factors(top-take, take)
    v, y = factors(take, bottom-take)
    a, b = middle
    raw = (1+local_chi2(top, a)) * (1+local_chi2(bottom, b)) - 1
    common = packet_moment(top, top-take, a) * packet_moment(bottom, take, b) - 1
    first = (packet_moment(top, top-take, a, ordered=True) *
             packet_moment(bottom, take, b, ordered=True)) - 1
    second = (packet_moment(top, take, a, ordered=True) *
              packet_moment(bottom, bottom-take, b, ordered=True)) - 1
    square = z * (y*raw + (v-y)*first) + (w-z) * (y*second + (v-y)*common)
    return min(F(1), sqrt_upper(square)/2)
