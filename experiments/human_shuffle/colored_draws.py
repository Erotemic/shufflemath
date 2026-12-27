"""Joint bounds for one or two draw piles after two balanced routes.

Paper proof and rational arithmetic. See docs/planning/proof-strategies/2026-12-27-colored-draws.md.
The order of every observed card matters. Treat the unobserved piles as one color.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, factorial, perm
from typing import Tuple

from .plancherel import h_exact, trace_upper
from .probability import gsr_weights, independent_chi2, local_chi2, position_counts, sqrt_upper
from .two_sided import (dealt_square_variance, descent_expansion, descent_square_variance,
                        junction_variance)


def _up(x: F) -> F:
    """Keep rational sums small, including high powers of table probabilities."""
    scale = 10**30
    return F(ceil(x * scale), scale)


@lru_cache(maxsize=32)
def high_degree_chi2(piles: int, cell: int) -> F:
    """Degrees >= 3 in the squared Hilbert-Schmidt norm of two full ideal routes.

    For a cutoff k <= n/2 every remaining shape has first row <= n-k.
    Bound each hook by the number of boxes to its right plus the pile
    count. Concentrate the row lengths in (n-k,k) to bound their product.
    """
    p, s = piles, piles * cell
    n = p * s
    if p < 2 or cell < 1:
        raise ValueError("need at least two piles with positive cells")
    traces = trace_upper((s,) * p, ((cell,) * p,) * p, n)
    small = h_exact(p, cell, cell, min(10, n // 2))
    total = F(factorial(n) * factorial(cell)**(p*p), factorial(s)**(2*p))
    best, partial = total**2, F(0)
    for k in range(3, n // 2 + 1):
        dim = F(factorial(n) * factorial(p - 1)**2, factorial(n - k + p - 1) * factorial(k + p - 1))
        best = min(best, partial + total**2 / dim)
        if k < len(small):
            h = small[k]
        else:
            # Young branching gives at least C(j,k) copies per lower tableau
            # whenever j <= n-k. Never invert traces beyond degree n/2.
            h = min((traces[j] - 1) / comb(j, k) for j in range(k, n - k + 1))
        partial += _up(comb(n, k) * h**2)
        if partial >= best:
            break
    return _up(best)


def pair_chi2(piles: int, cell: int, observed: int) -> F:
    """Exact degree-two contribution after merging unobserved piles."""
    p, s = piles, piles * cell
    if p < 2 or not 1 <= observed <= p or cell < 1:
        raise ValueError("invalid margins")
    n = p * s
    rest = n - observed * s
    same = F(s - 1, n - 1)
    second = F(observed * s * (s - 1), n * (n - 1))
    if rest:
        second += F(rest * (rest - 1), n * (n - 1)) * F(s - 1, rest - 1)**2
    retained = (second - same**2) / (same * (1 - same))
    eigenvalue = F(cell - 1, s - 1) - F(cell, s)
    return n * (n - 3) // 2 * eigenvalue**4 * retained


@lru_cache(maxsize=64)
def color_ratios(s: int, colors: int) -> Tuple[F, F]:
    """Upper bounds on invariant dimension / dimension, standard and higher.

    With at most three colors a semistandard tableau of fixed weight
    is determined by the number of twos in row two.
    """
    if s < 2 or colors not in (2, 3):
        raise ValueError("need s >= 2 and two or three colors")
    higher = F(0)
    for c in range(s // 3 + 1 if colors == 3 else 1):
        for b in range(max(c, 2 - c), (s - c) // 2 + 1):
            a = s - b - c
            dim = (factorial(s) * (a-b+1) * (a-c+2) * (b-c+1)
                   // (factorial(a+2) * factorial(b+1) * factorial(c)))
            higher = max(higher, F(b-c+1 if colors == 3 else 1, dim))
    return min(F(1), F(colors-1, s-1)), min(F(1), higher)


@lru_cache(maxsize=128)
def source_variances(s: int, passes: int, colors: int) -> Tuple[F, F]:
    """Mean conditional chi-square bounds under exchangeable output colors.

    The second entry averages an independent fair reversal of the output
    positions. Both omit the constant component.
    """
    standard, higher = color_ratios(s, colors)
    counts = position_counts(s, passes)
    weights = gsr_weights(s, passes)
    den = 1 << (s * passes)

    def projected(reverse):
        def sym(x, y):
            return x + y if reverse else 2*x
        one = F((s - 1) * sum((s * sym(a, b) - 2*den)**2
                              for row, back in zip(counts, reversed(counts))
                              for a, b in zip(row, back)), (2*s*den)**2)
        full = F(factorial(s) * sum(m * sym(w, v)**2 for (m, w), (_, v) in
                                   zip(weights, reversed(weights))), (2*den)**2) - 1
        return _up(standard * one + higher * (full - one))
    return projected(False), projected(True)


@lru_cache(maxsize=128)
def domination(margins: Tuple[int, ...], draws: int) -> F:
    """Maximum word likelihood ratio without replacement versus iid colors.

    Each successive occurrence of color j contributes the next factor
    from 1, (m_j-1)/m_j, ... . The largest factors respect these prefixes.
    """
    s = sum(margins)
    if not margins or min(margins) <= 0 or not 0 <= draws <= s:
        raise ValueError("invalid sample sizes")
    factors = sorted((F(k, m) for m in margins for k in range(1, m+1)), reverse=True)
    ratio = F(s**draws, perm(s, draws))
    for factor in factors[:draws]:
        ratio *= factor
    return ratio


@lru_cache(maxsize=128)
def first_layer(piles: int, margins: Tuple[int, ...], passes: int) -> Tuple[F, F]:
    """Bound source chi-square before and after forgetting the middle color words."""
    p, s = piles, sum(margins)
    if p < 2 or s % p:
        raise ValueError("the source must send equal cells to every middle pile")
    cell = s // p
    full = local_chi2(s, passes)
    raw, even = source_variances(s, passes, len(margins))
    factors = [_up(domination(margins, j * cell)**p) for j in range(p+1)]
    extra = F(0)
    for j in range(2, p+1):
        # For any subset expose t source rows jointly and bound the other
        # j-t rows by unprojected chi-square. No independence of rows.
        moment = min(factors[t] * raw**t * full**(j-t) for t in range(j+1))
        extra += _up(comb(p, j) * moment)
    return (_up(p * min(full, factors[1] * raw) + extra),
            _up(p * min(full, factors[1] * even) + extra))


@lru_cache(maxsize=128)
def middle_layer(piles: int, margins: Tuple[int, ...], passes: int) -> Tuple[F, F]:
    """Middle chi-square after observing colors, and after observing only cell counts."""
    s = sum(margins)
    if piles < 2 or s % piles or not margins or min(margins) < 1 or passes < 1:
        raise ValueError("invalid middle pile margins")
    slices = (s // piles,) * piles
    coeff, tail = descent_expansion(s, passes)
    unit = F(s, 2**(passes+1))**2

    def power(before, variance):
        linear = unit * junction_variance(before, margins)
        quad = coeff**2 * variance
        # Reversing the input respects both partitions of input positions.
        # The projected linear and quadratic terms remain orthogonal.
        norm = sqrt_upper(linear + quad) + sqrt_upper(tail)
        return _up((1 + min(local_chi2(s, passes), norm**2))**piles - 1)
    return (power((1,) * s, dealt_square_variance(margins)),
            power(slices, descent_square_variance(slices)))


@dataclass(frozen=True)
class DrawCertificate:
    """Bounds on ideal TV, half RMS of both single errors together,
    TV of the cross term, and half RMS of the final order error.
    """
    ideal: F
    singles: F
    interaction: F
    finish: F

    @property
    def finite(self) -> F:
        """Distance to this route with perfect local shuffles."""
        # Conditional on the named output sets, final ordering errors have
        # mean zero. Combine their variance with the two single-layer errors.
        factor = 1 + 4 * self.finish**2
        joined = sqrt_upper(self.singles**2 * factor + self.finish**2)
        # The interaction is measured in L1. Multiplying by a conditional
        # density preserves this norm by nonnegativity and normalization.
        return min(F(1), self.singles + self.interaction + self.finish,
                   joined + self.interaction)

    @property
    def upper(self) -> F:
        """Distance to drawing in order from a uniform whole deck."""
        return min(F(1), self.ideal + self.finite)


def draw_certificate(piles: int, cell: int, observed: int, first: int, middle: int, last: int) -> DrawCertificate:
    """Certify the first observed * piles * cell draws, in order, from piles² * cell cards."""
    p, s = piles, piles * cell
    if cell < 1 or not 1 <= observed <= 2 or observed >= p or min(first, middle, last) < 1:
        raise ValueError("need one or two output piles, a reserve, and positive cells and pass counts")
    margins = (cell,) * observed + (s - observed*cell,)
    high = high_degree_chi2(p, cell)
    low = pair_chi2(p, cell, observed)
    source, averaged = first_layer(p, margins, first)
    colors, counts = middle_layer(p, margins, middle)
    return DrawCertificate(sqrt_upper(low + high) / 2, sqrt_upper(averaged + counts) / 2,
                           sqrt_upper(source * colors) / 2, sqrt_upper(independent_chi2((s,) * observed, last)) / 2)
