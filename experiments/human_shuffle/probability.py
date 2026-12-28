"""Exact GSR masses and product bounds. Independent of scripts, timing and search."""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from math import ceil, comb, factorial, isqrt, prod
from operator import mul
from typing import Sequence, Tuple


@lru_cache(maxsize=None)
def eulerian(n: int) -> Tuple[int, ...]:
    """Eulerian numbers ``A(n, d)``, d = 0..n-1 (``A(0) = (1,)``)."""
    if n < 0:
        raise ValueError("negative deck size")
    row = [1]
    for s in range(2, n + 1):
        row = [(k + 1) * (row[k] if k < len(row) else 0) + (s - k) * (row[k - 1] if k else 0) for k in range(s)]
    return tuple(row)


def choose(n: int, k: int) -> int:
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(maxsize=512)
def gsr_weights(s: int, r: int) -> Tuple[Tuple[int, int], ...]:
    """(number of orders, mass numerator) indexed by inverse descents.

    Common denominator 2**(r*s). Zero-mass classes are retained so the
    same index can be used across pass counts and mixtures.
    """
    if s < 0 or r < 0:
        raise ValueError("size and pass count must be nonnegative")
    return tuple((count, choose((1 << r) + s - 1 - d, s)) for d, count in enumerate(eulerian(s)))


@lru_cache(maxsize=512)
def likelihoods(s: int, r: int) -> Tuple[Tuple[int, Fraction], ...]:
    """As gsr_weights with the likelihood ratio relative to the uniform law."""
    f = factorial(s)
    return tuple((count, Fraction(w * f, 1 << (s * r))) for count, w in gsr_weights(s, r))


@lru_cache(maxsize=512)
def joint_tv(s: int, t: int, r: int, u: int) -> Fraction:
    """TV of two independent GSR batches against two uniform local orders."""
    left, right = gsr_weights(s, r), gsr_weights(t, u)
    orders = factorial(s) * factorial(t)
    words = 1 << (r*s + u*t)
    excess = sum(c*d * abs(orders*x*y - words) for c, x in left for d, y in right)
    return Fraction(excess, 2 * orders * words)


@lru_cache(maxsize=None)
def local_chi2(s: int, r: int) -> Fraction:
    """Exact chi-square of r-pass forward GSR (a = 2**r words) vs uniform.

    Eulerian-mass form of ``s! * sum_d A(s,d) C(a+s-1-d, s)^2 / a^(2s) - 1``
    (s! cancels the inversion normalization; inversion preserves chi-square).
    """
    total = sum(count * w**2 for count, w in gsr_weights(s, r))
    return Fraction(factorial(s) * total, 1 << (2 * r * s)) - 1


def independent_chi2(sizes: Sequence[int], r: int) -> Fraction:
    """Divergence of independent local GSR permutations from independent uniform ones."""
    return prod((1 + local_chi2(s, r) for s in sizes), start=Fraction(1)) - 1


def chi2_feasible(chi2: Fraction, eps: Fraction) -> bool:
    """Exact test for the bound ``TV <= 1/2 sqrt(chi2) <= eps``.

    Never takes a square root: ``1/2 sqrt(chi2) <= eps  <=>  chi2 <= 4 eps^2``
    in exact rational arithmetic.
    """
    return chi2 <= 4 * eps * eps


def sqrt_upper(x: Fraction, scale: int = 1 << 60) -> Fraction:
    """Least multiple of 1/scale whose square is at least x, rounded upwards."""
    if x < 0 or scale < 1:
        raise ValueError("need nonnegative radicand and positive scale")
    if not x:
        return Fraction(0)
    # Round up *before* the integer root. Flooring here can make a value
    # just above a perfect square look exactly square.
    return Fraction(1 + isqrt(ceil(x * scale**2) - 1), scale)


@lru_cache(maxsize=None)
def position_counts(s: int, r: int) -> Tuple[Tuple[int, ...], ...]:
    """2^(s r) P(place i receives card j) for r riffles, as integers."""
    if s < 1 or r < 0:
        raise ValueError("need a positive pile and nonnegative pass count")
    if r == 0:
        return tuple(tuple(int(i == j) for j in range(s)) for i in range(s))
    if r > 1:
        previous, one = position_counts(s, r - 1), tuple(zip(*position_counts(s, 1)))
        return tuple(tuple(sum(map(mul, row, col)) for col in one) for row in previous)
    out = [[0] * s for _ in range(s)]
    for i in range(s):      # by the last coin word: z equal letters above i, or z below
        for z in range(i + 1):
            out[i][z] += comb(i, z) << (s - 1 - i)
        for z in range(s - i):
            out[i][i + z] += comb(s - 1 - i, z) << i
    return tuple(map(tuple, out))
