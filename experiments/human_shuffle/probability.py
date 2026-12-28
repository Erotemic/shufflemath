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
def neighbour_tail(n: int, k: int) -> Fraction:
    """Uniform chance at least k original directed adjacencies survive.

    Gluing j specified edges leaves (n-j)! orders, even for overlapping
    edges. Binomial inversion turns these counts into a tail probability.
    """
    if n < 1 or k < 0:
        raise ValueError("need a positive deck and a nonnegative threshold")
    if k == 0:
        return Fraction(1)
    # C(n-1,j) (n-j)! / n! = (n-j)/(n j!). Use n! as denominator.
    total, scale = 0, 1
    for j in range(n-1, k-1, -1):
        term = comb(j-1, k-1)*(n-j)*scale
        total += term if (j-k) % 2 == 0 else -term
        scale *= j
    return Fraction(total, factorial(n))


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


@lru_cache(maxsize=128)
def summation_weights(size: int, alphabet: int) -> Tuple[int, ...]:
    """Sum a degree < size polynomial on range(alphabet) from its first values."""
    if size < 1 or alphabet < 0:
        raise ValueError("need a positive degree bound and a nonnegative range")
    if alphabet <= size:
        return (1,) * alphabet
    # Sum the Newton basis binom(v, k), then expand each forward
    # difference at 0 as a linear combination of the first size values.
    return tuple(sum((-1)**(k-j) * comb(k, j) * comb(alphabet, k+1)
                     for k in range(j, size)) for j in range(size))


@lru_cache(maxsize=512)
def prefix_hits(size: int, marked: int, take: int, passes: int) -> Tuple[int, ...]:
    """Count forward GSR words by input-prefix cards in an output prefix.

    Mark the first marked cards of a pile of size size. Entry k counts
    words putting k marks in the first take positions after passes riffles.
    The common denominator is 2**(size * passes). No iteration over all
    2**passes labels is necessary. See the two-swap lower bound note.
    """
    if not (0 <= marked <= size and 0 <= take <= size and passes >= 0):
        raise ValueError("need two prefixes inside the pile and nonnegative passes")
    a = 1 << passes
    counts = [0] * (take+1)
    if not marked or not take or not passes:
        counts[min(take, marked)] = a**size
        return tuple(counts)
    weights = summation_weights(size, a)
    for i in range(size):
        # In the stable sort of the output digits, position i has
        # rank marked-1. Earlier ties precede it, later ties follow it.
        for left in range(max(0, marked-(size-i)), min(i+1, marked)):
            right = marked-1-left
            ways = sum(w * (v+1)**left * (a-1-v)**(i-left)
                       * v**right * (a-v)**(size-1-i-right)
                       for v, w in enumerate(weights))
            if i < take:
                # The pivot and every mark to its left are observed.
                factor = ways * comb(i, left)
                for k in range(min(right, take-i-1)+1):
                    counts[left+1+k] += factor * comb(take-i-1, k) * comb(size-take, right-k)
            else:
                factor = ways * comb(size-1-i, right)
                for k in range(min(left, take)+1):
                    counts[k] += factor * comb(take, k) * comb(i-take, left-k)
    if sum(counts) != a**size or min(counts) < 0:
        raise ArithmeticError("invalid prefix hit counts")
    return tuple(counts)
