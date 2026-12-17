"""Projected single-card TV exclusion for the riffle family (H3).

Exact-rational demonstration of the certified lower bound proved in
``Shufflemath/FiniteDeck/ProjectionTVExclusion.lean``:

    TV(t-pass riffle, uniform)  >=  (1/2) * sum_y | (M^t)[x, y] - 1/s |

for every start position ``x``, where ``M`` is the single-riffle closed-form
position kernel

    M[x, y] = C(x, y) / 2**(x+1) + C(s-1-x, s-1-y) / 2**(s-x)

(``math.comb`` zero-semantics absorb the out-of-range branches, exactly as
``Nat.choose`` does in the Lean statement).  This is the data-processing
inequality applied to the "where did the card at position ``x`` end up?"
observation: the single-card position marginal of the deck law can be no closer
to uniform than the deck law itself, and the uniform position marginal is
uniform (the factorial-free crux of the Lean module).

The bound is a *necessary* condition: it excludes a complete protocol whose
certified marginal already exceeds the target ``eps``, using only the ``s x s``
matrix ``M^t`` — never the ``s!`` permutations.  It is weaker than full-deck
TV (data processing only loses information) but it scales to deck sizes where
full-deck TV is intractable, and it is deck-size-robust: the per-pass halving
is governed by local binomial structure, not the total deck size.

Caveat (carried from the Lean module): single-card marginals cannot detect
full-deck mixing (a cyclic rotation has uniform marginals but TV ``1 -
1/(N-1)!``), so this is an exclusion / lower-bound-relaxation device, not a
complete mixing certificate.  Pruning a *partial* protocol during search needs
the infimum over legal continuations, not this per-law bound.

All arithmetic is exact (:class:`fractions.Fraction`); no floating decisions.

Contents
--------
* :func:`riffle_position_kernel` — the single-riffle position kernel ``M``.
* :func:`riffle_kernel_pow` — ``M^t`` by repeated squaring.
* :func:`marginal_tv_lower_bound` — ``max_x (1/2) sum_y |(M^t)[x,y] - 1/s|``.
* :func:`projected_pass_exclusion` — minimum riffle count certified infeasible
  at a given ``eps`` (the smallest ``t`` whose bound still exceeds ``eps``).
"""
from __future__ import annotations

from fractions import Fraction
from math import comb
from typing import List


def _matrix_identity(s: int) -> List[List[Fraction]]:
    return [[Fraction(int(i == j)) for j in range(s)] for i in range(s)]


def _matmul(a: List[List[Fraction]], b: List[List[Fraction]], s: int) -> List[List[Fraction]]:
    return [[sum(a[i][k] * b[k][j] for k in range(s)) for j in range(s)] for i in range(s)]


def riffle_position_kernel(s: int) -> List[List[Fraction]]:
    """Single-riffle position kernel ``M[x, y]``, exact rationals.

    ``M[x, y] = C(x, y) / 2**(x+1) + C(s-1-x, s-1-y) / 2**(s-x)``, with
    ``comb`` returning 0 for out-of-range arguments (mirroring ``Nat.choose``).
    Every row sums to 1.
    """
    if s <= 0:
        raise ValueError("deck size must be positive")
    m = [[Fraction(0)] * s for _ in range(s)]
    for x in range(s):
        for y in range(s):
            term1 = Fraction(comb(x, y)) / Fraction(2) ** (x + 1)
            term2 = Fraction(comb(s - 1 - x, s - 1 - y)) / Fraction(2) ** (s - x)
            m[x][y] = term1 + term2
    return m


def riffle_kernel_pow(s: int, t: int) -> List[List[Fraction]]:
    """``M^t`` by repeated squaring, exact rationals."""
    if t < 0:
        raise ValueError("pass count must be nonnegative")
    result = _matrix_identity(s)
    base = riffle_position_kernel(s)
    while t > 0:
        if t & 1:
            result = _matmul(result, base, s)
        base = _matmul(base, base, s)
        t >>= 1
    return result


def marginal_tv_lower_bound(s: int, t: int) -> Fraction:
    """Strongest certified bound ``max_x (1/2) sum_y |(M^t)[x,y] - 1/s|``.

    A lower bound on ``TV(t-pass riffle, uniform)`` from the single-card
    position marginals alone (the ``ProjectionTVExclusion`` box).
    """
    mt = riffle_kernel_pow(s, t)
    inv_s = Fraction(1, s)
    half = Fraction(1, 2)
    best = Fraction(0)
    for x in range(s):
        acc = sum((abs(mt[x][y] - inv_s) for y in range(s)), Fraction(0))
        best = max(best, half * acc)
    return best


def projected_pass_exclusion(s: int, eps: Fraction, max_t: int = 64) -> int:
    """Smallest ``t`` whose certified marginal bound still exceeds ``eps``.

    Returns the largest pass count certified INFEASIBLE at threshold ``eps``
    (i.e. one more than the smallest feasible pass count the bound can see);
    ``0`` if even ``t = 0`` is feasible.  Because the bound halves each pass,
    this is the certified minimum riffle count the projected evaluator can
    demand for TV ``<= eps`` on a deck of size ``s``.
    """
    if eps <= 0:
        raise ValueError("eps must be positive")
    last_infeasible = 0
    for t in range(0, max_t + 1):
        if marginal_tv_lower_bound(s, t) > eps:
            last_infeasible = t
        else:
            break
    return last_infeasible


def main() -> None:
    print("=== certified marginal bound max_x (1/2) sum_y |(M^t)[x,y] - 1/s| ===")
    eps_list = [Fraction(1, 100), Fraction(1, 1000)]
    for s in (4, 5, 6, 8):
        print(f"\n  deck size s={s}:")
        mt = _matrix_identity(s)
        m = riffle_position_kernel(s)
        for t in range(0, 13):
            if t > 0:
                mt = _matmul(mt, m, s)
            inv_s = Fraction(1, s)
            half = Fraction(1, 2)
            bounds = [half * sum((abs(mt[x][y] - inv_s) for y in range(s)), Fraction(0))
                      for x in range(s)]
            maxb = max(bounds)
            marks = "; ".join(
                (f"> {e} REJECT" if maxb > e else f"<= {e} pass") for e in eps_list
            )
            print(f"    t={t:2d}: max bound = {float(maxb):.6f} ({maxb})  | {marks}")
        print(f"    certified minimum passes: "
              f"eps=1/100 -> {projected_pass_exclusion(s, Fraction(1, 100)) + 1}, "
              f"eps=1/1000 -> {projected_pass_exclusion(s, Fraction(1, 1000)) + 1}")


if __name__ == "__main__":
    main()