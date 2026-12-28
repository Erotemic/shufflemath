"""Exact all-size certificate for the 50-card recursive draw rule.

Run from the repository root. See
docs/planning/proof-strategies/2026-12-27-recursive-pools.md.
"""
from fractions import Fraction as F
from math import ceil, comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from experiments.human_shuffle.pool_bounds import merge_seconds, split_mass
from experiments.human_shuffle.probability import eulerian, sqrt_upper


def linear_product(factors):
    """Coefficients in ascending order of the product of a*x+b."""
    row = [1]
    for a, b in factors:
        row = [a*y + b*z for y, z in zip([0] + row, row + [0])]
    return row


def ideal_limits():
    """Upper bounds for 1+chi-square, uniform over every deck size."""
    # The one-draw argument is geometric, with the smallest split at 51.
    assert 1 / (1 - F(4, 3 * 50**2)) <= 1 + F(1, 1800)
    bounds = [F(1), 1 + F(1, 1800)]
    leaves = (F(1),) * 26
    small = [merge_seconds(a, b, a-1, a-1, leaves, leaves, 25)
             for a, b in [(25, 26), (26, 26)]]
    for d in range(2, 26):
        bound = max(row[d] for row in small)
        for a, b in [(26, 27), (27, 27)]:
            # The child sizes are x+a and x+b, x >= 0. Multiply by
            # (x+a)_d (x+b)_d, where subscripts denote falling powers.
            den = linear_product((1, s-i) for s in (a, b) for i in range(d))
            fixed = [F()] * (2*d+1)
            diagonal = [F()] * (2*d+1)
            for j in range(d+1):
                coeffs = linear_product(
                    [(2, a+b-i) for i in range(d)] +
                    [(1, a-i) for i in range(j, d)] +
                    [(1, b-i) for i in range(d-j, d)])
                weight = split_mass(25, 25, d, j)**2 / comb(d, j)
                if j in (0, d):
                    target = diagonal
                else:
                    target = fixed
                    weight *= bounds[j] * bounds[d-j]
                for i, c in enumerate(coeffs):
                    target[i] += weight * c
            # Need bound * (den - diagonal) >= fixed coefficient by coefficient.
            for x, y, z in zip(den, diagonal, fixed):
                assert x > y
                bound = max(bound, z / (x-y))
        bounds.append(F(ceil(bound * 10**6), 10**6))
    return bounds


def check_gsr_decay():
    """For all s <= 50 and A >= 2^14, chi-square <= 11000 / A^2."""
    base = 2**14
    for s in range(2, 51):
        # Clear s! A^(2s) and expand in x = A - base.
        rhs = [factorial(s) * (comb(2*s, i) * base**(2*s-i) +
               (11000 * comb(2*s-2, i) * base**(2*s-2-i) if i <= 2*s-2 else 0))
               for i in range(2*s+1)]
        for d, count in enumerate(eulerian(s)):
            squared = linear_product([(1, base+i-d) for i in range(s)] * 2)
            for i, c in enumerate(squared):
                rhs[i] -= count * c
        assert min(rhs) >= 0


def guarantees():
    check_gsr_decay()
    bounds = ideal_limits()
    for d, target in [(7, F(1, 10)), (25, F(1, 3))]:
        # At most 8*d*4^j queries with 14+j passes per pile.
        budget = F(8 * d * 11000, 4**14)
        upper = (sqrt_upper(bounds[d] - 1) + sqrt_upper(budget / (1-budget))) / 2
        assert upper <= target
        yield d, bounds[d], upper


if __name__ == "__main__":
    for draws, moment, upper in guarantees():
        print(f"{draws} draws, ideal second moment <= {moment}, "
              f"total TV <= {ceil(upper*10**6) / 10**6:.6f}")
