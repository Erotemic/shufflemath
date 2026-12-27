"""Finite sampling and TV bounds for partial observations, independent of handling prices."""
from __future__ import annotations

from fractions import Fraction
from itertools import count
from math import factorial, prod
from typing import Callable, Sequence, Tuple

from .probability import chi2_feasible, independent_chi2, sqrt_upper

Table = Tuple[Tuple[int, ...], ...]


def table_probability(table: Table) -> Fraction:
    """Mass under uniform allocation with the given row and column sums.

    The last column may be a single unordered reserve of any size.
    """
    if not table or not table[0] or any(len(row) != len(table[0]) for row in table):
        raise ValueError("need a nonempty rectangular table")
    if any(not isinstance(x, int) or x < 0 for row in table for x in row):
        raise ValueError("counts must be nonnegative integers")
    rows = prod(factorial(sum(row)) for row in table)
    columns = prod(factorial(sum(col)) for col in zip(*table))
    cells = prod(factorial(x) for row in table for x in row)
    return Fraction(rows * columns, cells * factorial(sum(map(sum, table))))


def sample_table(sources: Sequence[int], columns: Sequence[int], randbelow: Callable[[int], int]) -> Table:
    """Exact for independent uniform integers in range(bound). No named cards are read.

    Draw only the first d-1 columns. The last follows from the margins.
    """
    if not sources or not columns or min(*sources, *columns) < 1 or sum(sources) != sum(columns):
        raise ValueError("need positive margins with equal totals")
    remaining = list(sources)
    total = sum(remaining)
    rows = [[0] * len(columns) for _ in sources]
    for j, size in enumerate(columns[:-1]):
        for _ in range(size):
            ticket = randbelow(total)
            if not 0 <= ticket < total:
                raise ValueError("random integer outside the requested range")
            for i, left in enumerate(remaining):
                if ticket < left:
                    remaining[i] -= 1
                    rows[i][j] += 1
                    total -= 1
                    break
                ticket -= left
    return tuple((*row[:-1], left) for row, left in zip(rows, remaining))


def common_pass_bound(sizes: Sequence[int], ideal: Fraction, eps: Fraction) -> Tuple[int, Fraction]:
    """First common pass count proved by the independent chi-square product.

    Apply any fixed observation to the local permutations and additional
    independent randomness. Its ideal TV must already be bounded by 'ideal'.
    """
    if not 0 <= ideal < eps <= 1 or any(s < 1 for s in sizes):
        raise ValueError("need positive sizes and 0 <= ideal TV < epsilon <= 1")
    for r in count(1):
        noise = independent_chi2(sizes, r)
        if chi2_feasible(noise, eps - ideal):
            return r, min(eps, ideal + sqrt_upper(noise) / 2)
