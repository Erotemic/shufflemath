#!/usr/bin/env python3
"""Arbitrary-pile histogram protocol — exact named-card quotient.

The production evaluator for the C1/A1.2 histogram row of the semantic
acceptance standard: the p x c histogram table of color counts per pile,
with exact rational transitions over the quotient named-card allocation
law (colors are coarse-grained labels; the full per-card allocation is
captured by product_h choose(n_i,h,a_h) choose(n_j,h,b_h) selections).

EXACT-COMPUTATION (stdlib only, exact rationals) — NOT a Lean theorem.
The Lean layer (`fixedPairQuotientMass_eq_guardedNumeratorSum` /
`fixedPairQuotientMass_eq_kernelMassSum` and the histogram-quotient
machinery) is the authoritative theorem layer for the semantics here.

Definitions used by this module (from the semantic acceptance standard,
section 3, "General histogram computation"):

* ``table`` is a tuple of rows (one row per pile), each row a tuple of
  nonnegative column counts (one column per color).
* ``transition_row(table, i, j, k)`` — exact outgoing law after a single
  size-k exchange between piles ``i`` and ``j`` (distinct, capacities
  respected): for every outgoing profile (a, b) with sum(a) == sum(b) == k,
  0 <= a_h <= H_i,h and 0 <= b_h <= H_j,h, the weight is

      product_h [ choose(H_i,h,a_h) * choose(H_j,h,b_h) ]
      / [ choose(n_i,k) * choose(n_j,k) ]

  and the destination table is H'_i,h = H_i,h - a_h + b_h,
  H'_j,h = H_j,h - b_h + a_h, other rows unchanged. Zero-mass entries are
  omitted.  ``i == j`` or ``k > capacity`` is rejected with ``ValueError``;
  ``k == 0`` on distinct piles is accepted and yields the identity.
* ``propagate(initial, steps)`` — exact normalized law after the ordered
  sequence of ``(i, j, k)`` steps, carried state-by-state with no resets.
  Empty ``steps`` returns ``initial`` unchanged.
* ``stationary_mass(table)`` — the uniform named-card allocation pushed
  through the histogram observation:

      prod_i n_i! * prod_h c_h! / [ N! * prod_i,h H_i,h! ]

  (n_i = row sums, c_h = column totals, N = total cards).  Not uniform over
  tables — uniform over named-card allocations pushed through the
  observation.

The independent literal-card oracle in
``dev/operator_acceptance/check_semantics.py`` enumerates full decks and
small pile allocations at tiny N; this module is the production evaluator
and must not enumerate full decks at large N.
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path
from itertools import product as iproduct

ROOT = Path(__file__).resolve().parents[1]

Table = tuple  # tuple of rows; each row is a tuple of nonnegative ints


def _validate_table(table):
    if not isinstance(table, tuple):
        raise TypeError("table must be a tuple of rows")
    if len(table) == 0:
        raise ValueError("table must have at least one pile")
    rows = []
    cols = None
    for i, row in enumerate(table):
        if not isinstance(row, tuple):
            raise TypeError("table row %d must be a tuple" % i)
        for h, cell in enumerate(row):
            if not isinstance(cell, int) or isinstance(cell, bool):
                raise TypeError("table cell (%d, %d) must be an int" % (i, h))
            if cell < 0:
                raise ValueError("table cell (%d, %d) must be nonnegative" % (i, h))
        if cols is None:
            cols = len(row)
        elif len(row) != cols:
            raise ValueError("table row %d has inconsistent width" % i)
        rows.append(row)
    return tuple(rows)


def _capacities(table):
    return tuple(sum(row) for row in table)


def transition_row(table, i, j, k):
    """Exact outgoing histogram law after one size-k exchange between piles i and j.

    Returns a dict {destination_table: mass}, omitting zero-mass entries.
    Raises ValueError for invalid input (i == j, k exceeding either capacity,
    negative k, malformed table).
    """
    table = _validate_table(table)
    if not isinstance(i, int) or not isinstance(j, int):
        raise TypeError("i and j must be ints")
    if not isinstance(k, int):
        raise TypeError("k must be an int")
    p = len(table)
    if i < 0 or i >= p or j < 0 or j >= p:
        raise ValueError("i and j must index the piles")
    if i == j:
        raise ValueError("exchange requires distinct piles (i != j)")
    if k < 0:
        raise ValueError("k must be nonnegative")
    ns = _capacities(table)
    if k > ns[i]:
        raise ValueError("k=%d exceeds capacity of pile %d (%d)" % (k, i, ns[i]))
    if k > ns[j]:
        raise ValueError("k=%d exceeds capacity of pile %d (%d)" % (k, j, ns[j]))
    c = len(table[0])
    src = table[i]
    dst = table[j]
    denom = comb(ns[i], k) * comb(ns[j], k)
    if denom == 0:
        raise ValueError("choose(n, k) is 0 — invalid exchange")

    out = {}

    # Iterate over all outgoing color profiles (a, b) with sum k each:
    # a = color counts of the k cards leaving pile i; b = color counts of
    # the k cards leaving pile j.
    def profiles(h_counts, k, c):
        if c == 0:
            if k == 0:
                yield ()
            return
        first = h_counts[0]
        for a0 in range(min(first, k) + 1):
            for rest in profiles(h_counts[1:], k - a0, c - 1):
                yield (a0,) + rest

    for a in profiles(src, k, c):
        if sum(a) != k:
            continue
        for b in profiles(dst, k, c):
            if sum(b) != k:
                continue
            w = F(1)
            for h in range(c):
                w *= comb(src[h], a[h]) * comb(dst[h], b[h])
            w /= denom
            if w == 0:
                continue
            new_i = tuple(src[h] - a[h] + b[h] for h in range(c))
            new_j = tuple(dst[h] - b[h] + a[h] for h in range(c))
            row = list(table)
            row[i] = new_i
            row[j] = new_j
            new_table = tuple(row)
            out[new_table] = out.get(new_table, F(0)) + w
    return out


def _validate_initial_law(law):
    """The initial law must be normalized (total mass exactly 1) and all its
    tables must share common margins: identical pile capacities (row sums)
    and identical color totals (column sums).  Distinct tables with the same
    margins are valid; different margins are not (the tables would not be
    quotients of one named-card allocation space).  This validation runs even
    for zero steps."""
    total = sum(law.values(), F(0))
    if total != 1:
        raise ValueError(
            "initial law is not normalized (total mass %s != 1)" % (total,))
    capacities = None
    totals = None
    for t_ in law:
        caps = tuple(sum(row) for row in t_)
        tots = tuple(sum(t_[i][h] for i in range(len(t_)))
                     for h in range(len(t_[0])))
        if capacities is None:
            capacities, totals = caps, tots
        elif caps != capacities or tots != totals:
            raise ValueError(
                "initial law tables must share common margins "
                "(pile capacities %s and color totals %s); got capacities %s, "
                "color totals %s" % (capacities, totals, caps, tots))


def propagate(initial, steps):
    """Exact normalized law after the ordered sequence of (i, j, k) steps.

    Carried state-by-state (no resets, no independent-state approximation);
    empty ``steps`` returns ``initial`` unchanged. ``initial`` must be a
    dict {table: mass} with nonnegative masses, total mass exactly 1, and
    common margins (pile capacities and color totals) across all tables;
    the initial law is validated even when ``steps`` is empty.
    """
    if not isinstance(initial, dict):
        raise TypeError("initial must be a dict {table: mass}")
    law = {}
    for t, m in initial.items():
        t_ = _validate_table(t)
        m = F(m)
        if m < 0:
            raise ValueError("initial law has negative mass")
        if m > 0:
            law[t_] = law.get(t_, F(0)) + m
    _validate_initial_law(law)
    for step in steps:
        if not (isinstance(step, tuple) and len(step) == 3):
            raise TypeError("each step must be a (i, j, k) triple")
        i, j, k = step
        nxt = {}
        for t, mass in law.items():
            for t2, w in transition_row(t, i, j, k).items():
                nxt[t2] = nxt.get(t2, F(0)) + mass * w
        law = nxt
    return law


def stationary_mass(table):
    """The uniform named-card allocation pushed through the histogram observation.

    Exact closed form: [prod_i n_i! prod_h c_h!] / [N! prod_i,h H_i,h!]

    (n_i = pile sizes, c_h = color column totals, N = total cards).  Not
    uniform over tables.
    """
    table = _validate_table(table)
    p = len(table)
    c = len(table[0])
    ns = [sum(row) for row in table]
    N = sum(ns)
    totals = [sum(table[i][h] for i in range(p)) for h in range(c)]
    num = prod(factorial(n) for n in ns) * prod(factorial(t) for t in totals)
    den = factorial(N)
    for row in table:
        for cell in row:
            den *= factorial(cell)
    return F(num, den)


def main():
    print("=" * 78)
    print("Arbitrary-pile histogram protocol — exact named-card quotient")
    print("EXACT-COMPUTATION (stdlib); NOT a Lean theorem.")
    print("=" * 78)
    t = ((1, 1, 0), (0, 1, 1))
    print("example table:", t)
    print("transition_row (0,1,1):", transition_row(t, 0, 1, 1))
    print("stationary_mass:", stationary_mass(t))
    return 0


if __name__ == "__main__":
    sys.exit(main())
