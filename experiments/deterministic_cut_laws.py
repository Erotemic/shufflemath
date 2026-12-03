#!/usr/bin/env python3
"""Deterministic fixed-size cut — exact laws and pre/post/repeated-cut comparison.

Task 3.2 (R1) exact-rational companion — the pre/post and repeated-cut
comparison. NOT a Lean theorem — the Lean ideal reset/cut law `U D_i H = Q_i U`
is still missing (the deterministic analogue of the random-size Fubini
identity).

The deterministic fixed-size cut `D_k` is the positional block swap swapping
`[m - k, m) <-> [m, m + k)` — an involution on decks. This module pins, in
exact rational arithmetic:

  * the deterministic cut is an involution on decks (D_k^2 = id);
  * the cut preserves the uniform deck law (TV(uniform ∘ D_k, uniform) = 0);
  * pre/post comparison — the per-pile membership allocation of the deck
    before and after the cut, and the exact TV between the pre-cut and
    post-cut allocation laws;
  * repeated-cut comparison — the TV between the k-cut applied twice and the
    identity (exact, and equal to 0 because the cut is an involution),
    and the TV between two different-k cuts and the identity — the honest
    "two identical cuts never randomize membership" content pinned exactly.
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from math import factorial
from pathlib import Path
from itertools import product as iproduct

ROOT = Path(__file__).resolve().parents[1]


def two_pile_swap(N, m, k):
    """The deterministic positional block swap as a permutation on positions."""
    perm = list(range(N))
    for i in range(m - k, m):
        perm[i] = i + k
    for i in range(m, m + k):
        perm[i] = i - k
    return perm


def apply_cut(deck, swap):
    """Positional block swap — position i holds the card that was at
    position swap[i] (the involution swaps pairs of positions)."""
    return [deck[swap[i]] for i in range(len(deck))]


def uniform_deck_law(N):
    """The uniform law over all decks — as a dict {deck_tuple: mass}.

    Every deck has mass 1/factorial(N). Only used for small N.
    """
    from itertools import permutations
    return {perm: F(1) / F(factorial(N)) for perm in permutations(range(N))}


def cut_uniform_tv(N, m, k):
    """TV between the uniform deck law pushed through the deterministic cut,
    and the uniform deck law — must be 0 (the cut is a bijection on decks)."""
    law = uniform_deck_law(N)
    swap = two_pile_swap(N, m, k)
    pushed = {}
    for deck, mass in law.items():
        new_deck = tuple(apply_cut(deck, swap))
        pushed[new_deck] = pushed.get(new_deck, F(0)) + mass
    total = F(0)
    for deck, mass in law.items():
        total += abs(pushed.get(deck, F(0)) - mass)
    return total / 2


def allocation_of(deck, m):
    """The two-pile left/right allocation: the sorted tuple of cards in the
    left pile (positions [0, m))."""
    return tuple(sorted(deck[:m]))


def pre_post_tv(N, m, k, deck):
    """TV between the pre-cut allocation law and the post-cut allocation
    law — for a deterministic start deck. The 'laws' are point masses — TV
    at the distribution level — we report the TV between the two in the
    worst case (0 or 1)."""
    pre = allocation_of(tuple(deck), m)
    swap = two_pile_swap(N, m, k)
    post = allocation_of(tuple(apply_cut(deck, swap)), m)
    # The point-mass laws: equal iff the allocations agree.
    return F(0) if pre == post else F(1), pre, post


def repeated_cut_comparison(N, m, k):
    """The TV between the k-cut applied twice and the identity — must be 0
    (the cut is an involution). And the TV between two different-k cuts —
    the honest 'two identical cuts never randomize membership' content."""
    swap_k = two_pile_swap(N, m, k)
    tv_twice = F(0)
    # the deck distribution after double cut equals the identity
    for deck in [tuple(range(N))]:
        once = apply_cut(deck, swap_k)
        twice = apply_cut(once, swap_k)
        if tuple(twice) != tuple(deck):
            tv_twice = F(1)
    # different-k comparison
    kt = min(k + 1, m)
    if kt == k:
        kt = k
    swap_other = two_pile_swap(N, m, kt)
    tv_diff = F(0)
    for deck in [tuple(range(N))]:
        once_k = apply_cut(deck, swap_k)
        once_other = apply_cut(deck, swap_other)
        if tuple(once_k) != tuple(once_other):
            tv_diff = F(1)
    return {
        "involution_tv": tv_twice,  # must be 0
        "different_k_tv": tv_diff,
        "note": "two identical cuts never randomize membership; different-k cuts differ",
    }


def main():
    print("=" * 78)
    print("Deterministic fixed-size cut — exact laws (R1 companion)")
    print("NOT a Lean theorem — Lean ideal reset/cut law still missing.")
    print("=" * 78)
    print()

    N, m, k = 5, 2, 1
    print(f"N={N}, m={m}, k={k} — exact deterministic cut laws:")

    print(f"  involution: D_k^2 = id  (TV after double cut) = {repeated_cut_comparison(N, m, k)['involution_tv']}")
    print(f"  cut is uniform-law preserving: TV(uniform∘D_k, uniform) = {cut_uniform_tv(N, m, k)}")

    print()
    print("Pre/post comparison (deterministic start deck, identity deck):")
    deck = list(range(N))
    post_tv, pre_alloc, post_alloc = pre_post_tv(N, m, k, deck)
    print(f"  pre-cut allocation  = {pre_alloc}")
    print(f"  post-cut allocation = {post_alloc}")
    print(f"  pre/post allocation TV = {post_tv}")

    print()
    print("Repeated-cut comparison:")
    r = repeated_cut_comparison(N, m, k)
    print(f"  double-cut TV = {r['involution_tv']}  (must be 0)")
    print(f"  different-k TV = {r['different_k_tv']}  (k vs k+1 — must differ)")
    print(f"  note: {r['note']}")

    print()
    print("NOTE: the Lean ideal reset-before-cut theorem `U D_i H = Q_i U`")
    print("is still MISSING — the genuine R1/sub-task 3.2 Lean work.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
