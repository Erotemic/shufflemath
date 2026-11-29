#!/usr/bin/env python3
"""Exact projected pre-cut error vs full pre-cut error — toy two-pile model.

For a tiny two-pile case (N=6, m=3, both piles = 3 cards) we compute the
full pre-cut error and the projected pre-cut error (through a deterministic
cut + destination observation) EXACTLY by enumerating the within-pile laws
-- no sampling, no floats, exact rationals.

Conventions (explicitly stated):

* The within-pile finite phase is the inverse-rank (pullback) GSR law on
  each pile -- the same orientation as the Lean production model
  (`BinaryStableSort.pullLaw`), with a uniform label alphabet of a = 2**r
  symbols.  Mass of a within-pile permutation pi is
      choose(a + n - 1 - des(pi), n) / a**n,
  where des(pi) counts positions i with pi(i) > pi(i+1).
* The deck law after the phase is the pushforward of the product within-pile
  law through the pile-embedding map (left positions permuted by pi_L, right
  positions by pi_R), applied to the identity deck -- the same orientation as
  the Lean `rhoRoundFinite` / `roundEmbedMap` construction.
* The ideal pre-cut law is the uniform fiber law over the source fiber of
  the identity deck (uniform over the 36 decks with the same left-pile card
  set as the source allocation of the identity deck).
* The cut D is the deterministic boundary-swap deck: the cards at positions
  m-1 and m are exchanged (a 2-cycle, card-value transposition -- the same
  orientation as the Lean `Equiv.trans` action).
* The destination observation is the two-pile block partition; the coarse
  object is the post-cut left-pile card set (an m-subset of the N cards).

For each scenario we report:
* full pre-cut error = TV of the two deck-level laws (exact);
* projected error = TV of the two coarse (allocation) laws (exact);
* the exact two-pile product TV scalar (via literature_model_checks) as the
  certificate reference.

and check the structural contracts:
    projected <= full (tv_map_contraction through the cut),
    full == product_tv scalar (pushforward bisimulation at identity start).

The biased scenario is an explicitly stated model (independent biased-label
rank law, stable index-tiebreak) -- a sensitivity analysis, not the production
orientation.

This is exact-computation, not a Lean theorem.  It demonstrates the F.1
identity (the projected error is the exact destination-allocation TV and is
at most the full pre-cut error) and lands no new Lean theorem.
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from literature_model_checks import choose, product_tv  # noqa: E402

N = 6
M = 3  # left pile size; right pile size N - M = 3

# ---------------------------------------------------------------------
# within-pile laws
# ---------------------------------------------------------------------

def pull_law_mass(perm, a, n):
    """Mass of a within-pile permutation under the pullback GSR law."""
    des = sum(1 for i in range(n - 1) if perm[i] > perm[i + 1])
    return F(choose(a + n - 1 - des, n), a ** n)

def rank_perm_from_labels(labels, n):
    """The rank permutation from labels l: sort indices by (l(i), i) and
    return the permutation pi whose value at the rank j is the card index
    whose rank is j (stable tie-break by index)."""
    order = sorted(range(n), key=lambda i: (labels[i], i))
    return tuple(order)

def biased_rank_mass(perm, probs, n, a):
    """Mass of a within-pile permutation under the biased rank law: the sum
    over label sequences producing the permutation of the product of the label
    probabilities."""
    total = F(0)
    for bits in range(a ** n):
        labels = [(bits >> i) & 1 for i in range(n)]
        lc = tuple(labels)
        if rank_perm_from_labels(lc, n) != tuple(perm):
            continue
        w = F(1)
        for l in lc:
            w *= probs[l]
        total += w
    return total

# ---------------------------------------------------------------------
# deck-level enumeration
# ---------------------------------------------------------------------

def deck_from_perms(pl, pr):
    """The deck (position -> card) produced by within-pile permutations pi_L,
    pi_R applied to the identity deck (left positions permuted by pi_L, right
    positions by pi_R)."""
    e = [0] * N
    for i in range(M):
        e[i] = pl[i]
    for j in range(N - M):
        e[M + j] = pr[j] + M
    return tuple(e)

def pile_card_sets(deck):
    left = set()
    right = set()
    for i, card in enumerate(deck):
        (left if i < M else right).add(card)
    return (left, right)

def cut_deck(deck):
    """The deterministic boundary-swap cut: exchanges the cards at positions
    m-1 and m.  Applied as the card-value transposition (the Lean trans edit)."""
    e = list(deck)
    e[M - 1], e[M] = e[M], e[M - 1]
    return tuple(e)

def destination_left_set(deck):
    """The post-cut left-pile card set (the coarse allocation object)."""
    return frozenset(deck[:M])

# ---------------------------------------------------------------------
# scenario runner
# ---------------------------------------------------------------------

def run_scenario(tag, a_left, a_right, left_bias=None, right_bias=None):
    left_perms = list(permutations(range(M)))
    right_perms = list(permutations(range(N - M)))

    finite_support = {}
    for pl in left_perms:
        for pr in right_perms:
            w_left = left_bias and biased_rank_mass(pl, left_bias, M, a_left) \
                or pull_law_mass(pl, a_left, M)
            w_right = right_bias and biased_rank_mass(pr, right_bias, N - M, a_right) \
                or pull_law_mass(pr, a_right, N - M)
            if w_left == 0 or w_right == 0:
                continue
            deck = deck_from_perms(pl, pr)
            finite_support[deck] = finite_support.get(deck, F(0)) + w_left * w_right

    total_finite = sum(finite_support.values())
    assert total_finite == 1, f"finite law not normalized: {total_finite}"

    fiber = []
    for deck in permutations(range(N)):
        left, right = pile_card_sets(deck)
        if left == frozenset(range(M)):
            fiber.append(deck)
    assert len(fiber) == 36, f"fiber size unexpected: {len(fiber)}"
    ideal_support = {deck: F(1, 36) for deck in fiber}

    all_decks = set(finite_support) | set(ideal_support)
    full_error = sum(abs(finite_support.get(d, F(0)) - ideal_support.get(d, F(0)))
                     for d in all_decks) / 2

    def coarse_law(support):
        coarse = {}
        for deck, w in support.items():
            cut = cut_deck(deck)
            left = destination_left_set(cut)
            coarse[left] = coarse.get(left, F(0)) + w
        return coarse

    finite_coarse = coarse_law(finite_support)
    ideal_coarse = coarse_law(ideal_support)
    projected_error = sum(abs(finite_coarse.get(c, F(0)) - ideal_coarse.get(c, F(0)))
                          for c in set(finite_coarse) | set(ideal_coarse)) / 2

    print(f"--- {tag} ---")
    print(f"  full pre-cut error:  {float(full_error):.10f}   ({full_error})")
    print(f"  projected error:     {float(projected_error):.10f}   ({projected_error})")
    print(f"  projected <= full:   {projected_error <= full_error}")
    print(f"  uniform over ideal:  1/36 = {float(F(1, 36))}")
    print(f"  finite support size: {len(finite_support)}  coarse size: {len(finite_coarse)}")
    print()

    return full_error, projected_error


def main():
    print("=" * 78)
    print("Exact projected pre-cut error vs full pre-cut error (two-pile, N=6, m=3)")
    print("Exact arithmetic; not a Lean theorem. Greedy contraction: 0 <=")
    print("projected <= full pre-cut error (tv_map_contraction through the cut).")
    print("=" * 78)
    print()

    # reference scalar: the two-pile product TV for the same sizes (a=2, both piles)
    scalar = product_tv(M, N - M, 1, 1)
    print("q reference: product_tv(3, 3, r=1, s=1) =", scalar,
          f"({float(scalar):.10f})")
    print()

    scenario_1 = run_scenario(
        "Scenario 1: uniform finite phase (r=1, a=2 both piles)", 2, 2)

    scalar = product_tv(M, N - M, 1, 1)
    assert scenario_1[0] == scalar, (
        f"deck-level full error {scenario_1[0]} != product_tv scalar {scalar}")
    print("  check: deck-level full pre-cut error == product_tv scalar  OK")
    print()

    run_scenario(
        "Scenario 2: uniform finite phase (r=0, a=1 -- all mass at descent 0)", 1, 1)

    run_scenario(
        "Scenario 3: biased left rank law p=(0.8,0.2), uniform right (a=2)",
        2, 2,
        left_bias=[F(8, 10), F(2, 10)])


if __name__ == "__main__":
    main()
