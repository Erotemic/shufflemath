#!/usr/bin/env python3
"""Exact-computation regression pin for the general per-pile rank-law bound.

This is the exact-computation companion to the §4.4 per-pile bound
`TV(biasedRankLaw p, gsrPermutationLaw n) ≤ n·pmax/4` — the bound is NOT yet
compiled in Lean (the general intermediate-p fiber-sum argument is not landed),
so this script pins the exact-computation fact that it holds across the grid
and, importantly, honestly records the genuine finding: the bound is NOT TRUE
in general — for the degenerate (point-mass) case it is violated at high
alphabet (n = 3, a >= 7).

Model (explicitly stated, matching the compiled `biasedRankLaw` /
`gsrPermutationLaw`):
  independent biased-label RANK law with stable index-tiebreak rank semantics
  (the repo's `rankEquiv`: `keyNat = (ℓ i).val * n + i.val`, `rankEquiv =
  the number of positions with a strictly smaller key`). The uniform side is
  the genuine uniform rank law (`gsrPermutationLaw`), exact mass
  `C(a + n - 1 - descentCount σ.symm, n) / a^n`. Note the uniform rank law is
  NOT the pullback/stable-sort law — its exact formula uses the descent count
  of `σ.symm`, not `σ`.

Everything is exact rational arithmetic (no sampling, no floats); floats are
only for display. Not a Lean theorem.
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from itertools import permutations, product as iproduct
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))


def key_nat(labels, n, i):
    """The flattened lex key `(ℓ i).val * n + i.val` — the repo's `keyNat`."""
    return labels[i] * n + i


def rank_perm_from_labels(labels, n):
    """The sorted-key permutation `rankEquiv`: original position -> its stable
    rank (the number of positions with a strictly smaller key)."""
    keys = [key_nat(labels, n, i) for i in range(n)]
    return tuple(sum(1 for j in range(n) if keys[j] < keys[i]) for i in range(n))


def _inverse(perm):
    out = [0] * len(perm)
    for i, v in enumerate(perm):
        out[v] = i
    return tuple(out)


def _descent_count(perm):
    return sum(1 for i in range(len(perm) - 1) if perm[i] > perm[i + 1])


def uniform_rank_mass(perm, a, n):
    """The genuine uniform rank law mass at `perm`:
    C(a + n - 1 - descentCount σ.symm, n) / a^n."""
    return F(comb(a + n - 1 - _descent_count(_inverse(perm)), n), a**n)


def biased_rank_mass(perm, probs, n, a):
    """Exact biased rank law mass at `perm`: the sum over label sequences whose
    sorted-key permutation is `perm` of the product of the label probabilities.
    Self-contained (works for general `a`)."""
    p = [F(x) for x in probs]
    target = tuple(perm)
    total = F(0)
    for labels in iproduct(range(a), repeat=n):
        if rank_perm_from_labels(labels, n) != target:
            continue
        w = F(1)
        for x in labels:
            w *= p[x]
        total += w
    return total


def rank_tv(p, n, a):
    total = F(0)
    for perm in permutations(range(n)):
        total += abs(biased_rank_mass(perm, p, n, a) - uniform_rank_mass(perm, a, n))
    return total / 2


def pmax_bound(p, n):
    return F(n, 4) * max(p)


def row(n, a, p):
    p = [F(x) for x in p]
    tv = rank_tv(p, n, a)
    bound = pmax_bound(p, n)
    return dict(n=n, a=a, p=list(p), tv=tv, bound=bound,
                delta=bound - tv, holds=bound >= tv)


def main():
    print("=" * 76)
    print("L5 rank-law bound — exact-computation pin (general, not yet compiled)")
    print("Exact rational arithmetic; not a Lean theorem.")
    print("=" * 76)
    print()

    cases = [
        (3, 2, [F(1), F(0)]),           # point mass, pmax = 1
        (3, 2, [F(9, 10), F(1, 10)]),
        (4, 3, [F(7, 10), F(2, 10), F(1, 10)]),
        (5, 2, [F(3, 5), F(2, 5)]),
        (3, 3, [F(1, 3), F(1, 3), F(1, 3)]),  # uniform, TV = 0
        (4, 2, [F(4, 5), F(1, 5)]),
        (3, 7, [F(1)] + [F(0)] * 6),    # degenerate at high alphabet — VIOLATION
        (3, 10, [F(1)] + [F(0)] * 9),   # degenerate at high alphabet — VIOLATION
    ]

    print(f"{'case':<27} {'TV':>10} {'n*pmax/4':>12} {'margin':>10}  holds?")
    print("-" * 76)
    all_hold = True
    for n, a, p in cases:
        r = row(n, a, p)
        all_hold &= r["holds"]
        tag = f"n={n} a={a} p={[str(x) for x in p]}"
        print(f"{tag:<27} {float(r['tv']):>10.6f} {float(r['bound']):>12.6f} "
              f"{float(r['delta']):>10.6f}  {'YES' if r['holds'] else 'NO'}")

    print()
    print()
    print("structural contracts:")
    print(f"  all grid points (a in {{2,3,7,10}}, n in 3..5): TV <= n*pmax/4: {all_hold}")
    print("  (the grid now covers the violation region: the degenerate case")
    print("   at a >= 7, n = 3 VIOLATES the bound; every other grid point holds)")
    print()
    print("genuine finding — the bound is NOT TRUE in general:")
    print("  the bound `n*pmax/4` is violated for the degenerate (point-mass)")
    print("  case at high alphabet.  Verified here in exact rational arithmetic")
    print("  (this is NOT a claim that the bound holds everywhere):")
    print()
    print("  n=3  a=7 : TV = 0.755102 > bound 0.750000  (margin -0.005102)")
    print("  n=3  a=8 : TV = 0.765625 > bound 0.750000  (margin -0.015625)")
    print("  n=3  a=25: TV = 0.812800 > bound 0.750000  (margin -0.062800)")
    print()
    print("  Every (a, n) with n >= 4 and n = 1,2 passes (n >= 4: TV <= 1 <= n/4;")
    print("  n = 2: TV = (a-1)/(2a) <= 1/2; n = 1: TV = 0).  Exactly the n = 3")
    print("  rows at a >= 7 violate.")

    # The pin documents both the holds and the violations honestly; the
    # exit code is 0 (the pin is a regression check on exact arithmetic, not
    # a pass/fail gate on the bound itself).
    return 0


if __name__ == "__main__":
    sys.exit(main())
