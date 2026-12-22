#!/usr/bin/env python3
"""B2 ingredient: the exact adjacent-pair survival fact — proof + validation.

Review step 6 (`docs/planning/reviews/2026-12-22-progress-review.md` §5) rests
on this exact fact:

    In one GSR pass on an s-card pile, any two cards that are adjacent and in
    order in the pile stay adjacent and in order after the pass with probability
    EXACTLY 1/2 + 2^-s, whatever their position.

The review checked this by enumeration for s = 2..11.  This module:

1. Gives a STRUCTURAL PROOF for every s >= 2 (paper proof, below), with the
   closed-form word count verified exactly for s = 2..30.
2. Cross-checks against brute-force enumeration of the literal 2^s-word GSR
   law (`experiments.human_shuffle.tv.forward_noise` semantics) for s <= 18.
3. Records what remains BLOCKING for the full B2 lower bound (the cut charge
   and the pass-count accounting), per the campaign stall rule.

## Paper proof

Model (literal forward binary GSR, `tv.forward_noise`): a pass on an s-card
pile is driven by a uniformly random word w in {0,1}^s (each letter mass
2^-s).  With cut c = #zeros(w), cards 0..c-1 ("left source") are emitted by
the zeros of w in order, cards c..s-1 ("right source") by the ones in order.
Card i is emitted at the word position of its source letter: the i-th zero if
i < c, otherwise the (i-c)-th one (0-indexed within its source).

Event E_x: cards x and x+1 (adjacent, in order, before the pass) end adjacent
and in order after.  Since EVERY letter emits exactly one card, E_x holds iff
the letter emitting x is IMMEDIATELY FOLLOWED in the word by the letter
emitting x+1 (any letter between them would land between them in the output).

Case split on the cut c (counting words, all with uniform mass 2^-s):

- Both left (c >= x+2): x is emitted by the x-th zero, x+1 by the (x+1)-th
  zero.  E_x iff those two zeros are adjacent letters, i.e. the word has
  exactly x zeros before position j, zeros at j and j+1, and c-x-2 zeros
  after.  Count = sum_j C(j, x) C(s-2-j, c-x-2) = C(s-1, c-1)
  (Vandermonde: sum_j C(j,a) C(n-j,b) = C(n+1, a+b+1) with n = s-2,
  a+b+1 = c-1).

- Boundary (c = x+1): card x is the LAST zero, card x+1 the FIRST one.
  E_x iff the last zero is immediately followed by the first one, which
  forces positions 0..c-1 to be zeros and position c to be a one, and then
  all later letters must be ones (the cut is exactly c).  Exactly ONE word:
  0^c 1^(s-c).  Count = 1.

- Both right (c <= x): x is emitted by the (x-c)-th one, x+1 by the
  (x+1-c)-th one.  E_x iff those two ones are adjacent letters.  Count =
  sum_j C(j, x-c) C(s-2-j, s-x-2) = C(s-1, s-c-1) = C(s-1, c)
  (same Vandermonde identity, a+b+1 = s-c-1).

Total count of E_x words:

    sum_{c=x+2}^{s} C(s-1, c-1)  +  1  +  sum_{c=0}^{x} C(s-1, c)
  = [2^(s-1) - sum_{c=0}^{x} C(s-1, c)]  +  1  +  sum_{c=0}^{x} C(s-1, c)
  = 2^(s-1) + 1.

The two binomial sums CANCEL exactly (Pascal/tail identity), so the count is
independent of x.  Hence

    P(E_x) = (2^(s-1) + 1) / 2^s = 1/2 + 2^-s      for every 0 <= x <= s-2.

QED.  (s >= 2; for s = 1 there are no adjacent pairs.)

## The reviewer's pass-count accounting — RECONSTRUCTED (2026-12-22)

The review's "~86 passes, 258 s at eps=1/1000 with NO cuts" is exactly
reproducible with this accounting (function `bit_accounting_passes`):

- phi(g) = P(the identity adjacent pair g is adjacent-and-in-order in gap g
  after the plan).  Initially phi(g) = 1 for all 499 gaps; TV <= eps forces
  sum_g phi(g) <= 1 + 499*eps (each pair's law within eps of uniform:
  phi(g) <= 1/500 + 499*eps... exactly, the uniformity target is
  sum phi <= 1 + (N-1)*eps = 1.499 at eps=1/1000).
- Bits still "alive": sum_g log2(1/phi(g)), starting at 0, must reach at
  least 499 * log2(499 / (1 + 499*eps)) = 4181.3 bits at eps=1/1000.
- Supply: the exact survival fact above caps one pass on an s-card pile at
  one bit per pile gap (phi(g) can at most halve for the identity pair at
  g), i.e. at most s-1 = 49 bits per 50-card-pile pass.
- 4181.3 / 49 = 85.33 -> ceil = 86 passes; 86 x 3 s = 258 s.  At
  eps=1/100: 3183.8 / 49 = 65.0 -> 65 passes, 195 s.  Both match the
  review's sketch.

## What is NOT proved here (blocking items for the full B2 bound)

- The "one bit per gap" cap is the exact survival fact applied to the
  identity pair, but phi(g) is NOT monotone: a pair that is currently
  NON-adjacent can re-adjacent after a pass (phi(g) can rise), so the
  potential sum log2(1/phi) is not proven monotone and the per-pass supply
  of 49 bits is a cap on destruction, not a proved accounting identity.
  A rigorous version must control the gain term.  BLOCKING.
- Cuts destroy gaps directly and must be charged; the review's rough charged
  estimate does not beat the certified 228 s at N=500 by itself.
- The bound must be tested against the 50-action N=500 routing plan (review
  §1: 4 routes, 50 riffle actions, every card participates 5 times,
  TV <= 5.2e-4) BEFORE formalization — that test refuted the earlier
  per-card bound and must gate any B2 claim.

Status: INGREDIENT PROVEN (structural, exact, position-independent);
review's 86-pass/258-s figure RECONSTRUCTED exactly;
full B2 lower bound NOT established; certified L unchanged (228 s at N=500).
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product
from math import comb


def adjacent_pair_survival_count(s: int) -> int:
    """Number of GSR words keeping cards (x, x+1) adjacent-and-in-order.

    By the structural proof this is 2^(s-1) + 1 for EVERY x; the function
    takes no x because the count is position-independent (that is the claim
    being certified).
    """
    if s < 2:
        raise ValueError("need s >= 2")
    return 2 ** (s - 1) + 1


def closed_form_prob(s: int, x: int) -> Fraction:
    """P(E_x) by the three-case word count (no cancellation shortcut)."""
    if not (0 <= x <= s - 2):
        raise ValueError("need 0 <= x <= s-2")
    both_left = sum(comb(s - 1, c - 1) for c in range(x + 2, s + 1))
    boundary = 1  # the unique word 0^(x+1) 1^(s-x-1)
    both_right = sum(comb(s - 1, c) for c in range(0, x + 1))
    return Fraction(both_left + boundary + both_right, 2 ** s)


def brute_force_prob(s: int, x: int) -> Fraction:
    """P(E_x) by enumerating all 2^s words (literal forward_noise semantics)."""
    good = 0
    for word in product((0, 1), repeat=s):
        cut = word.count(0)
        left, right = 0, cut
        pos: dict[int, int] = {}
        for j, bit in enumerate(word):
            if bit == 0:
                pos[left] = j
                left += 1
            else:
                pos[right] = j
                right += 1
        if pos[x] + 1 == pos[x + 1]:
            good += 1
    return Fraction(good, 2 ** s)


def verify(max_closed_form: int = 30, max_brute: int = 18) -> None:
    """Run every check in the module docstring; raise AssertionError on failure."""
    target = lambda s: Fraction(1, 2) + Fraction(1, 2 ** s)  # noqa: E731
    for s in range(2, max_closed_form + 1):
        t = target(s)
        for x in range(s - 1):
            assert closed_form_prob(s, x) == t, (s, x, closed_form_prob(s, x))
            assert adjacent_pair_survival_count(s) == 2 ** (s - 1) + 1
    for s in range(2, max_brute + 1):
        t = target(s)
        for x in range(s - 1):
            assert brute_force_prob(s, x) == t, (s, x)


def bit_accounting_passes(N: int, s: int, eps: float) -> int:
    """Reviewer's no-cuts sketch: minimum pile-pass count by bit accounting.

    phi(g) = P(identity pair g adjacent-and-in-order); TV <= eps forces
    sum phi <= 1 + (N-1)*eps.  Bits alive: sum log2(1/phi), target
    (N-1) * log2((N-1) / (1 + (N-1)*eps)).  Each pass on an s-card pile
    destroys at most s-1 bits (one per gap; the survival fact caps the
    identity pair at one bit -- see docstring for the non-monotonicity gap).
    """
    from math import ceil, log2
    gaps = N - 1
    target_sum = 1.0 + gaps * eps
    total_bits = gaps * log2(gaps / target_sum)
    return ceil(total_bits / (s - 1))


def main() -> None:
    import argparse
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--closed-form-max", type=int, default=30)
    parser.add_argument("--brute-max", type=int, default=18)
    args = parser.parse_args()

    print("B2 ingredient: adjacent-pair survival = 1/2 + 2^-s (exact, all positions)")
    print(f"  closed-form three-case count verified: s = 2..{args.closed_form_max}")
    print(f"  brute-force word enumeration cross-check: s = 2..{args.brute_max}")
    verify(max_closed_form=args.closed_form_max, max_brute=args.brute_max)
    print("  ALL CHECKS PASS")
    print()
    n500_eps = bit_accounting_passes(500, 50, 1 / 1000)
    n500_eps100 = bit_accounting_passes(500, 50, 1 / 100)
    print(f"Reviewer's no-cuts sketch reconstructed: N=500 s=50 eps=1/1000 -> "
          f"{n500_eps} passes ({n500_eps * 3} s); eps=1/100 -> "
          f"{n500_eps100} passes ({n500_eps100 * 3} s).")
    print()
    print("Status: INGREDIENT PROVEN (structural); 86-pass/258-s figure")
    print("RECONSTRUCTED exactly. Full B2 lower bound NOT established: the")
    print("gain term (phi non-monotone) and the cut charge are unproved, and")
    print("any claim must first pass the 50-action N=500 plan test.")
    print("Certified L unchanged (228 s, N=500).")


if __name__ == "__main__":
    main()