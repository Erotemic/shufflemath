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
3. Records the status of the full B2 lower bound: the missing piece was the
   rigorous cut charge, and it now exists as the charged-cuts potential
   (guide 2026-12-23 §1; checker `dev/human_shuffle_planner/adjacency_lower_bound.py`,
   paper proof + exact Python, Lean pending).  The earlier "50-action
   REFUTATION" recorded here was a UNITS ERROR (corrected 2026-12-23): the
   plan has 50 riffle actions of r = 22 passes = 1100 passes, not 50, so it
   never contradicted the 86-pass no-cuts accounting.  B2 is NOT blocked.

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

- phi(g) = P(gap g holds SOME original adjacent pair, in order).  Initially
  phi(g) = 1 for all 499 gaps; TV <= eps forces phi(g) <= 1/500 + eps for
  every g (each event's law within eps of uniform), so
  sum_g phi(g) <= 499/500 + 499 eps = 1.499 at eps=1/1000 -- the review's
  "sum phi <= 1 + 499 eps".
- Jensen (log concave): sum_g log2 phi(g) <= 499 log2(sum phi / 499)
  <= 499 log2(1.499/499) = -4181.3 bits at eps=1/1000; the potential
  starts at 0 and must fall by 4181.3 bits.
- Supply: one pass on an s-card pile lowers each of its s-1 gaps'
  -log2 phi by at most log2(1/(1/2+2^-s)) < 1 bit (survival fact above),
  i.e. at most s-1 = 49 bits per 50-card-pile pass.
- 4181.3 / 49 = 85.33 -> ceil = 86 passes; 86 x 3 s = 258 s.  At
  eps=1/100: 3183.8 / 49 = 65.0 -> 65 passes, 195 s.  Both match the
  review's sketch exactly.

## The pair transition law f(s,a,b) — CLOSED FORM (2026-12-22)

The gain question ("can a pass RAISE phi(g)?") resolves completely via the
pair transition law.  Since output position = word position, "card a lands
immediately before card b" iff the letter emitting a is immediately followed
by the letter emitting b in the word.  The letter emitting the card at START
POSITION a is determined by (a, cut c(w)) alone -- the (a+1)-th zero if
a < c, else the (a-c+1)-th one -- so

    f(s,a,b) = P(card a lands immediately before card b in one pass)

depends only on (a,b), NOT on the rest of the start order (verified by
explicit-order cross-check at s=4 and by construction for s=2..14).  The
cut-conditioned count collapses to the MIXED-source cases only (same-source
pairs at distance >= 2 can never be adjacent, since the d-1 letters between
them in their source would have to sit between consecutive word positions),
and the mixed-case Vandermonde identity

    sum_{k=0}^{d-1} C(a+k, a) C(s-2-a-k, d-1-k) = C(s-1, d-1)

(verified for all valid (s,d,a), s <= 17) gives the closed form

    f(s,a,a+1) = 1/2 + 2^-s                      (in-order adjacent: survival)
    f(s,a,a-1) = 2^-s                            (reversed adjacent)
    f(s,a,b)   = C(s-1, |b-a|-1) / 2^s          (|b-a| >= 2, any a)

verified for ALL (a,b), s = 2..14 (`pair_transition_prob` vs brute force).
The GAIN term is therefore beta_s = C(s-1, floor((s-1)/2)) / 2^s ~
0.8/sqrt(pi s) -- NOT exponentially small (beta_50 ~ 0.056).

## Accounting validity despite gain — and the 50-action "REFUTATION" (RETRACTED 2026-12-23: units error)

- The per-gap decrease bound survives gain: phi'(g) <= alpha phi(g) +
  (gain >= 0), so the decrease of -log2 phi(g) per pass is at most
  log2(1/alpha) < 1 bit REGARDLESS of gain.  Gain only makes the true
  decrease smaller, which STRENGTHENS the pass-count lower bound.  The
  86-pass figure is therefore internally valid as a no-cuts accounting.
  CAVEAT (guide 2 §1.2): the per-gap form "phi'(g) <= alpha phi(g) + gain"
  is not literally a per-gap statement, because a surviving pair moves to
  another gap.  The repair: the gap-to-gap transition is bounded by a
  doubly stochastic matrix A = aM with every row AND column sum
  a = 1/2 + 2^-s, so phi' >= aM phi pointwise, and the charged potential
  H = sum_g h(phi(g)), h(t) = log2(1 + z t), z = 2^K - 1, decreases by
  < s - 1 bits per pass on s cards and by <= K bits per cut, for every
  K >= 1.  With this repair the 86-pass no-cuts accounting stands.
- The 50-action "REFUTATION" recorded here until 2026-12-23 was a UNITS
  ERROR (review 2026-12-23 correction 1; guide 2 §1.1): the plan has 50
  riffle ACTIONS, each consisting of r = 22 passes -- 1100 passes total
  (1055 in the current mixed-r plan), not 50.  1100 > 86, so the plan does
  NOT contradict the no-cuts accounting, and the "routes destroy adjacency
  en masse" resolution paragraph is withdrawn.  B2 is NOT blocked.
- What survives of the worry: (i) the no-cuts argument says nothing about
  plans WITH cuts; (ii) cuts must be charged.  The rigorous charging exists
  as the charged-cuts bound (guide 2 §1): with #stacks = #cuts and at least
  ceil(n/cap) - 1 cuts, N=500 eps=1/1000 gives 83 passes + 9 cuts = 285 s
  (knapsack floor 228 + 36).  STATUS: paper proof + exact Python checker
  (`adjacency_lower_bound.py`), NOT independently reviewed, Lean pending;
  certified L stays 228 s until it is verified and wired in.

Status: INGREDIENT PROVEN (structural, exact, position-independent);
pair transition law CLOSED FORM (mixed-case Vandermonde); 86-pass figure
reconstructed AND internally valid as a no-cuts accounting (with the
doubly-stochastic repair of guide 2 §1.2 for the gain step); the "50-action
REFUTATION" RETRACTED (units error: 1100 passes, not 50); B2 NOT blocked --
the rigorous cut charge is the charged-cuts potential (guide 2 §1), paper
proof + exact Python, Lean pending; certified L unchanged (228 s) until the
charged-cuts bound is verified and wired into the planner.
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
    # Pair transition law: closed form vs brute-force word enumeration, all
    # (a,b), and the gain-term bound beta_s = C(s-1, floor((s-1)/2))/2^s.
    pt_max = min(max_brute, 14)
    for s in range(2, pt_max + 1):
        beta = Fraction(comb(s - 1, (s - 1) // 2), 2 ** s)
        for a in range(s):
            for b in range(s):
                if a == b:
                    continue
                assert pair_transition_prob(s, a, b) == brute_force_pair(s, a, b), \
                    (s, a, b)
                d = abs(b - a)
                if d >= 2:
                    assert pair_transition_prob(s, a, b) <= beta, (s, a, b)


def pair_transition_prob(s: int, a: int, b: int) -> Fraction:
    """f(s,a,b): P(card at start position a lands immediately before card at
    start position b in one GSR pass on an s-card pile).

    Closed form (mixed-case Vandermonde; verified against `brute_force_pair`):
      b = a+1: 1/2 + 2^-s   (in-order adjacent: the survival fact)
      b = a-1: 2^-s         (reversed adjacent)
      |b-a| >= 2: C(s-1, |b-a|-1) / 2^s   (independent of a)
    """
    if not (0 <= a < s and 0 <= b < s and a != b):
        raise ValueError("need 0 <= a,b < s, a != b")
    d = b - a
    if d == 1:
        return Fraction(1, 2) + Fraction(1, 2 ** s)
    if d == -1:
        return Fraction(1, 2 ** s)
    return Fraction(comb(s - 1, abs(d) - 1), 2 ** s)


def brute_force_pair(s: int, a: int, b: int) -> Fraction:
    """f(s,a,b) by enumerating all 2^s words (literal forward_noise semantics).

    The letter emitting the card at start position a is the (a+1)-th zero if
    a < cut, else the (a-cut+1)-th one; event iff its word position is
    immediately followed by the word position of the letter emitting b.
    """
    good = 0
    for word in product((0, 1), repeat=s):
        c = word.count(0)
        zero_pos = [j for j, bit in enumerate(word) if bit == 0]
        one_pos = [j for j, bit in enumerate(word) if bit == 1]
        pa = zero_pos[a] if a < c else one_pos[a - c]
        pb = zero_pos[b] if b < c else one_pos[b - c]
        if pa + 1 == pb:
            good += 1
    return Fraction(good, 2 ** s)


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
    print("Status: INGREDIENT PROVEN (structural); pair transition law CLOSED")
    print("FORM (mixed-case Vandermonde); 86-pass figure reconstructed and")
    print("internally valid as a no-cuts accounting (with the doubly-stochastic")
    print("repair of guide 2 §1.2 for the gain step). The earlier \"50-action")
    print("REFUTATION\" is RETRACTED (2026-12-23, units error: 50 riffle actions")
    print("x r=22 passes = 1100 passes, not 50). B2 is NOT blocked: the rigorous")
    print("cut charge is the charged-cuts potential (guide 2 §1), paper proof +")
    print("exact Python, Lean pending. Certified L unchanged (228 s, N=500).")


if __name__ == "__main__":
    main()