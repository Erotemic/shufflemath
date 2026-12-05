"""Independent exact full-deck law oracle for the legacy robust-certificate bound.

The production bound in `experiments/robust_bounds.py` (`certificate_tv`) is an
exact-rational sufficient bound on the two-phase product-TV of a sampled k-cut
protocol (k=0: local riffle only). This module independently recomputes the
actual full-deck law from scratch at N<=6 and checks that the production bound
covers it. It does NOT reuse production code paths:

  * local binary riffle on a pile = the pullback law used by the production
    Lean kernel (inversion of the stable-sort rank law, per
    Shufflemath/FiniteDeck/PhysicalProtocol.lean):
    - labels iid uniform on {0,1}^s
    - keyNat i = labels[i]*s + i
    - rank of position i = #{j : keyNat j < keyNat i}
    - sigma = the sorted-position -> original-position permutation (symm)
    - output deck = same deck, each pile relabelled via E (the block-embedding
      of sigma), new card at position x = old card at E(x)
    (t riffles on a pile of size s compose to the 2^t-label law)
  * piles act on disjoint positions; the joint law is the product.
  * the legacy robust family at k=0 has no cut — only riffle steps.

The expected TV target at k=0 also independently accounts for the preserved
left/right membership fiber: the law is supported in ONE allocation fiber
(the initial deck's membership), and uniform puts 1/choose(N, m) mass there.
"""
import itertools
import sys
import unittest
from fractions import Fraction as F
from math import factorial, comb
from pathlib import Path

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))
from robust_bounds import certificate_tv, protocol_cost  # noqa: E402


def _pile_law(deck_lo, pile_size, t_riffles):
    """The exact law of t_riffles binary-riffle on pile of size pile_size
    (a single localPull s (2^t)), as a dict {deck-tuple: mass}."""
    a = 2 ** t_riffles
    law = {}
    for labels in itertools.product(range(a), repeat=pile_size):
        keys = [labels[i] * pile_size + i for i in range(pile_size)]
        rank = []
        for i in range(pile_size):
            rank.append(sum(1 for j in range(pile_size)
                            if keys[j] < keys[i]))
        sigma = [0] * pile_size
        for i in range(pile_size):
            sigma[rank[i]] = i
        # sigma maps the SORTED position (target within pile) to the
        # ORIGINAL position (before this pile kernel). The output deck:
        # new_deck[x] = old_deck[E(x)] where E(x) = pile_lo + sigma[x - pile_lo].
        # But the law here is expressed over pile-local positions; the caller
        # handles the global deck. Sigma is an involution? No: sigma is the
        # symm of the rankEquiv, so sigma is a genuine permutation. We build
        # the full global permutation below in apply_pile.
        law_deck = tuple(sigma)
        # weight: uniform labeling
        law[law_deck] = law.get(law_deck, F(0)) + F(1) / (a ** pile_size)
    return law


def full_deck_exact_law(N, m, r, s, start_deck=None):
    """Exact law of the k=0 robust protocol: r left riffles on first m
    positions + s right riffles on the remaining N-m positions, starting
    from a deterministic start deck."""
    start = tuple(range(N)) if start_deck is None else tuple(start_deck)
    left_size = m
    right_size = N - m
    left_nu = _pile_law(0, left_size, r)
    right_nu = _pile_law(m, right_size, s) if right_size > 0 else {(): F(1)}
    law = {}
    for left_sigma, left_mass in left_nu.items():
        for right_sigma, right_mass in right_nu.items():
            w = left_mass * right_mass
            # build the global permutation E for this (left, right) sample
            E = list(range(N))
            for x in range(0, left_size):
                E[x] = left_sigma[x]  # original position within the pile
            for x in range(m, N):
                E[x] = m + right_sigma[x - m]
            # output deck: new_deck[x] = start_deck[E(x)]
            new_deck = tuple(start[E[x]] for x in range(N))
            law[new_deck] = law.get(new_deck, F(0)) + w
    # normalize numerical precision guard: each sample accumulates exactly
    # (masses are exact rationals)
    return law


def exact_tv(law, N, num_decks=None):
    """Exact TV between the law and uniform over all N! decks."""
    N_fact = factorial(N)
    uniform = F(1) / N_fact
    total = F(0)
    # union of laws: sum of masses == 1; uniform mass per deck is 1/N!
    seen = set()
    for d, mass in law.items():
        # union of decks appearing anywhere (law may miss some decks entirely
        # — their mass is 0)
        seen.add(d)
        total += abs(mass - uniform)
    # decks not in the law get mass 0: 
    # we cannot enumerate the full 720 decks cheaply here without building the
    # permutation set; instead sum |law - uniform| over all thought decks by
    # iterating all permutations. For N<=6 this is at most 720 per config.
    all_decks = set(itertools.permutations(range(N)))
    tv = F(0)
    for d in all_decks:
        mass = law.get(d, F(0))
        tv += abs(mass - uniform)
    return tv / 2


class TestRobustExactTV(unittest.TestCase):
    def test_product_bound_covers_exact_law_k0(self):
        # Selected legal k=0 two-phase protocols, exact full-deck law vs
        # the production bound.
        cases = [
            (6, 3, 3, 2),   # 3 left riffles, 2 right riffles
            (6, 3, 1, 1),   # 1 left, 1 right
            (5, 2, 2, 2),   # odd split
            (6, 3, 0, 1),   # asymmetric (left empty-ish)
        ]
        for (N, m, r, s) in cases:
            law = full_deck_exact_law(N, m, r, s)
            actual = exact_tv(law, N)
            bound = certificate_tv(N, m, 0, r, s)
            self.assertGreaterEqual(bound, actual,
                                     f"bound {bound} below actual TV {actual} "
                                     f"at N={N},m={m},r={r},s={s}")

    def test_k0_preserves_membership_fiber_lower_bound(self):
        # The k=0 law is supported inside the initial membership fiber:
        # the exact TV must be at least 1 - 1/choose(N, m).
        for (N, m, r, s) in [(6, 3, 2, 2), (6, 3, 1, 1), (5, 2, 2, 2)]:
            law = full_deck_exact_law(N, m, r, s)
            actual = exact_tv(law, N)
            lower = F(1) - F(1, comb(N, m))
            self.assertGreaterEqual(actual, lower - F(1, 10**9),
                                     f"actual TV {actual} below membership lower "
                                     f"bound {lower} at N={N},m={m},r={r},s={s}")

    def test_k0_family_never_certifies_at_semantic_eps(self):
        # Honest finding for the k=0 family: the law preserves the allocation
        # fiber, so TV vs the ambient uniform law is ALWAYS >= 1 - 1/choose(N,m)
        # (e.g. 19/20 at N=6).  No k=0 protocol can certify at eps below the
        # fiber floor; certified_status must never say "certified".  (The
        # standard's requirement of a nontrivial PASSING robust certificate
        # cannot be satisfied by the k=0 family; the k>0 path is honestly
        # unsupported — see test_robust_bounds.py.)
        from robust_bounds import certified_status
        N, m, r, s = 6, 3, 6, 6
        law = full_deck_exact_law(N, m, r, s)
        actual = exact_tv(law, N)
        status, _ = certified_status([(N, m, 0, r, s)], F(1, 10))
        self.assertNotEqual(status, "certified")
        # and the exact TV stays strictly below the vacuous 1 bound
        self.assertLess(actual, F(1))
        self.assertGreaterEqual(actual, F(1) - F(1, 20))


if __name__ == "__main__":
    unittest.main()
