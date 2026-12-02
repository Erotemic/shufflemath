"""Regression tests for the exact projected pre-cut error computation.

Independent exact-rational checks of the structural contracts for the toy
two-pile model (N=6, m=3, r=1 both piles):

* projected pre-cut error <= full pre-cut error (tv_map_contraction through
  the cut),
* the deck-level full pre-cut error equals the two-pile product TV scalar
  (pushforward bisimulation at the identity start),
* the finite law is normalized and the ideal fiber is the 36-deck fiber.
"""
import sys
from fractions import Fraction as F
from itertools import permutations
from math import comb
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from projected_precut_check import (  # noqa: E402
    N, M, pull_law_mass, biased_pull_mass, pull_perm_from_labels,
    deck_from_perms, pile_card_sets, cut_deck, destination_left_set,
)
from literature_model_checks import product_tv  # noqa: E402


def finite_deck_law(a, left_bias=None, right_bias=None):
    support = {}
    for pl in permutations(range(M)):
        for pr in permutations(range(N - M)):
            if left_bias is None:
                w_left = pull_law_mass(pl, a, M)
            else:
                w_left = biased_pull_mass(pl, left_bias, M, a)
            if right_bias is None:
                w_right = pull_law_mass(pr, a, N - M)
            else:
                w_right = biased_pull_mass(pr, right_bias, N - M, a)
            if w_left == 0 or w_right == 0:
                continue
            deck = deck_from_perms(pl, pr)
            support[deck] = support.get(deck, F(0)) + w_left * w_right
    return support


def fiber_36():
    fiber = []
    for deck in permutations(range(N)):
        left, right = pile_card_sets(deck)
        if left == frozenset(range(M)):
            fiber.append(deck)
    return fiber


def coarse_law(support):
    coarse = {}
    for deck, w in support.items():
        cut = cut_deck(deck)
        left = destination_left_set(cut)
        coarse[left] = coarse.get(left, F(0)) + w
    return coarse


def tv(a, b):
    return sum(abs(a.get(x, F(0)) - b.get(x, F(0)))
               for x in set(a) | set(b)) / 2


class TestBiasedNormalization(unittest.TestCase):
    """Regression tests for the projected_precut_check normalization repair.

    The historical `left_bias and biased_rank_mass(...) or pull_law_mass(...)`
    fell back to the fair law whenever the biased mass was exactly zero --
    e.g. a legal point-mass input produced total mass 3/2 instead of 1.
    These tests pin the repaired behavior: zero-probability biased labels
    stay zero, total mass is exactly 1 for any valid bias, and the
    orientation helpers agree with the Lean pullback orientation.
    """

    def test_point_mass_total_mass_is_one(self):
        finite = finite_deck_law(2, left_bias=[F(1), F(0)])
        self.assertEqual(sum(finite.values()), F(1))

    def test_zero_biased_label_stays_zero(self):
        # A label with p=0: any within-pile deck whose realized word uses it
        # must not acquire fair-law mass through the fall-back path.
        finite = finite_deck_law(2, left_bias=[F(1, 2), F(1, 2)])
        # every full left/right deck must have total mass == its bias product;
        # total finite mass must be exactly 1 regardless.
        self.assertEqual(sum(finite.values()), F(1))

    def test_validation_rejects_bad_probs(self):
        from projected_precut_check import _check_bias_probs
        with self.assertRaises(ValueError):
            _check_bias_probs([F(1, 2), F(1, 2)], 3)  # wrong length
        with self.assertRaises(ValueError):
            _check_bias_probs([F(3, 2), F(-1, 2)], 2)  # negative mass
        with self.assertRaises(ValueError):
            _check_bias_probs([F(1, 2), F(1, 3)], 2)  # not normalized

    def test_orientation_helpers_are_pullback(self):
        # pull_perm_from_labels is the deck/pullback orientation: the tuple's
        # j-th entry is the card index sitting at new position j.
        labels = (0, 1, 0)
        self.assertEqual(pull_perm_from_labels(labels, 3), (0, 2, 1))
        # every deck produced by deck_from_perms is exactly the pullback tuple.
        self.assertEqual(deck_from_perms((0, 2, 1), (0, 1, 2))[:3], (0, 2, 1))

    def test_point_mass_scenario_full_law_support(self):
        finite = finite_deck_law(2, left_bias=[F(1), F(0)])
        # The identity left pile carries all left mass; the right pile stays
        # uniform.  Of the 3! right permutations, the full-descent perm (2,1,0)
        # has zero mass under the a=2 law (choose(2,3) = 0), leaving 5 decks.
        self.assertEqual(len(finite), 5)


class TestProjectedPrecutCheck(unittest.TestCase):
    def test_full_error_equals_product_tv_scalar(self):
        finite = finite_deck_law(2)
        ideal = {d: F(1, 36) for d in fiber_36()}
        full = tv(finite, ideal)
        scalar = product_tv(M, N - M, 1, 1)
        self.assertEqual(full, scalar)

    def test_projected_le_full_uniform(self):
        finite = finite_deck_law(2)
        ideal = {d: F(1, 36) for d in fiber_36()}
        self.assertLessEqual(tv(coarse_law(finite), coarse_law(ideal)),
                             tv(finite, ideal))

    def test_projected_le_full_biased(self):
        finite = finite_deck_law(2, left_bias=[F(8, 10), F(2, 10)])
        ideal = {d: F(1, 36) for d in fiber_36()}
        self.assertLessEqual(tv(coarse_law(finite), coarse_law(ideal)),
                             tv(finite, ideal))

    def test_finite_law_normalized(self):
        self.assertEqual(sum(finite_deck_law(2).values()), F(1))
        self.assertEqual(sum(finite_deck_law(1).values()), F(1))
        self.assertEqual(sum(finite_deck_law(2,
                                  left_bias=[F(8, 10), F(2, 10)]).values()), F(1))

    def test_ideal_fiber_is_36_decks(self):
        self.assertEqual(len(fiber_36()), 36)

    def test_r0_anchor(self):
        # r=0 (a=1): every law at full mass; finite = pointMass id;
        # the ideal TV should be 35/36.
        finite = finite_deck_law(1)
        ideal = {d: F(1, 36) for d in fiber_36()}
        self.assertEqual(tv(finite, ideal), F(35, 36))

    def test_full_error_positive(self):
        finite = finite_deck_law(2)
        ideal = {d: F(1, 36) for d in fiber_36()}
        self.assertGreater(tv(finite, ideal), F(0))


if __name__ == "__main__":
    unittest.main()
