"""Regression tests for the deterministic fixed-size cut laws (task 3.2 companion)."""
import sys
from fractions import Fraction as F
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from deterministic_cut_laws import (  # noqa: E402
    two_pile_swap, apply_cut, cut_uniform_tv, allocation_of,
    pre_post_tv, repeated_cut_comparison,
)


class TestCutInvolution(unittest.TestCase):
    def test_swap_is_involution(self):
        for (N, m, k) in [(5, 2, 1), (10, 5, 2), (99, 50, 10)]:
            swap = two_pile_swap(N, m, k)
            for i in range(N):
                self.assertEqual(swap[swap[i]], i, f"swap not involution at {i}")

    def test_double_cut_restores_deck(self):
        N, m, k = 5, 2, 1
        deck = list(range(N))
        once = apply_cut(deck, two_pile_swap(N, m, k))
        twice = apply_cut(once, two_pile_swap(N, m, k))
        self.assertEqual(tuple(twice), tuple(deck))

    def test_repeated_cut_involution_tv_is_zero(self):
        r = repeated_cut_comparison(5, 2, 1)
        self.assertEqual(r["involution_tv"], F(0))


class TestUniformLawPreservation(unittest.TestCase):
    def test_cut_preserves_uniform_deck_law(self):
        # The cut is a bijection on decks — the pushforward of the uniform
        # law equals the uniform law — TV = 0.
        self.assertEqual(cut_uniform_tv(4, 2, 1), F(0))
        self.assertEqual(cut_uniform_tv(5, 2, 1), F(0))


class TestPrePostComparison(unittest.TestCase):
    def test_cut_changes_left_pile_membership(self):
        # The deterministic cut changes the left-pile membership — the
        # pre/post TV is nonzero (honest content: the cut is a real operation).
        N, m, k = 5, 2, 1
        deck = list(range(N))
        post_tv, pre, post = pre_post_tv(N, m, k, deck)
        self.assertEqual(pre, (0, 1))
        self.assertEqual(post, (0, 2))
        self.assertEqual(post_tv, F(1))

    def test_cut_preserves_card_set(self):
        # The cut is a bijection on positions — the deck preserves the card set.
        N, m, k = 5, 2, 1
        deck = list(range(N))
        post = apply_cut(deck, two_pile_swap(N, m, k))
        self.assertEqual(sorted(post), deck)


class TestRepeatedCut(unittest.TestCase):
    def test_different_k_cuts_differ(self):
        # Two cuts with different k (and the same N, m) are different —
        # the honest 'two identical cuts never randomize membership' content.
        r = repeated_cut_comparison(5, 2, 1)
        self.assertEqual(r["different_k_tv"], F(1))


if __name__ == "__main__":
    unittest.main()
