"""Regression tests for the cut-size law — normalized finite word law, exact
Fubini/TV identity, and pushforward comparison (task 5.3)."""
import sys
from fractions import Fraction as F
from pathlib import Path
import unittest
from itertools import product as iproduct

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from cut_size_law import (  # noqa: E402
    wK, wK_mass, two_pile_swap, apply_cut, pile_membership_obs,
    fubini_check, pushforward_comparison, exact_tv_identity, normalization_check,
)


class TestNormalization(unittest.TestCase):
    def test_normalized_for_representative_sizes(self):
        for (N, m) in [(5, 2), (10, 5), (99, 50), (20, 10), (4, 2), (7, 3)]:
            total, mass = normalization_check(N, m)
            self.assertEqual(total, F(1), f"N={N} m={m}: wK not normalized")
            self.assertEqual(len(mass), min(m, N - m) + 1)

    def test_mass_is_positive_for_valid_k(self):
        N, m = 10, 5
        mass = wK(N, m)
        for k, p in mass.items():
            self.assertGreater(p, F(0), f"k={k} has zero mass")

    def test_two_pile_swap_is_involution(self):
        for (N, m, k) in [(5, 2, 1), (10, 5, 2), (99, 50, 10)]:
            swap = two_pile_swap(N, m, k)
            for i in range(N):
                self.assertEqual(swap[swap[i]], i, f"swap not involutive for i={i}")

    def test_cut_preserves_card_set(self):
        # The cut is a positional involution — it must preserve the set of cards.
        N, m = 5, 2
        deck = list(range(N))
        for k in range(min(m, N - m) + 1):
            swap = two_pile_swap(N, m, k)
            post = apply_cut(deck, swap)
            self.assertEqual(sorted(post), deck, f"k={k}: cards not preserved")


class TestFubiniIdentity(unittest.TestCase):
    def test_fubini_identity_holds(self):
        N, m = 5, 2
        deck = list(range(N))
        obs = pile_membership_obs(N, m)
        res = fubini_check(N, m, deck, obs)
        self.assertTrue(res["equal"])
        self.assertEqual(res["lhs_total"], F(1))
        self.assertEqual(res["rhs_total"], F(1))

    def test_exact_tv_identity_for_representative_sizes(self):
        for (N, m) in [(10, 5), (99, 50)]:
            idn = exact_tv_identity(N, m)
            self.assertEqual(idn["normalization_sum"], F(1))


class TestPushforwardComparison(unittest.TestCase):
    def test_direct_and_uniform_mixture_both_normalized(self):
        N, m = 5, 2
        deck = list(range(N))
        obs = pile_membership_obs(N, m)
        res = pushforward_comparison(N, m, deck, obs)
        self.assertEqual(res["direct_total"], F(1))
        self.assertEqual(res["uniform_total"], F(1))

    def test_wK_mixture_differs_from_uniform_mixture(self):
        # The Fisher–Yates law genuinely puts more mass at higher k than a
        # uniform-k law in this representative case — the TV is nonzero.
        N, m = 5, 2
        deck = list(range(N))
        obs = pile_membership_obs(N, m)
        res = pushforward_comparison(N, m, deck, obs)
        self.assertGreater(res["total_variation_wK_vs_uniform"], F(0))


if __name__ == "__main__":
    unittest.main()
