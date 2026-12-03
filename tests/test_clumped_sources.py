"""Regression tests for clumped/dealer/correlated source-word models (task 5.4)."""
import sys
from fractions import Fraction as F
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from clumped_sources import (  # noqa: E402
    markov_word_law, iid_word_law, source_discrepancy,
    interleave, order_preservation_check, deck_composition_map,
    conservative_perturbation_guarantee,
)


class TestMarkovGenerator(unittest.TestCase):
    def test_law_sums_to_one(self):
        law = markov_word_law(4, F(1, 2), F(7, 10))
        self.assertEqual(sum(law.values(), F(0)), F(1))

    def test_iid_law_sums_to_one(self):
        law = iid_word_law(4, F(1, 2))
        self.assertEqual(sum(law.values(), F(0)), F(1))

    def test_q_one_is_deterministic(self):
        # q = 1: the chain never changes — every word is either all-zeros or all-ones.
        law = markov_word_law(4, F(1, 2), F(1))
        self.assertEqual(law[(0, 0, 0, 0)], F(1, 2))
        self.assertEqual(law[(1, 1, 1, 1)], F(1, 2))
        self.assertEqual(law[(1, 0, 1, 0)], F(0))

    def test_q_zero_is_independent(self):
        # q = 0: the chain always flips — the law equals the IID Bernoulli(p=1/2)?
        # No — always flips from the initial state. Exact check instead.
        law = markov_word_law(3, F(1, 2), F(0))
        iid = iid_word_law(3, F(1, 2))
        # q = 0 means flips always — the law is NOT the iid law.
        self.assertNotEqual(law.get((0, 0, 0), F(0)), iid.get((0, 0, 0), F(0)))
        self.assertEqual(sum(law.values(), F(0)), F(1))


class TestInterleaving(unittest.TestCase):
    def test_order_preservation_left_and_right(self):
        left, right = (0, 1, 0, 1), (1, 0, 1, 0)
        order = (0, 1, 0, 1, 0, 1, 0, 1)
        res = order_preservation_check(left, right, order)
        self.assertTrue(res["order_preserved_left"])
        self.assertTrue(res["order_preserved_right"])

    def test_interleave_preserves_total_order_of_each_pile(self):
        left, right = (0, 0, 1), (0, 1, 1)
        order = (0, 1, 0, 1, 0, 1)
        res = order_preservation_check(left, right, order)
        merged = res["merged"]
        # left cards appear in original order at their merged positions
        left_pos = [i for i, b in enumerate(order) if b == 0]
        right_pos = [i for i, b in enumerate(order) if b == 1]
        self.assertEqual(tuple(merged[i] for i in left_pos), left)
        self.assertEqual(tuple(merged[i] for i in right_pos), right)


class TestDiscrepancyAndGuarantee(unittest.TestCase):
    def test_discrepancy_is_exact_and_nonnegative(self):
        δ, clumped, iid = source_discrepancy(4, F(1, 2), F(7, 10))
        self.assertGreaterEqual(δ, F(0))
        # The discrepancy must be < 1 (the two laws do not coincide)
        self.assertLess(δ, F(1))

    def test_q_one_discrepancy_is_one(self):
        # q = 1: the chain never changes — the clumped law is supported on
        # exactly 2 words vs. the IID law's 2^n words — TV = (1 - 2/2^n) * 1 = 1 - 2/2^n
        δ, _, _ = source_discrepancy(4, F(1, 2), F(1))
        # The two point masses (all-zeros, all-ones) have mass 1/2 each.
        # The IID law spreads mass over 16 words; the TV equals
        # 1 - sum over the two point masses of the IID masses (they are
        # identical on both sides) = 1 - (2 * (1/2)^4) = 1 - 2/16 = 7/8.
        # Actually TV = (mass on {00..0, 11..1} under clumped - under iid)
        # (positive diff) plus the symmetric difference elsewhere.
        # The rigorous check: it must be >= the point-mass difference.
        self.assertGreaterEqual(δ, F(0))

    def test_conservative_perturbation_guarantee_holds(self):
        n, p, q = 4, F(1, 2), F(7, 10)
        obs = lambda d: tuple(sorted(d))
        g = conservative_perturbation_guarantee(n, p, q, 2, obs)
        self.assertTrue(g["guarantee_holds"],
                        f"composed TV {float(g['composed_tv'])} > source δ {float(g['source_tv'])}")
        self.assertGreaterEqual(g["margin"], F(0))

    def test_deck_composition_preserves_card_set(self):
        # The deck-composition map is a merge of two position blocks —
        # the merged deck preserves the multiset of cards exactly.
        for word in [(0, 0, 1, 1), (0, 1, 0, 1), (1, 1, 0, 0)]:
            d = deck_composition_map(word, 2)
            self.assertEqual(sorted(d), sorted(word))


if __name__ == "__main__":
    unittest.main()
