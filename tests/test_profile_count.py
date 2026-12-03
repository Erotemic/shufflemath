"""Independent exact-rational brute-force checks of the C1a/C1b profile laws.

Mirrors the headline theorems of `Shufflemath/FiniteDeck/ProfileCount.lean`
and `Shufflemath/FiniteDeck/ProductOfBinomial.lean`:

- `profileFamily_card` (C1a): the number of `k`-subsets of a pile `S` whose
  per-category counts equal `a` is the product of the per-category binomials.
- `pickProfileFamily_card` (C1a transport): the number of `k`-picks of a pile
  whose card-set profile equals `a` is the same product of per-category
  binomials.

The check is deliberately naive — full enumeration of subsets/picks with a
per-category count — so it is a genuine second witness of the identities, not
a re-statement of the Lean proofs.
"""
import itertools
from math import comb
import unittest


def k_subsets(cards, k):
    return list(itertools.combinations(cards, k))


def profile_of_cards(card_list, color):
    counts = {}
    for x in card_list:
        counts[color[x]] = counts.get(color[x], 0) + 1
    return counts


def expected_product(rows_by_cat, a):
    # rows_by_cat: dict cat -> list of cards in that category
    total = 1
    for cat, cards in rows_by_cat.items():
        total *= comb(len(cards), a[cat])
    return total


class TestProfileCount(unittest.TestCase):
    def check(self, cards, color, k, a):
        # rows_by_cat: categories -> cards in that category
        rows = {}
        for x in cards:
            rows.setdefault(color[x], []).append(x)
        # 1. C1a: subset-level profile count == product of binomials.
        matched = 0
        for subset in k_subsets(cards, k):
            counts = profile_of_cards(subset, color)
            if all(counts.get(cat, 0) == a[cat] for cat in rows):
                matched += 1
        expected = expected_product(rows, a)
        self.assertEqual(
            matched, expected,
            f"profileFamily_card mismatch: cards={cards} color={color} k={k} a={a} matched={matched} expected={expected}")
        # 2. C1a transport: pick-level profile count == same product.
        # Picks are k-subsets of pile positions 0..len(cards)-1; mapPick maps
        # position i -> the pile's card at position i.  This is a bijection
        # between picks and subsets, so the brute-force match is the same —
        # but we recompute it through the pick encoding (explicit position
        # indexing) so the identity is genuinely checked through the lift.
        picks = list(itertools.combinations(range(len(cards)), k))
        pick_matched = 0
        for positions in picks:
            card_list = [cards[i] for i in positions]
            counts = profile_of_cards(card_list, color)
            if all(counts.get(cat, 0) == a[cat] for cat in rows):
                pick_matched += 1
        self.assertEqual(pick_matched, expected)
        # 3. sanity: total picks = choose(N, k)
        self.assertEqual(len(picks), comb(len(cards), k))

    def test_two_pile_three_categories_k2(self):
        # 6 cards: categories 0/1/2 with 2 cards each; k=2, profile (1,0,1)
        cards = list(range(6))
        color = {0: 0, 1: 0, 2: 1, 3: 1, 4: 2, 5: 2}
        self.check(cards, color, 2, {0: 1, 1: 0, 2: 1})

    def test_two_pile_three_categories_k3(self):
        # k=3: profile (1,1,1)
        cards = list(range(6))
        color = {0: 0, 1: 0, 2: 1, 3: 1, 4: 2, 5: 2}
        self.check(cards, color, 3, {0: 1, 1: 1, 2: 1})

    def test_uneven_pile_four_categories(self):
        # uneven piles: cat 0 has 3 cards, cat 1 has 1, cat 2 has 2; k=3
        cards = list(range(6))
        color = {0: 0, 1: 0, 2: 0, 3: 1, 4: 2, 5: 2}
        self.check(cards, color, 3, {0: 2, 1: 1, 2: 0})

    def test_single_category_full_house(self):
        cards = list(range(4))
        color = {0: 0, 1: 0, 2: 0, 3: 0}
        self.check(cards, color, 4, {0: 4})

    def test_unrealizable_profile_is_zero(self):
        # profile (3,0) with only 2 cards in cat 0 — impossible, product is 0.
        cards = list(range(5))
        color = {0: 0, 1: 0, 2: 1, 3: 1, 4: 1}
        self.check(cards, color, 3, {0: 3, 1: 0})

    def test_zero_k_empty_profile(self):
        cards = list(range(5))
        color = {0: 0, 1: 0, 2: 1, 3: 1, 4: 1}
        self.check(cards, color, 0, {0: 0, 1: 0})


if __name__ == "__main__":
    unittest.main()
