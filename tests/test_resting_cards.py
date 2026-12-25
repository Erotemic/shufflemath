"""Checks of the resting-card certificate against the full law on small decks."""
import sys
import unittest
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, sqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT)]

from experiments.human_shuffle.actions import Action, interpret  # noqa: E402
from experiments.human_shuffle.profile import load_profile  # noqa: E402
from experiments.human_shuffle.resting import Resting, plan_resting  # noqa: E402


def one_pass(law, s, fault):
    """One GSR pass on the first s cards of every deck: place i draws a coin."""
    out = {deck: fault * p for deck, p in law.items()}
    for coins in product((0, 1), repeat=s):
        heads, look, seen = coins.count(1), [], [0, 0]
        for c in coins:
            look.append(seen[c] if c else heads + seen[c])
            seen[c] += 1
        for deck, p in law.items():
            new = tuple(deck[i] for i in look) + deck[s:]
            out[new] = out.get(new, 0) + (1 - fault) * p / 2 ** s
    return out


def full_law(bound, passes):
    law = {tuple(range(bound.n)): 1.0}
    for j, r in enumerate(passes):
        if j:
            law = {tuple(deck[i] for i in bound.swap): p for deck, p in law.items()}
        for _ in range(r):
            law = one_pass(law, bound.s, float(bound.fault))
    return law


class RestingCards(unittest.TestCase):
    CASES = [(4, 2, (3, 4, 2), 0), (4, 2, (1, 2, 1, 3), 0), (4, 2, (4, 3), F(1, 5)),
             (5, 1, (3, 4, 2), 0), (5, 1, (2, 1, 3, 1), F(1, 10)), (4, 1, (2, 3, 4), 0),
             (5, 2, (4, 5, 3), 0)]

    def test_bound_dominates_the_exact_law(self):
        for s, b, passes, fault in self.CASES:
            with self.subTest(s=s, b=b, passes=passes, fault=fault):
                bound = Resting(s, b, F(fault))
                law, decks = full_law(bound, passes), factorial(bound.n)
                self.assertAlmostEqual(sum(law.values()), 1)
                l2 = decks * sum(p * p for p in law.values()) - 1
                tv = (sum(abs(p - 1 / decks) for p in law.values()) + (decks - len(law)) / decks) / 2
                self.assertLessEqual(tv, bound.tv(passes))
                self.assertLessEqual(sqrt(l2) / 2, bound.tv(passes))

    def test_degrees_one_and_two_are_those_of_the_law(self):
        for s, b, passes, fault in self.CASES:
            with self.subTest(s=s, b=b, passes=passes, fault=fault):
                bound = Resting(s, b, F(fault))
                n, law = bound.n, full_law(bound, passes)
                one = [[0.0] * n for _ in range(n)]
                two = {}
                for deck, p in law.items():
                    for i, x in enumerate(deck):
                        one[i][x] += p
                        for j, y in enumerate(deck):
                            if i != j:
                                two[i, j, x, y] = two.get((i, j, x, y), 0) + p
                square = sum((x - 1 / n) ** 2 for row in one for x in row)
                self.assertAlmostEqual(bound.degree_one(passes), (n - 1) * square, places=10)
                even = sum((two.get((i, j, x, y), 0) + two.get((i, j, y, x), 0)) ** 2
                           for i, j in permutations(range(n), 2)
                           for x, y in permutations(range(n), 2)) / 4
                every = sum(p * p for p in two.values())
                share = (n * (n - 3) / 2 * (even - 1 - square)
                         + (n - 1) * (n - 2) / 2 * (every - even - square))
                self.assertLessEqual(
                    sqrt(max(share, 0)),
                    bound.degree_two(passes) + sqrt(bound.high(tuple(sorted(passes)))) + 1e-9)

    def test_vectors_against_the_matrices(self):
        """The vectors span what perfect mixing leaves of degree two."""
        bound = Resting(6, 2)
        for w, (_, sign, v) in enumerate(bound.vectors):
            self.assertAlmostEqual(sum(x * x for x in v), 1)
            for t in (0, 1):                    # e v = v: riffling leaves v alone
                for x, y in zip(bound.riffled(v, sign, t, 3), v):
                    self.assertAlmostEqual(x, y)
            whole = bound._routed(v, sign)
            size = sum(x * x for x in whole)
            inner = sum(x * y for x, y in zip(whole, v))
            self.assertAlmostEqual(size, 1)
            self.assertAlmostEqual(bound.tail(w, (0,)) ** 2 + inner ** 2, 1)

    def test_route_is_the_one_the_planner_prints(self):
        profile = load_profile(str(ROOT / "examples/profiles/reference_constant_time.json"))
        for s, b in ((9, 2), (12, 1)):
            acts = [Action("cut", (0, s)), Action("route_fixed", (((s - b, b), (b, 0)),)),
                    Action("stack", (0, 1))]
            layout = interpret(profile, acts, s + b, model="ideal").final_layout
            flat = [card for pile in layout for card in pile]
            order = sorted(flat)
            self.assertEqual([order.index(c) for c in flat], Resting(s, b).swap)

    def test_headline_52(self):
        profile = load_profile(str(ROOT / "examples/profiles/reference_constant_time.json"))
        seconds, tv, acts, _ = plan_resting(profile, 52, F(1, 100), below=90)
        self.assertEqual(seconds, 86)
        self.assertLessEqual(tv, F(1, 100))
        self.assertEqual(interpret(profile, acts, 52, model="ideal").total_seconds, seconds)
        self.assertIsNone(plan_resting(profile, 53, F(1, 100)))


if __name__ == "__main__":
    unittest.main()
