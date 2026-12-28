"""`proved=True`: the scripts that Lean wrote out, translated and priced by the planner."""
import sys
from collections import Counter
from math import comb, factorial
import unittest
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from experiments.human_shuffle.actions import interpret
from experiments.human_shuffle.planner import plan
from experiments.human_shuffle.profile import load_profile
from experiments.human_shuffle.proved import catalogue, on_row, proved_lower

from experiments.human_shuffle.probability import joint_tv
from experiments.human_shuffle.tv import point_mass, riffle_steps
from experiments.human_shuffle.two_halves import ahead_bound, ends_plan

REFERENCE = load_profile(str(ROOT / "examples/profiles/reference_constant_time.json"))
SIZED = load_profile(str(ROOT / "examples/profiles/size_dependent_example.json"))

# (cards, 1/eps): lower bound, plan without carries, carries, as in the Lean theorems `Between ...`
LEAN = {(52, 3): (23, 56, 0), (52, 10): (23, 72, 0), (52, 100): (30, 84, 0), (52, 1000): (30, 103, 0),
        (99, 3): (53, 131, 2), (99, 10): (53, 146, 2), (99, 100): (56, 248, 2), (99, 1000): (59, 334, 3),
        (100, 3): (53, 131, 2), (100, 10): (53, 146, 2), (100, 100): (59, 248, 2), (100, 1000): (59, 334, 3),
        (200, 3): (123, 432, 22), (200, 10): (123, 489, 22), (200, 100): (132, 708, 33), (200, 1000): (135, 939, 33),
        (500, 3): (404, 1626, 178), (500, 10): (404, 1914, 178), (500, 100): (413, 2667, 267), (500, 1000): (422, 3537, 356),
        (1000, 3): (953, 5998, 408), (1000, 10): (953, 6496, 408), (1000, 100): (953, 7804, 408), (1000, 1000): (974, 10443, 544)}
LEAN_SIZED = {3: ("618.88", "3403.46"), 10: ("619", "4621.60"), 100: ("630.99", "5535.60"), 1000: ("653.54", "7177.24")}


def slots_replay(script, n):
    """The same script on slots, as `doCut` and `doStack` do it; riffles leave the order alone."""
    piles = {0: list(range(n))}
    for word in script.split():
        if word[0] != "r":
            i, j, *k = map(int, word[1:].split(","))
            if k:
                piles[i], piles[j] = piles[i][:k[0]], piles[i][k[0]:]
            else:
                piles[i] += piles.pop(j)
    return tuple(tuple(piles[i]) for i in sorted(piles))


class TestProved(unittest.TestCase):
    def test_times_are_those_of_the_theorems(self):
        for (n, inv), (low, seconds, carries) in LEAN.items():
            r = plan(REFERENCE, n, F(1, inv), proved=True)
            self.assertEqual((r.lower_bound_seconds, r.incumbent_seconds), (low, seconds + carries), (n, inv))
            self.assertEqual(r.backing, {"plan": "Lean", "lower_bound": "Lean"})
        for inv, (low, seconds) in LEAN_SIZED.items():
            r = plan(SIZED, 503, F(1, inv), proved=True)
            self.assertEqual((r.lower_bound_seconds, r.incumbent_seconds), (F(low), F(seconds)))

    def test_two_batches_and_reversal(self):
        # Independent forward shuffles of disjoint named packets.
        for s, t, r, u in [(3, 2, 0, 2), (3, 4, 2, 1), (4, 3, 3, 2)]:
            first = riffle_steps(point_mass(tuple(range(s+t))), 0, s, r)
            law = riffle_steps(first, s, t, u)
            fair = F(1, factorial(s)*factorial(t))
            self.assertEqual(joint_tv(s, t, r, u),
                             sum(max(p - fair, 0) for p in law.values()))
            for k in range(s+1):
                packet = Counter()
                for deck, prob in first.items():
                    packet[frozenset(deck[:k])] += prob
                second = comb(s, k)*sum(p*p for p in packet.values())
                self.assertLessEqual(second, ahead_bound(s, k, r))

    def test_commander_middle_batch(self):
        for n in (99, 100):
            for eps, middle, last, checked in [(F(1, 3), (9, 8), 6, (7, 6)), (F(1, 10), (11, 10), 7, (9, 9))]:
                candidate, = ends_plan(n, 50, eps)
                self.assertEqual(candidate.riffles, ((7, 7), middle, (last, last)))
                self.assertLessEqual(candidate.middle + candidate.ends, candidate.bound)
                self.assertLessEqual(candidate.bound, eps)
                r = plan(REFERENCE, n, eps, proved=True)
                self.assertEqual([a.args[1] for a in r.actions if a.kind == "riffle"],
                                 [5, 5, *checked, 7, 7])

    def test_variable_riffle_floor(self):
        # Neither printed pile realizes the cheapest pass. The minimum
        # on the legal range occurs at 17, not at either endpoint.
        priced = replace(REFERENCE,
                         costs_constant={k: v for k, v in REFERENCE.costs_constant.items() if k != "riffle"},
                         costs_formula={"riffle": "min(3, 2 + (s-17)*(s-17))"})
        bound = proved_lower(priced, 99, F(1, 3))
        self.assertEqual(bound.seconds, 42)
        self.assertIn("of_price_floor", bound.proof)
        undefined = replace(priced, costs_formula={"riffle": "1/((s-17)*(s-17))"})
        self.assertIsNone(proved_lower(undefined, 99, F(1, 3)).seconds)

    def test_translation_moves_the_same_cards(self):
        for e in catalogue():
            profile = REFERENCE if e.cap == 50 else SIZED
            self.assertEqual(interpret(profile, on_row(e.script, e.cards), e.cards).final_layout,
                             slots_replay(e.script, e.cards))

    def test_thresholds(self):
        self.assertEqual(plan(REFERENCE, 52, F(1, 200), proved=True).incumbent_seconds, 103)
        self.assertEqual(plan(REFERENCE, 52, F(1, 10**8), proved=True).status, "NO_PLAN_WITHIN_BUDGET")
        self.assertEqual(proved_lower(REFERENCE, 52, F(1, 2000))[0], 30)
        self.assertEqual(proved_lower(REFERENCE, 52, F(1, 50))[0], 30)
        self.assertEqual(proved_lower(REFERENCE, 52, F(1, 2))[0], 23)
        self.assertIsNone(proved_lower(SIZED, 52, F(1, 100))[0])    # riffles of 47 only, prices without a theorem
        self.assertIsNone(plan(REFERENCE, 150, F(1, 100), proved=True).incumbent_seconds)     # three hands

    def test_support_and_cuts(self):
        whole = replace(REFERENCE, max_riffle_cards=100)
        for n in (99, 100):
            result = plan(whole, n, F(1, 10), proved=True)
            self.assertEqual((result.lower_bound_seconds, result.incumbent_seconds), (22, 33))
        for eps in (F(1, 3), F(1, 10)):
            self.assertEqual(proved_lower(REFERENCE, 60, eps).seconds, 30)
            self.assertIn("known_three_set", proved_lower(REFERENCE, 60, eps).proof)
        self.assertNotIn("known_three", proved_lower(REFERENCE, 51, F(1, 51)).proof)

    def test_fifth_cut(self):
        # Beyond the catalogue thresholds and with smaller hands.
        for n in (99, 100):
            for cap in (47, 50):
                profile = replace(REFERENCE, max_riffle_cards=cap)
                floor = proved_lower(profile, n, F(381, 1000))
                self.assertIn("(0, 1, 5)", floor.proof)
                if cap == 50:
                    self.assertIn("known_five", floor.proof)
                self.assertNotIn("known_five", proved_lower(profile, n, F(382, 1000)).proof)
            larger = replace(REFERENCE, max_riffle_cards=51)
            self.assertNotIn("known_five", proved_lower(larger, n, F(1, 3)).proof)
        self.assertNotIn("known_five", proved_lower(REFERENCE, 98, F(1, 3)).proof)

    def test_packet_coverage(self):
        # At equality a position can still be confined to a pair of
        # hands. Moving just below it forces one more join.
        profile = replace(REFERENCE, max_riffle_cards=8)
        self.assertIn("known_cover 2 0 ", proved_lower(profile, 17, F(1, 17)).proof)
        self.assertIn("known_cover 2 1 ", proved_lower(profile, 17, F(1, 34)).proof)
        self.assertNotIn("known_cover", proved_lower(REFERENCE, 200, F(3, 4)).proof)

    def test_packet_allocations(self):
        for n, setup, joins in [(150, 2, 5), (199, 3, 9), (200, 3, 9),
                                (201, 4, 9), (500, 9, 35), (1000, 19, 91)]:
            low = proved_lower(REFERENCE, n, F(1, 3))
            self.assertIn(f"known_allocation {setup} {joins} ", low.proof)
            self.assertIn(f"(0, 1, {setup + joins})", low.proof)
            self.assertNotIn("known_cover", low.proof)
        profile = replace(REFERENCE, max_riffle_cards=35)
        self.assertIn("known_allocation 14 59 ", proved_lower(profile, 500, F(1, 3)).proof)
        # A fixed card ceases to rule out success at equality.
        self.assertNotIn("known_allocation", proved_lower(REFERENCE, 52, F(51, 52)).proof)
        self.assertIn("known_allocation", proved_lower(REFERENCE, 52, F(50, 52)).proof)

    def test_every_deck_in_one_hand(self):
        for n in range(2, 51):
            r = plan(REFERENCE, n, F(1, 100), proved=True)
            self.assertLess(0, r.lower_bound_seconds)
            self.assertLessEqual(r.lower_bound_seconds, r.incumbent_seconds)
        # the exhaustive search says 24 and 33
        self.assertEqual([plan(REFERENCE, 6, F(1, i), proved=True).incumbent_seconds for i in (100, 1000)], [24, 33])

    def test_every_deck_in_two_hands(self):
        got = {n: plan(REFERENCE, n, F(1, 10), proved=True) for n in (51, 60, 75, 98)}
        self.assertEqual([got[n].incumbent_seconds for n in (51, 60)], [104, 139])
        self.assertLess(got[60].ratio, 5)
        large = replace(REFERENCE, max_riffle_cards=90)
        self.assertEqual(plan(large, 100, F(1, 10), proved=True).incumbent_seconds, 119)
        for n, r in got.items():
            self.assertLess(0, r.lower_bound_seconds)
            self.assertLessEqual(r.incumbent_seconds, 169)
            self.assertEqual(sorted(interpret(REFERENCE, r.actions, n).final_layout[0]), list(range(n)))

    def test_ideal_riffles_only(self):
        with self.assertRaises(ValueError):
            plan(REFERENCE, 52, F(1, 100), proved=True, fault=F(1, 20))


if __name__ == "__main__":
    unittest.main()
