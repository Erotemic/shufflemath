"""Independent checks of the first-phase packet certificate."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial
from pathlib import Path
import unittest

from experiments.human_shuffle.actions import interpret
from experiments.human_shuffle.packet_moments import packet_moment, packet_pair_counts
from experiments.human_shuffle.planner import plan
from experiments.human_shuffle.probability import eulerian
from experiments.human_shuffle.profile import load_profile
from experiments.human_shuffle.tv import point_mass, riffle_steps
from experiments.human_shuffle.two_halves import ahead_bound, packet_plan

REF = load_profile(Path(__file__).resolve().parents[1] / "examples/profiles/reference_constant_time.json")


class TestPacketMoments(unittest.TestCase):
    def test_every_pair_by_inverse_descents(self):
        for size in range(1, 8):
            for take in range(size+1):
                # Bucket all orders by the actual set of names above the cut.
                groups = {}
                for order in permutations(range(size)):
                    key = frozenset(order[:take])
                    d = sum(order.index(i) > order.index(i+1) for i in range(size-1))
                    groups.setdefault(key, Counter())[d] += 1
                expected = tuple(tuple(sum(h[i]*h[j] for h in groups.values())
                                       for j in range(size)) for i in range(size))
                self.assertEqual(packet_pair_counts(size, take), expected)

    def test_literal_forward_packets(self):
        for size in range(2, 7):
            law = point_mass(tuple(range(size)))
            for passes in range(4):
                for take in range(size+1):
                    top = Counter()
                    for deck, mass in law.items():
                        top[frozenset(deck[:take])] += mass
                    actual = comb(size, take) * sum(x*x for x in top.values())
                    self.assertEqual(packet_moment(size, take, passes), actual)
                    self.assertLessEqual(actual, ahead_bound(size, take, passes))
                law = riffle_steps(law, 0, size, 1)

    def test_full_size_margins(self):
        for size in (49, 50):
            counts = packet_pair_counts(size, 25)
            orders = factorial(25)*factorial(size-25)
            self.assertEqual(list(map(sum, counts)), [x*orders for x in eulerian(size)])
            self.assertEqual(tuple(zip(*counts)), counts)
            self.assertEqual(packet_moment(size, 25, 0), comb(size, 25))
            self.assertLess(packet_moment(size, 25, 5), F("1.608"))

    def test_prices_and_scope(self):
        for n in (99, 100):
            for d, r, c, seconds, upper in [
                (3, 9, 6, 142, F("0.298307")), (10, 11, 7, 160, F("0.095596")),
            ]:
                target = F(1, d)
                p, = packet_plan(n, 50, target)
                self.assertEqual(p.riffles, ((5, 5), (r, r), (c, c)))
                self.assertLessEqual(p.middle + p.ends, p.bound)
                self.assertLessEqual(p.bound, upper)
                result = plan(REF, n, target)
                self.assertEqual(result.incumbent_seconds, seconds)
                self.assertEqual(result.tv_upper, p.bound)
                self.assertIn("paper proof + exact Python", " ".join(result.notes))
                self.assertEqual(interpret(REF, result.actions, n).total_seconds, seconds)
                self.assertEqual([a.args[1] for a in result.actions if a.kind == "riffle"],
                                 [5, 5, r, r, c, c])
                checked = plan(REF, n, target, proved=True)
                self.assertEqual(checked.incumbent_seconds, seconds+9)
            self.assertFalse(list(packet_plan(n, 49, F(1, 3))))
            self.assertFalse(list(packet_plan(n, 50, F(1, 100))))


if __name__ == "__main__":
    unittest.main()
