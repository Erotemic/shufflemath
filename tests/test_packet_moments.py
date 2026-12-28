"""Independent checks of the first-phase packet certificate."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import comb, factorial
from pathlib import Path
import unittest

from experiments.human_shuffle.actions import interpret
from experiments.human_shuffle.packet_damping import (
    first_rank, input_moment_bound, input_sign_sq, one_packet_chi2, packet_factors, sign_mass,
)
from experiments.human_shuffle.packet_moments import packet_moment, packet_pair_counts
from experiments.human_shuffle.planner import plan
from experiments.human_shuffle.probability import eulerian, gsr_weights
from experiments.human_shuffle.profile import load_profile
from experiments.human_shuffle.tv import point_mass, riffle_steps
from experiments.human_shuffle.two_halves import (
    ahead_bound, damped_packet_plan, packet_plan, staggered_packet_plans,
)

REF = load_profile(Path(__file__).resolve().parents[1] / "examples/profiles/reference_constant_time.json")


class TestPacketMoments(unittest.TestCase):
    def test_input_packet_by_unused_slot_rank(self):
        # Lean deletes the first entry until the shared prefix ends.
        # Python instead counts choices of a subset around the join.
        def moment(t, u, r):
            weights = gsr_weights(t+u, r)

            @lru_cache(None)
            def walk(n, previous, drops):
                if n == 0:
                    return weights[drops][1]
                total = sum(walk(n-1, h, drops + (h < previous)) for h in range(n))
                # Two independent completions from exactly the same prefix.
                return total**2 if n == u else total

            return F(factorial(t+u) * walk(t+u, 0, 0),
                     factorial(u) * (1 << (2*r*(t+u))))

        for t, u in [(1, 1), (2, 4), (5, 2), (24, 25), (25, 24), (25, 25)]:
            for r in (0, 2, 7):
                self.assertEqual(moment(t, u, r), 1 + one_packet_chi2(t, u, r))

    def test_every_pair_by_inverse_descents(self):
        for size in range(1, 8):
            for take in range(size+1):
                # Bucket orders by the set or the entire ordered prefix.
                groups, ordered = {}, {}
                for order in permutations(range(size)):
                    key = frozenset(order[:take])
                    d = sum(order.index(i) > order.index(i+1) for i in range(size-1))
                    groups.setdefault(key, Counter())[d] += 1
                    ordered.setdefault(order[:take], Counter())[d] += 1
                for flag, buckets in ((False, groups), (True, ordered)):
                    expected = tuple(tuple(sum(h[i]*h[j] for h in buckets.values())
                                           for j in range(size)) for i in range(size))
                    self.assertEqual(packet_pair_counts(size, take, ordered=flag), expected)

    def test_literal_forward_packets(self):
        for size in range(2, 7):
            law = point_mass(tuple(range(size)))
            for passes in range(4):
                for take in range(size+1):
                    top, prefix, suffix = Counter(), Counter(), Counter()
                    for deck, mass in law.items():
                        top[frozenset(deck[:take])] += mass
                        prefix[deck[:take]] += mass
                        suffix[deck[size-take:]] += mass
                    actual = comb(size, take) * sum(x*x for x in top.values())
                    self.assertEqual(packet_moment(size, take, passes), actual)
                    self.assertLessEqual(actual, ahead_bound(size, take, passes))
                    for ordered in (prefix, suffix):
                        observed = comb(size, take)*factorial(take)*sum(x*x for x in ordered.values())
                        self.assertEqual(packet_moment(size, take, passes, ordered=True), observed)
                law = riffle_steps(law, 0, size, 1)

    def test_full_size_margins(self):
        for size in (49, 50):
            counts = packet_pair_counts(size, 25)
            orders = factorial(25)*factorial(size-25)
            self.assertEqual(list(map(sum, counts)), [x*orders for x in eulerian(size)])
            self.assertEqual(tuple(zip(*counts)), counts)
            self.assertEqual(packet_moment(size, 25, 0), comb(size, 25))
            self.assertLess(packet_moment(size, 25, 5), F("1.608"))
            for take in {25, size-25}:
                ordered = packet_pair_counts(size, take, ordered=True)
                self.assertEqual(list(map(sum, ordered)),
                                 [x*factorial(size-take) for x in eulerian(size)])
                self.assertEqual(tuple(zip(*ordered)), ordered)

    def test_first_run_recurrence(self):
        # Lean groups words by first run length. Python groups by the
        # number of runs in each packet. Compare evaluations over integers.
        for x, y in [(0, 0), (1, 1), (2, 3), (19, 7)]:
            def evaluate(row, z):
                return sum(a*z**i for i, a in enumerate(row))

            @lru_cache(None)
            def run(k):
                row = eulerian(k)
                return evaluate(row, x) * evaluate(row, y)

            @lru_cache(None)
            def batch(a, b, down):
                if not (a or b):
                    return 1
                transition = x*y if down and b else 1
                return transition * sum(
                    comb(a, k)**2 * run(k) * batch(b, a-k, not down)
                    for k in range(1, a+1))

            for n, t in [(7, 0), (7, 1), (7, 7), (49, 25), (50, 25)]:
                counts = packet_pair_counts(n, t)
                self.assertEqual(evaluate([evaluate(row, y) for row in counts], x),
                                 batch(t, n-t, False) + batch(n-t, t, True))

    def test_input_packets(self):
        # Here the names in a packet are averaged *before* the forward
        # riffles. The first-phase calculation averages output slots.
        for n in range(2, 7):
            law = point_mass(tuple(range(n)))
            for passes in range(4):
                for t in range(1, n):
                    one, both, signed = Counter(), Counter(), Counter()
                    for order, mass in law.items():
                        positions = tuple(order.index(i) for i in range(t))
                        one[positions] += mass
                        both[frozenset(positions)] += mass
                        parity = sum(x > y for j, y in enumerate(order[:t]) for x in order[:j])
                        signed[order[t:]] += (-1)**parity * mass
                    self.assertEqual(factorial(n)//factorial(n-t) * sum(x*x for x in one.values()),
                                     1+one_packet_chi2(t, n-t, passes))
                    self.assertLessEqual(comb(n, t)*sum(x*x for x in both.values()),
                                         input_moment_bound(t, n-t, passes))
                    if t >= 2:
                        self.assertLessEqual(sum(map(abs, signed.values())), sign_mass(n, t, passes))
                law = riffle_steps(law, 0, n, 1)

    def test_input_parity(self):
        # Independently sum the signed weights over the first six names
        # on a seven-card deck, with the outside name's position fixed.
        law = point_mass(tuple(range(7)))
        for passes in range(5):
            signed = Counter()
            for order, mass in law.items():
                names = [i for i in order if i < 6]
                inversions = sum(x > y for j, y in enumerate(names) for x in names[:j])
                signed[order.index(6)] += (-1)**inversions * mass
            self.assertLessEqual(7 * sum(x*x for x in signed.values()), input_sign_sq(7, passes))
            if passes < 4:
                law = riffle_steps(law, 0, 7, 1)
        with self.assertRaises(ValueError):
            input_sign_sq(5, 2)

    def test_packet_operator_factors(self):
        for t in (24, 25):
            self.assertEqual(tuple(map(sum, zip(*first_rank(t)))), eulerian(t))
            constant, centered = packet_factors(25, t, 7)
            self.assertLess(constant, F(104, 100))
            self.assertLess(centered, F(16, 1000))
            self.assertLess(input_sign_sq(25+t, 7), min(centered, F(9, 1000)))
        with self.assertRaises(ValueError):
            packet_factors(16, 25, 7)

    def test_prices_and_scope(self):
        for n in (99, 100):
            for d, r, c, upper in [
                (3, 9, 6, F("0.298307")), (10, 11, 7, F("0.095596")),
            ]:
                target = F(1, d)
                p, = packet_plan(n, 50, target)
                self.assertEqual(p.riffles, ((5, 5), (r, r), (c, c)))
                self.assertLessEqual(p.middle + p.ends, p.bound)
                self.assertLessEqual(p.bound, upper)
                checked = plan(REF, n, target, proved=True)
                damped, = damped_packet_plan(n, 50, target)
                result = plan(REF, n, target)
                seconds = 136 if d == 3 else 148
                middle = 7 if d == 3 else 9
                self.assertEqual(checked.incumbent_seconds, seconds)
                self.assertEqual(checked.lower_bound_seconds, 53)
                self.assertLess(checked.incumbent_seconds, 3 * checked.lower_bound_seconds)
                self.assertEqual(checked.tv_upper, target)
                if d == 3:
                    shorter = list(staggered_packet_plans(n, 50, target))
                    self.assertEqual([p.riffles[1] for p in shorter], [(7, 6), (6, 7)])
                    for candidate in shorter:
                        self.assertLessEqual(candidate.ends + candidate.middle, candidate.bound)
                        self.assertLessEqual(candidate.bound, F("0.318177"))
                    self.assertEqual(result.tv_upper, shorter[0].bound)
                    self.assertIn("exact Python", " ".join(result.notes))
                else:
                    self.assertEqual(result.actions, checked.actions)
                self.assertEqual(damped.riffles, ((5, 5), (middle, middle), (7, 7)))
                self.assertLessEqual(damped.ends + damped.middle, damped.bound)
                self.assertLessEqual(damped.bound, F("0.213565" if d == 3 else "0.099271"))
                self.assertIn("Lean", " ".join(checked.notes))
                self.assertEqual(interpret(REF, result.actions, n).total_seconds, 133 if d == 3 else 148)
                self.assertEqual([a.args[1] for a in result.actions if a.kind == "riffle"],
                                 [5, 5, middle, 6 if d == 3 else middle, 7, 7])
            self.assertFalse(list(packet_plan(n, 49, F(1, 3))))
            self.assertFalse(list(packet_plan(n, 50, F(1, 100))))


if __name__ == "__main__":
    unittest.main()
