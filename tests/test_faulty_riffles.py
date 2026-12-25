"""Riffles that do nothing with some probability (experiments/human_shuffle/faulty.py)."""
import os
import sys
import unittest
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle.bounds import (  # noqa: E402
    charged_cuts_time_lower_bound, pass_gaps_needed)
from experiments.human_shuffle.defects import two_card_defective_tv  # noqa: E402
from experiments.human_shuffle.faulty import fewest_passes, pile_tv  # noqa: E402
from experiments.human_shuffle.planner import plan  # noqa: E402
from experiments.human_shuffle.profile import load_profile  # noqa: E402
from experiments.human_shuffle.two_sided import phase_errors  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REF = load_profile(os.path.join(ROOT, "examples/profiles/reference_constant_time.json"))


def one_pass(law, s):
    """One ideal riffle of all orders of s cards, by brute force over the words."""
    out = {}
    for deck, p in law.items():
        for word in range(2 ** s):
            bits = [word >> i & 1 for i in range(s)]
            top, low = iter(deck[:bits.count(0)]), iter(deck[bits.count(0):])
            new = tuple(next(low if b else top) for b in bits)
            out[new] = out.get(new, 0) + p / 2 ** s
    return out


class Faulty(unittest.TestCase):
    def test_one_pile_against_enumeration(self):
        for s, fault in ((2, F(1, 5)), (4, F(1, 10)), (4, F(2, 3))):
            law = {tuple(range(s)): F(1)}
            for r in range(5):
                tv = sum(abs(law.get(d, 0) - F(1, factorial(s))) for d in permutations(range(s))) / 2
                self.assertEqual(tv, pile_tv(s, r, fault))
                # Lean: faulty_riffles_tv
                self.assertLessEqual(tv, F(s * (s - 1), 2) * ((1 + fault) / 2) ** r)
                good = one_pass(law, s)
                law = {d: fault * law.get(d, 0) + (1 - fault) * p for d, p in good.items()}
        for r in range(6):
            self.assertEqual(pile_tv(2, r, F(1, 5)), two_card_defective_tv(F(1, 5), r))

    def test_phase_errors_against_all_decks(self):
        """Piles of 4 and 3 before, behind and between ideal phases, from fixed decks."""
        sizes, table = (4, 3), ((2, 2), (2, 1))
        route, fault = [0, 1, 4, 5, 2, 3, 6], F(1, 4)

        def weights(s, r):      # by order of the pile
            out = {}
            for q in permutations(range(s)):
                desc = sum(q.index(i) > q.index(i + 1) for i in range(s - 1))
                out[q] = 1 / factorial(s) if r is None else float(sum(
                    comb(r, k) * fault ** (r - k) * (1 - fault) ** k
                    * F(comb(2 ** k + s - 1 - desc, s), 2 ** (k * s)) for k in range(r + 1)))
            return out

        def phase(law, r):
            for lo, s in ((0, 4), (4, 3)):
                out, w = {}, weights(s, r)
                for e, v in law.items():
                    for q, x in w.items():
                        key = e[:lo] + tuple(e[lo + y] for y in q) + e[lo + s:]
                        out[key] = out.get(key, 0) + x * v
                law = out
            return law

        def move(law):
            return {tuple(e[y] for y in route): v for e, v in law.items()}

        def error(law, r):
            good, bad = phase(law, None), phase(law, r)
            return {e: bad.get(e, 0) - v for e, v in good.items()}

        def norm(law):
            return sum(map(abs, law.values())) / 2

        start = {tuple(range(7)): 1.0}
        behind = move(phase(start, None))
        for r in (4, 7):
            big, head, _, _, _, ahead, both = map(float, phase_errors(sizes, (r, r), table, table, fault))
            first, second = error(start, r), error(behind, r)
            self.assertLessEqual(norm(first), big + 1e-12)
            self.assertLessEqual(norm(second), head + 1e-12)
            self.assertLessEqual(norm(phase(move(first), None)), ahead + 1e-12)
            self.assertLessEqual(norm(phase(move(second), None)), both + 1e-12)

    def test_no_faults_is_the_ideal_case(self):
        table = ((13, 12), (12, 13))
        self.assertEqual(phase_errors((25, 25), (9, 9), table, table),
                         phase_errors((25, 25), (9, 9), table, table, F(0)))
        self.assertEqual(plan(REF, 52, F(1, 100)).incumbent_seconds,
                         plan(REF, 52, F(1, 100), fault=F(0)).incumbent_seconds)

    def test_bounds_grow_with_the_fault(self):
        for n in (52, 200, 1000):
            gaps = [pass_gaps_needed(n, F(1, 1000), 5, f) for f in (F(0), F(1, 20), F(1, 5), F(1, 2))]
            self.assertEqual(gaps, sorted(gaps))
        # Never above what is reached.
        for n in range(2, 13):
            for f in (F(1, 10), F(1, 2)):
                r, _ = fewest_passes(n, F(1, 100), f)
                self.assertLessEqual(charged_cuts_time_lower_bound(REF, n, F(1, 100), f)[0],
                                     r * REF.cost("riffle", s=n))

    def test_plans(self):
        for n, fault, seconds in ((52, F(1, 20), 113), (100, F(1, 20), 223), (100, F(1, 5), 295)):
            res = plan(REF, n, F(1, 100), fault=fault)
            self.assertEqual(res.status, "BOUNDED")
            self.assertLessEqual(res.incumbent_seconds, seconds)
            self.assertLessEqual(res.tv_upper, F(1, 100))
            self.assertLess(res.lower_bound_seconds, res.incumbent_seconds)
        self.assertEqual(plan(REF, 1, F(1, 100), fault=F(1, 5)).status, "OPTIMAL")


if __name__ == "__main__":
    unittest.main()
