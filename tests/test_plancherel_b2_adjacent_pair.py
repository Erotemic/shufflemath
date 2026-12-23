"""Tests for the B2 adjacent-pair survival ingredient.

Pins the exact fact behind review step 6 (B2 lower bound):
in one GSR pass on an s-card pile, adjacent-and-in-order cards stay
adjacent-and-in-order with probability exactly 1/2 + 2^-s, at every
position.  Structural proof + validation:
``dev/human_shuffle_planner/plancherel_b2_lower_bound.py``.
"""
from __future__ import annotations

import importlib.util
import sys
import unittest
from fractions import Fraction
from pathlib import Path

_REPO = Path(__file__).resolve().parents[1]
_SCRIPT = _REPO / "dev" / "human_shuffle_planner" / "plancherel_b2_lower_bound.py"


def _load_module():
    spec = importlib.util.spec_from_file_location("b2_lower_bound", _SCRIPT)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["b2_lower_bound"] = mod
    spec.loader.exec_module(mod)
    return mod


b2 = _load_module()


class TestAdjacentPairSurvival(unittest.TestCase):
    def test_closed_form_matches_target_all_positions(self):
        # Exact 1/2 + 2^-s at every position, s = 2..30 (structural proof).
        for s in range(2, 31):
            target = Fraction(1, 2) + Fraction(1, 2 ** s)
            for x in range(s - 1):
                self.assertEqual(b2.closed_form_prob(s, x), target,
                                 msg=f"s={s} x={x}")

    def test_brute_force_cross_check(self):
        # Literal 2^s-word GSR enumeration agrees, s = 2..14 (2^14 = 16384).
        for s in range(2, 15):
            target = Fraction(1, 2) + Fraction(1, 2 ** s)
            for x in range(s - 1):
                self.assertEqual(b2.brute_force_prob(s, x), target,
                                 msg=f"s={s} x={x}")

    def test_count_is_position_independent(self):
        # The word count 2^(s-1)+1 is the same for every x — the position
        # independence the review's bound relies on.
        for s in (2, 5, 10, 17):
            self.assertEqual(b2.adjacent_pair_survival_count(s), 2 ** (s - 1) + 1)
            counts = {b2.brute_force_prob(s, x) for x in range(s - 1)}
            self.assertEqual(len(counts), 1, msg=f"s={s}")

    def test_review_range_s2_to_11_pinned(self):
        # The review verified s = 2..11; pin that range exactly.
        for s in range(2, 12):
            target = Fraction(1, 2) + Fraction(1, 2 ** s)
            for x in range(s - 1):
                self.assertEqual(b2.closed_form_prob(s, x), target)

    def test_module_verify_runs(self):
        # The module's own verify() passes at its default ranges.
        b2.verify(max_closed_form=20, max_brute=12)

    def test_review_86_pass_accounting_reproduced(self):
        # The reviewer's no-cuts sketch: N=500, 50-card piles, eps=1/1000
        # gives exactly 86 passes (258 s); eps=1/100 gives 65 (195 s).
        self.assertEqual(b2.bit_accounting_passes(500, 50, 1 / 1000), 86)
        self.assertEqual(b2.bit_accounting_passes(500, 50, 1 / 100), 65)

    def test_pair_transition_closed_form(self):
        # f(s,a,b): closed form vs brute-force word enumeration, all (a,b).
        for s in range(2, 12):
            for a in range(s):
                for b in range(s):
                    if a == b:
                        continue
                    self.assertEqual(b2.pair_transition_prob(s, a, b),
                                     b2.brute_force_pair(s, a, b),
                                     msg=f"s={s} a={a} b={b}")

    def test_pair_transition_special_values(self):
        # In-order adjacent: 1/2 + 2^-s (survival); reversed: 2^-s;
        # distant: C(s-1,|d|-1)/2^s, independent of a.
        from math import comb
        for s in range(2, 12):
            for a in range(s - 1):
                self.assertEqual(b2.pair_transition_prob(s, a, a + 1),
                                 Fraction(1, 2) + Fraction(1, 2 ** s))
            for a in range(1, s):
                self.assertEqual(b2.pair_transition_prob(s, a, a - 1),
                                 Fraction(1, 2 ** s))
            for d in range(2, s):
                vals = {b2.pair_transition_prob(s, a, a + d)
                        for a in range(s - d)}
                self.assertEqual(vals,
                                 {Fraction(comb(s - 1, d - 1), 2 ** s)},
                                 msg=f"s={s} d={d}")

    def test_gain_term_bound(self):
        # beta_s = C(s-1, floor((s-1)/2))/2^s caps every distant transition;
        # it is NOT exponentially small (theta(1/sqrt(s))).
        from math import comb
        for s in range(3, 12):
            beta = Fraction(comb(s - 1, (s - 1) // 2), 2 ** s)
            for a in range(s):
                for b in range(s):
                    if abs(b - a) >= 2:
                        self.assertLessEqual(b2.pair_transition_prob(s, a, b),
                                             beta, msg=f"s={s} a={a} b={b}")
        # beta_50 ~ 0.056: the gain term is macroscopic.  (The "50-action
        # refutation" of the no-cuts accounting formerly cited here was a
        # units error, corrected 2026-12-23: 50 riffle actions x r=22 passes
        # = 1100 passes, not 50.  The gain-safe accounting is the doubly
        # stochastic matrix A = aM, guide 2 §1.2.)
        self.assertAlmostEqual(float(b2.pair_transition_prob(50, 0, 25)),
                               float(Fraction(comb(49, 24), 2 ** 50)),
                               places=12)


if __name__ == "__main__":
    unittest.main()