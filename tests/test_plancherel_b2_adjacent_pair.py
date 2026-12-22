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


if __name__ == "__main__":
    unittest.main()