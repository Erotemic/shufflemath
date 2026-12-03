"""Regression tests for the deterministic fixed-size cut protocol (R1 / Task 3).

Independent exact-rational checks of the four-phase schedule constants landed in
`Shufflemath/FiniteDeck/DeterministicFixedCut.lean`:

- the minimal (187-riffle) schedule `[(24,23),(24,23),(24,23),(23,23)]` and the
  balanced (188-riffle) schedule `[(24,23),(24,23),(24,23),(24,23)]`, each at
  budget `q3 + sum of per-phase collision budgets < 1/1000`;
- the riffle counts (187 / 188) and the strict ordering (fewer riffles for the
  minimal schedule; a tighter sufficient bound for the balanced schedule);
- the exact cost exports: minimal = `3 * c_cut + 187 * c_riffle`, balanced =
  `3 * c_cut + 188 * c_riffle`.

These are the Python mirrors of the Lean theorems in
`Shufflemath.FiniteDeck.DeterministicFixedCut` — the Lean file is the certificate;
this test guards the numbers against silent drift.
"""
import sys
from fractions import Fraction as F
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from literature_model_checks import fixed_exchange_tv

EPS = F(1, 1000)
Q3_LEAN = F(
    172379525755689183991816396516567920780192827919620440221147749,
    6691837923759692633601708022649918108038775216019298375918637677488,
)

MINIMAL = [(24, 23), (24, 23), (24, 23), (23, 23)]
BALANCED = [(24, 23), (24, 23), (24, 23), (24, 23)]


def q3():
    return fixed_exchange_tv(99, 50, 25, 3)


def phase_budget(rL, rR):
    return F(1225, 2 ** rL) + F(1176, 2 ** rR)


def schedule_budget(phases):
    return q3() + sum(phase_budget(rL, rR) for rL, rR in phases)


def riffle_count(phases):
    return sum(rL + rR for rL, rR in phases)


class TestDeterministicFixedCut(unittest.TestCase):
    def test_q3_matches_lean_pin(self):
        self.assertEqual(q3(), Q3_LEAN)

    def test_minimal_riffle_count(self):
        self.assertEqual(riffle_count(MINIMAL), 187)

    def test_balanced_riffle_count(self):
        self.assertEqual(riffle_count(BALANCED), 188)

    def test_minimal_budget_below_thousandth(self):
        b = schedule_budget(MINIMAL)
        self.assertLess(b, EPS)

    def test_balanced_budget_below_thousandth(self):
        b = schedule_budget(BALANCED)
        self.assertLess(b, EPS)

    def test_minimal_has_fewer_riffles(self):
        self.assertLess(riffle_count(MINIMAL), riffle_count(BALANCED))

    def test_balanced_has_tighter_budget(self):
        # The minimal schedule is minimal in *riffle count* (fewer actions);
        # the balanced schedule is tighter in the sufficient budget.
        self.assertLess(schedule_budget(BALANCED), schedule_budget(MINIMAL))

    def test_minimal_cost_export(self):
        # 3 cuts + 187 riffles at unit costs.
        self.assertEqual(3 + riffle_count(MINIMAL), 190)

    def test_balanced_cost_export(self):
        self.assertEqual(3 + riffle_count(BALANCED), 191)


if __name__ == "__main__":
    unittest.main()
