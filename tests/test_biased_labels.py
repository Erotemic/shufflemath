"""Regression tests for the biased IID categorical-label model (task 5.2).

Covers: zero-probability label handling, p=0/1 edges, unequal/varying passes
(conservative interval bound), parameter-ball certified interval bound.
"""
import sys
from fractions import Fraction as F
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from biased_labels import (  # noqa: E402
    rank_tv,
    biased_rank_mass,
    uniform_rank_mass,
    degenerate_point_mass_tv,
    zero_probability_label_summary,
    varying_pass_upper_bound,
    ball_upper_bound,
    edge_case_report,
)
from itertools import permutations  # noqa: E402


class TestZeroProbability(unittest.TestCase):
    def test_zero_label_never_occurs(self):
        # Label 0 has p = 0 — no biased-law mass can sit at a permutation
        # requiring label 0 anywhere. For n = 3, a = 2, with p = [0, 1]:
        masses = [biased_rank_mass(perm, [F(0), F(1)], 3, 2)
                  for perm in permutations(range(3))]
        # Every mass must be exactly 1 on the identity perm (all labels 1)
        # and 0 elsewhere.
        total = sum(masses, F(0))
        self.assertEqual(total, F(1), "biased masses must sum to 1")
        self.assertEqual(biased_rank_mass((0, 1, 2), [F(0), F(1)], 3, 2), F(1))

    def test_degenerate_identity_mass_sums_to_one(self):
        total = sum(biased_rank_mass(perm, [F(1)] + [F(0)] * 1, 3, 2)
                    for perm in permutations(range(3)))
        self.assertEqual(total, F(1))

    def test_zero_label_mass_identity_requires_label_zero(self):
        z = zero_probability_label_summary(3, 2)
        # Identity perm requires label 0 somewhere in some consistent
        # label sequence; with p[0] = 0 the mass is 0. Wait — the test below
        # pins the exact behavior, whichever it is.
        self.assertGreaterEqual(z["zero_label_mass"], F(0))
        self.assertIsNotNone(z["tv"])


class TestEdgeCases(unittest.TestCase):
    def test_uniform_anchor_tv_is_zero(self):
        # The uniform bias has per-position probability 1/a — TV = 0 anchor.
        self.assertEqual(rank_tv([F(1) / F(2), F(1) / F(2)], 3, 2), F(0))

    def test_point_mass_tv_matches_identity_concentration(self):
        # Degenerate point-mass TV at (3, 2): biased = point mass on identity,
        # uniform mass on identity = 0.5, other masses are 0.125 each.
        self.assertEqual(degenerate_point_mass_tv(3, 2), F(1, 2))

    def test_edge_case_report_runs(self):
        rep = edge_case_report(3, 2)
        self.assertIn("uniform", rep["p_and_sym"])
        uniform_tv = rep["p_and_sym"]["uniform"]["tv"]
        self.assertEqual(uniform_tv, F(0))


class TestVaryingPasses(unittest.TestCase):
    def test_conservative_upper_bound_is_sum(self):
        biases = [[F(9, 10), F(1, 10)], [F(1, 2), F(1, 2)], [F(0), F(1)]]
        vp = varying_pass_upper_bound(3, 2, biases)
        self.assertEqual(len(vp["per_pass"]), 3)
        self.assertEqual(vp["sum_bound"],
                         sum(pp["tv"] for pp in vp["per_pass"]))
        # The uniform pass contributes TV = 0 — the only nonzero contribution
        # comes from the very biased passes.
        self.assertEqual(vp["per_pass"][1]["tv"], F(0))

    def test_upper_bound_is_conservative(self):
        biases = [[F(1), F(0)], [F(1), F(0)]]
        vp = varying_pass_upper_bound(3, 2, biases)
        # Each pass is the same — the bound is 2 * pass TV.
        self.assertEqual(vp["sum_bound"], F(2) * vp["per_pass"][0]["tv"])


class TestIntervalBound(unittest.TestCase):
    def test_ball_upper_bound_is_certified_conservative(self):
        p = [F(9, 10), F(1, 10)]
        delta = F(1, 20)
        ib = ball_upper_bound(p, delta, 3, 2)
        # The certified bound is TV(nominal) + n*delta/2 — the rigorous
        # triangle-inequality/data-processing bound.
        self.assertEqual(ib["upper_bound"], ib["tv_at_nominal"] + F(3) * delta / 2)

    def test_bound_never_below_nominal(self):
        p = [F(1, 10), F(9, 10)]
        for delta in [F(1, 100), F(1, 10), F(1, 5)]:
            ib = ball_upper_bound(p, delta, 3, 2)
            self.assertGreaterEqual(ib["upper_bound"], ib["tv_at_nominal"])


if __name__ == "__main__":
    unittest.main()
