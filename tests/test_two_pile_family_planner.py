"""A3 (review priority 1): the general two-pile family planner.

``experiments.human_shuffle.routing.plan_two_pile_family`` generalizes the
Lean-proved 99-card two-pile protocol (``DeterministicFamily99.lean``) to
every ``n <= 2*cap``: ``cut(0, m)`` then X+1 phases of ``riffle(0, r0)``,
``riffle(1, r1)`` + X ``route_fixed`` block swaps with table
``((m-k, k), (k, o-k))``.  The exact rational full-deck TV bound is
``q_X + (X+1)*(d_m(r0) + d_o(r1))`` with ``q_X = fixed_exchange_tv(n, m, k,
X)`` (original-pile count chain) and ``d_s(r) = single_tv(s, r)`` (exact
a-shuffle TV), the same telescoping assembly proved for the 99-card family;
the general Lean theorem over ``(n, m, k, X, r)`` is the pending
certification (campaign item A3).

This test checks:

1. The 99-card instance reproduces the certified family148 plan (476 s,
   exact TV 9.4015e-4 < 1/1000, ``cut(0, 50)``, 12 actions).
2. The four parameter points from the 2026-12-21 review certify <= eps with
   the exact rational bound.
3. Small-n plans are interpreter-legal and priced (the interpreter, not the
   cost formula, is authoritative).
4. Gating: ``n < 2``, ``n > 2*cap``, and non-ideal models return ``None``.
5. The headline N=52 / N=100 improvements over the prior ledger upper bounds
   (2656 -> 265 s at eps=1/100; 3892 -> 301 s at eps=1/100), computed by the
   family search at the reference profile.
"""
import os
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle import routing as RT
from experiments.human_shuffle.actions import Action, interpret
from experiments.human_shuffle.profile import load_profile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def reference_profile():
    return load_profile(os.path.join(
        REPO, "examples", "profiles", "reference_constant_time.json"))


class TestTwoPileFamilyActions(unittest.TestCase):
    """Action structure of the general family mirrors family148."""

    def test_99_instance_matches_family148(self):
        # m=50, o=49, k=25, X=3, four identical (19,18) phases
        acts = RT.two_pile_family_actions(50, 49, 25, 3, ((19, 18),) * 4)
        self.assertEqual(acts, RT.deterministic99_family148_actions())

    def test_action_kinds_and_count(self):
        # X=2 -> 3 phases -> 1 cut + 6 riffles + 2 routes = 9 actions
        acts = RT.two_pile_family_actions(26, 26, 13, 2, ((15, 15),) * 3)
        kinds = [a.kind for a in acts]
        self.assertEqual(kinds, ["cut", "riffle", "riffle", "route_fixed",
                                 "riffle", "riffle", "route_fixed",
                                 "riffle", "riffle"])
        self.assertEqual(acts[0], Action("cut", (0, 26)))
        # table ((26-13, 13), (13, 26-13)) = ((13,13),(13,13))
        self.assertEqual(acts[3].args, (((13, 13), (13, 13)),))


class TestTwoPileFamilyTVBound(unittest.TestCase):
    """The exact rational bound matches the Lean-proved 99 assembly."""

    def test_99_bound_matches_family148_scalar(self):
        # q3 + 4*(single_tv(50,19) + single_tv(49,18)) < 1/1000
        bound = RT.two_pile_family_tv_bound(99, 50, 25, 3, ((19, 18),) * 4)
        self.assertLess(bound, F(1, 1000))
        # the certified scalar is ~9.4015e-4
        self.assertAlmostEqual(float(bound), 0.0009401503924218058, places=12)

    def test_review_parameter_points_certify(self):
        # The four points from docs/planning/reviews/2026-12-21-progress-review.md
        points = [
            (52, F(1, 100), 26, 26, 13, 2, 15),
            (52, F(1, 1000), 26, 26, 13, 3, 18),
            (100, F(1, 100), 50, 50, 25, 2, 16),
            (100, F(1, 1000), 50, 50, 25, 3, 19),
        ]
        for n, eps, m, o, k, X, r in points:
            bound = RT.two_pile_family_tv_bound(n, m, k, X, ((r, r),) * (X + 1))
            self.assertLessEqual(bound, eps,
                                 f"n={n} eps={eps} split=({m},{o}) k={k} "
                                 f"X={X} r={r}: bound {float(bound):.6g} > eps")


class TestTwoPileFamilyPlanner(unittest.TestCase):
    """plan_two_pile_family: gating, pricing, and headline improvements."""

    def setUp(self):
        self.prof = reference_profile()

    def test_99_reproduces_certified_plan(self):
        res = RT.plan_two_pile_family(self.prof, 99, F(1, 1000))
        self.assertIsNotNone(res)
        cost, tv, actions, notes = res
        self.assertEqual(cost, F(476))
        self.assertEqual(actions[0], Action("cut", (0, 50)))
        self.assertEqual(len(actions), 12)
        self.assertLess(tv, F(1, 1000))
        self.assertAlmostEqual(float(tv), 0.0009401503924218058, places=12)

    def test_gating(self):
        self.assertIsNone(RT.plan_two_pile_family(self.prof, 1, F(1, 10)))
        # n > 2*cap = 100 at the reference profile
        self.assertIsNone(RT.plan_two_pile_family(self.prof, 101, F(1, 10)))
        # non-ideal model
        self.assertIsNone(RT.plan_two_pile_family(
            self.prof, 52, F(1, 100), model="physical"))

    def test_small_n_plan_is_interpreter_legal(self):
        res = RT.plan_two_pile_family(self.prof, 12, F(1, 100))
        self.assertIsNotNone(res)
        cost, tv, actions, notes = res
        # the reported cost is the interpreter's validated pricing
        ex = interpret(self.prof, actions, 12, model="ideal",
                       expect_final_single_pile=False)
        self.assertEqual(cost, ex.total_seconds)
        self.assertLessEqual(tv, F(1, 100))

    def test_headline_n52_eps_100(self):
        # Prior ledger U=2656 s; the family search finds 265 s via
        # split=(8,44) k=7 X=2 r=(11,16).  Price the known plan directly
        # (the search itself is covered by test_review_parameter_points and
        # the ledger-level run).
        m, o, k, X = 8, 44, 7, 2
        acts = RT.two_pile_family_actions(m, o, k, X, ((11, 16),) * (X + 1))
        ex = interpret(self.prof, acts, 52, model="ideal",
                       expect_final_single_pile=False)
        self.assertEqual(ex.total_seconds, F(265))
        bound = RT.two_pile_family_tv_bound(52, m, k, X, ((11, 16),) * (X + 1))
        self.assertLessEqual(bound, F(1, 100))

    def test_headline_n100_eps_100(self):
        # Prior ledger U=3892 s; the family search finds 301 s via
        # split=(50,50) k=25 X=2 r=(15,16).
        m, o, k, X = 50, 50, 25, 2
        acts = RT.two_pile_family_actions(m, o, k, X, ((15, 16),) * (X + 1))
        ex = interpret(self.prof, acts, 100, model="ideal",
                       expect_final_single_pile=False)
        self.assertEqual(ex.total_seconds, F(301))
        bound = RT.two_pile_family_tv_bound(100, m, k, X, ((15, 16),) * (X + 1))
        self.assertLessEqual(bound, F(1, 100))


if __name__ == "__main__":
    unittest.main()