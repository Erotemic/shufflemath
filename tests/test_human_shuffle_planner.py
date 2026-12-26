"""H0/H1 acceptance tests for the human-time shuffle planner.

Validates the profile schema, the plan interpreter, and the exact
minimum-time oracle — including against the goal-supplied reference
controls (``dev/human_shuffle_planner/reference.py``), so the oracle is
checked on literal forward GSR semantics, not against itself.
"""
import importlib.util
import json
import os
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.literature_model_checks import single_tv
from experiments.human_shuffle.profile import (
    HumanProfile, ProfileError, eval_cost_expression, load_profile,
    synthetic_profile,
)
from experiments.human_shuffle.actions import (
    Action, PlanError, interpret, initial_layout, flat_deck,
)
from experiments.human_shuffle import tv as TV
from experiments.human_shuffle.oracle import (
    exact_min_time, exact_single_pile_min_passes,
)
from experiments.human_shuffle.planner import plan

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_reference():
    spec = importlib.util.spec_from_file_location(
        "hsp_reference",
        os.path.join(REPO, "dev", "human_shuffle_planner", "reference.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


REF = load_reference()


class TestProfile(unittest.TestCase):
    def test_example_profiles_load(self):
        for name in ("reference_constant_time", "slow_riffles",
                     "slow_handling", "size_dependent_example"):
            prof = load_profile(
                os.path.join(REPO, "examples", "profiles", f"{name}.json"))
            self.assertEqual(prof.provenance, "synthetic")
            self.assertTrue(prof.has_cost("riffle"))
            self.assertTrue(prof.has_cost("cut"))
            self.assertTrue(prof.has_cost("stack"))

    def test_formula_evaluation_exact(self):
        self.assertEqual(
            eval_cost_expression("1 + s/10", {"s": F(50)}), F(6))
        self.assertEqual(
            eval_cost_expression("2 + min(k,s-k)/5", {"s": F(50), "k": F(20)}),
            F(6))
        self.assertEqual(
            eval_cost_expression("2 + min(k,s-k)/5", {"s": F(50), "k": F(49)}),
            F(11, 5))
        with self.assertRaises(ProfileError):
            eval_cost_expression("s +", {"s": F(1)})
        with self.assertRaises(ProfileError):
            eval_cost_expression("s / 0", {"s": F(1)})
        with self.assertRaises(ProfileError):
            eval_cost_expression("u + 1", {"s": F(1)})

    def test_missing_cost_is_error_not_zero(self):
        prof = synthetic_profile("x", 5, {"riffle": "3"})
        with self.assertRaises(ProfileError):
            prof.cost("cut", s=4, k=2)

    def test_zero_cost_rejected(self):
        with self.assertRaises(ProfileError):
            synthetic_profile("x", 5, {"riffle": "0"})

    def test_roundtrip(self):
        prof = load_profile(
            os.path.join(REPO, "examples", "profiles", "size_dependent_example.json"))
        again = HumanProfile.from_json(prof.to_json())
        self.assertEqual(prof, again)

    def test_bad_schema_version(self):
        doc = load_profile(
            os.path.join(REPO, "examples", "profiles", "slow_riffles.json")).to_json()
        doc["schema_version"] = 99
        with self.assertRaises(ProfileError):
            HumanProfile.from_json(doc)


class TestInterpreter(unittest.TestCase):
    def setUp(self):
        self.prof = load_profile(
            os.path.join(REPO, "examples", "profiles", "reference_constant_time.json"))

    def test_cut_stack_conservation_and_cost(self):
        # cut(0, 30) on 50 -> piles (30,20); stack them back; one riffle.
        actions = [Action("cut", (0, 30)), Action("stack", (0, 1)),
                   Action("riffle", (0, 3))]
        ex = interpret(self.prof, actions, 50)
        self.assertEqual(flat_deck(ex.final_layout), tuple(range(50)))
        self.assertEqual(len(ex.final_layout), 1)
        # cut cost 2, stack cost 2, three riffles at 3s = 9; total 13.
        self.assertEqual(ex.total_seconds, F(13))
        self.assertEqual(ex.stochastic_indices, (2,))

    def test_stack_past_a_pile_costs_a_move(self):
        cuts = [Action("cut", (0, 20)), Action("cut", (1, 10))]
        near = interpret(self.prof, cuts + [Action("stack", (0, 1))] * 2, 50)
        far = interpret(self.prof, cuts + [Action("stack", (0, 2)), Action("stack", (0, 1))], 50)
        self.assertEqual(near.total_seconds, F(8))
        self.assertEqual(far.total_seconds, F(9))

    def test_illegal_riffle_capacity(self):
        actions = [Action("riffle", (0, 1))]  # 50 > cap 50? equal: ok
        ex = interpret(self.prof, actions, 50)
        self.assertEqual(ex.total_seconds, F(3))
        actions = [Action("cut", (0, 25)), Action("riffle", (0, 1))]
        with self.assertRaises(PlanError):
            interpret(self.prof, actions, 50)  # riffle on a 25 pile is fine
        # Actually 25 <= 50 is legal; capacity failure needs a different case:
        prof1 = synthetic_profile("cap1", 1, {"riffle": "3", "cut": "2", "stack": "2"})
        with self.assertRaises(PlanError):
            interpret(prof1, [Action("riffle", (0, 1))], 4)

    def test_move_reorders_piles_without_touching_cards(self):
        actions = [Action("cut", (0, 20)), Action("move", (0, 1))]
        ex = interpret(self.prof, actions, 50, expect_final_single_pile=False)
        # After cut: piles (20 cards), (30 cards); move pile0 to index 1:
        # layout [(30-pile),(20-pile)].
        self.assertEqual([len(p) for p in ex.final_layout], [30, 20])
        self.assertEqual(ex.final_layout[0][0], 20)

    def test_final_layout_must_be_single_stack(self):
        with self.assertRaises(PlanError):
            interpret(self.prof, [Action("cut", (0, 25))], 50)

    def test_route_rejected_in_ideal_model(self):
        table = ((1, 1),)
        with self.assertRaises(PlanError):
            interpret(self.prof, [Action("route", (table,))], 2,
                      model="ideal")

    def test_route_requires_enabled_model(self):
        with self.assertRaises(PlanError):
            interpret(self.prof, [Action("route", (((1, 1),),))], 2,
                      model="randomized_counts")

    def test_route_cost_and_layout(self):
        prof = synthetic_profile(
            "rng", 50,
            {"riffle": "3", "cut": "2", "stack": "2", "move_chunk": "1",
             "sample_counts": "5"},
            randomized_counts_enabled=True)
        # Cut into two 2-card piles, riffle each, then route with the table
        # that swaps one card each way.
        table = ((1, 1), (1, 1))
        actions = [Action("cut", (0, 2)),
                   Action("riffle", (0, 2)), Action("riffle", (1, 2)),
                   Action("route", (table,)),
                   Action("stack", (0, 1)),
                   Action("riffle", (0, 2))]
        ex = interpret(prof, actions, 4, model="randomized_counts")
        # Realized destinations: dest0 gets source0's chunk then source1's
        # chunk; dest1 likewise — cards are physically permuted; the final
        # stack concatenates dest0 then dest1.
        self.assertEqual(flat_deck(ex.final_layout), (0, 2, 1, 3))
        # Route costs (reference profile: cut=2, stack=2, move=1, sample=5):
        #   source cuts: 2 sources x 1 cut = 4; dest stacks: 2 x 1 = 4;
        #   1 chunk carried past another = 1; consultation = 5.  Route = 14.
        #   Plus cut 2, two pre-riffles 2x(2x3)=12, re-stack 2, final
        #   riffle 2x3=6.
        self.assertEqual(ex.total_seconds, F(2) + F(12) + F(14) + F(2) + F(6))
        self.assertEqual(ex.model, "randomized_counts")

    def test_instruction_lines(self):
        prof = load_profile(
            os.path.join(REPO, "examples", "profiles", "reference_constant_time.json"))
        ex = interpret(prof, [Action("cut", (0, 25)), Action("riffle", (0, 5)),
                              Action("stack", (0, 1))], 50)
        lines = ex.instruction_lines()
        self.assertIn("Total:", lines[-1])
        self.assertTrue(any("GSR" in ln for ln in lines))

    def test_breakdown_adds_up(self):
        for name in ("reference_constant_time", "size_dependent_example"):
            prof = load_profile(os.path.join(REPO, "examples", "profiles", f"{name}.json"))
            table = ((5, 4, 4), (4, 5, 4), (4, 4, 5))
            ex = interpret(prof, [Action("cut", (0, 13)), Action("cut", (1, 13)), Action("riffle", (2, 3)),
                                  Action("route_fixed", (table,)), Action("move", (2, 0)),
                                  Action("stack", (0, 2)), Action("stack", (1, 0))], 39)
            parts = ex.breakdown(prof)
            self.assertEqual(sum(parts.values()), ex.total_seconds)
            self.assertEqual(parts["sample"], 0)
            self.assertTrue(all(parts[k] > 0 for k in ("riffle", "cut", "stack", "carry")))
            self.assertEqual(sum(ln[:3].strip().isdigit() for ln in ex.plain_lines()), 7)


class TestRoutePrice(unittest.TestCase):
    """A route costs what its cuts and stacks cost one by one."""

    def test_full_tables_step_by_step(self):
        from experiments.human_shuffle.actions import apply_action
        for name in ("reference_constant_time", "size_dependent_example"):
            prof = load_profile(os.path.join(REPO, "examples", "profiles", f"{name}.json"))
            for table in (((3, 4), (4, 3)), ((40, 2), (2, 0)),
                          ((5, 4, 4), (4, 5, 4), (4, 4, 5)),
                          tuple(tuple(4 + (i == j) for j in range(6)) for i in range(6))):
                n = sum(map(sum, table))
                layout = initial_layout(n)
                for row in table[:-1]:
                    layout, _ = apply_action(prof, layout, Action("cut", (len(layout) - 1, sum(row))), n)
                want, price = apply_action(prof, layout, Action("route_fixed", (table,)), n)
                total, at = F(0), 0
                for row in table:
                    chunks = [c for c in row if c]
                    for c in chunks[:-1]:
                        layout, x = apply_action(prof, layout, Action("cut", (at, c)), n)
                        total, at = total + x, at + 1
                    at += 1
                cells = [(i, j) for i, row in enumerate(table) for j, c in enumerate(row) if c]
                for j in range(len(table)):
                    first, *rest = [x for x in cells if x[1] == j]
                    for y in rest:
                        layout, x = apply_action(
                            prof, layout, Action("stack", (cells.index(first), cells.index(y))), n)
                        total += x
                        cells.remove(y)
                self.assertEqual(layout, want)
                self.assertEqual(price, total)


class TestTvAgainstReference(unittest.TestCase):
    def test_forward_noise_matches_reference(self):
        for s in range(1, 7):
            mine = dict(TV.forward_noise(s))
            theirs = dict(REF.forward_noise(s))
            self.assertEqual(sorted(mine), sorted(theirs))
            for perm, w in theirs.items():
                self.assertEqual(mine[perm], w, f"s={s}, perm={perm}")

    def test_tv_matches_reference(self):
        law = TV.point_mass((0, 1, 2))
        law = TV.riffle_steps(law, 0, 3, 2)
        self.assertEqual(TV.tv(law, 3), REF.tv(dict(law), 3))


class TestOracleAgainstReferenceControls(unittest.TestCase):
    """The goal-supplied tiny controls, run through the production oracle."""

    def _prof(self, riffle_by_size, cut="1", stack="1", move="1"):
        secs = {"cut": cut, "stack": stack, "move_chunk": move}
        # size-dependent riffle costs via formula is not possible per size;
        # use the formula language on s:
        return secs, riffle_by_size

    def test_fast_direct_riffle(self):
        # N=3, cap=3, eps=2/3, cut=stack=move=1s, riffle(2)=1s, riffle(3)=2s.
        # Optimal: direct 3-card riffle, 2s, TV=1/3.
        prof = synthetic_profile("ctl-fast", 3, {
            "riffle": "s",  # r passes at cost s each... no: need per-pass 1 vs 2
        })
        # riffle(2)=1, riffle(3)=2 is exactly "s/2*..."?  cost per pass:
        # riffle(2)=1, riffle(3)=2  ==  s/2*... not integral. Use formula
        # "s/2*1"? 2/2=1, 3/2=1.5 — wrong. Use explicit formula "(s+0)/2*...".
        # Simplest exact encoding: cost per pass = s/2 only if even. Instead
        # encode riffle(2)=1, riffle(3)=2 as formula "if" is unavailable:
        # use two profiles?  Use formula "s - s*(s-1)/6 - ..."? Overkill.
        # Direct encoding: riffle cost per pass = s/2 for s=2 (1) but 3/2 for
        # s=3.  The control needs 2 for s=3.  Formula "s*(s+1)/(2*s)"? = (s+1)/2
        # -> 3/2, 2. No.
        # Use formula "s" with r=1 pass and cap semantics? riffle(3) as ONE
        # action costs 3, not 2.
        # Solution: the reference control's riffle cost table {2:1, 3:2} is
        # exactly the formula "max(1, s-1)"? s=2 -> 1, s=3 -> 2. Yes!
        prof = synthetic_profile("ctl-fast", 3, {
            "riffle": "max(1,s-1)", "cut": "1", "stack": "1", "move_chunk": "1",
        })
        res = exact_min_time(prof, 3, F(2, 3), allow_swap=True,
                             limit=F(10))
        self.assertIsNotNone(res)
        cost, path, actual = res
        self.assertEqual(cost, F(2))
        self.assertEqual(actual, F(1, 3))

    def test_slow_riffle_crossover(self):
        # riffle(2)=1, riffle(3)=10: formula "10*s-19"? s=2 -> 1, s=3 -> 11.
        # No. Use "5*s-9": 1? 2*5-9=1, 3*5-9=6. No.
        # The pair (1, 10) is affine in s: cost = a*s + b with 2a+b=1,
        # 3a+b=10 -> a=9, b=-17: "9*s-17". Check s=2: 1. s=3: 10. Good,
        # and s=1 never riffled.
        prof = synthetic_profile("ctl-slow", 3, {
            "riffle": "9*s-17", "cut": "1", "stack": "1", "move_chunk": "1",
        })
        res = exact_min_time(prof, 3, F(2, 3), allow_swap=True, limit=F(10))
        self.assertIsNotNone(res)
        cost, path, actual = res
        self.assertEqual(cost, F(3))
        self.assertEqual(actual, F(2, 3))
        # The reference's own answer agrees:
        ref = REF.exact_tiny(3, 3, F(2, 3), {2: F(1), 3: F(10)}, F(1), F(1),
                             F(1), F(10))
        self.assertEqual(ref[0], F(3))
        self.assertEqual(ref[2], F(2, 3))

    def test_reference_none_controls(self):
        # The reference control call is exact_tiny(3, 3, 2/3, {2:1, 3:10},
        # cut=1, stack=1, swap=1, LIMIT=2) -> None: the cheapest feasible
        # plan costs 3s, strictly above the explored horizon.  Match the
        # parameters exactly (move_chunk plays the swap role).
        prof = synthetic_profile("ctl-slow", 3, {
            "riffle": "9*s-17", "cut": "1", "stack": "1", "move_chunk": "1",
        })
        res = exact_min_time(prof, 3, F(2, 3), allow_swap=True, limit=F(2))
        ref = REF.exact_tiny(3, 3, F(2, 3), {2: F(1), 3: F(10)}, F(1), F(1),
                             F(1), F(2))
        self.assertIsNone(ref)
        self.assertIsNone(res)
        # Same profile, unbounded-enough horizon: both find the cost-3 plan
        # (('cut',0,1), ('riffle',1,2), ('stack',0)) with TV = 2/3.
        res10 = exact_min_time(prof, 3, F(2, 3), allow_swap=True, limit=F(10))
        self.assertIsNotNone(res10)
        self.assertEqual(res10[0], F(3))
        self.assertEqual(res10[2], F(2, 3))

    def test_cap_one_no_riffle(self):
        prof = synthetic_profile("ctl-noriffle", 1, {
            "riffle": "3", "cut": "1", "stack": "1", "move_chunk": "3"})
        res = exact_min_time(prof, 3, F(2, 3), limit=F(3))
        ref = REF.exact_tiny(3, 1, F(2, 3), {}, F(1), F(1), F(1), F(3))
        self.assertIsNone(ref)
        self.assertIsNone(res)

    def test_n1_already_uniform(self):
        prof = synthetic_profile("ctl-n1", 1, {"cut": "1", "stack": "1"})
        res = exact_min_time(prof, 1, F(1, 1000), limit=F(3))
        self.assertEqual(res[0], F(0))
        self.assertEqual(res[2], F(0))

    def test_equality_threshold_passes(self):
        # eps exactly equal to the achievable TV must pass (<= semantics).
        prof = synthetic_profile("ctl-fast", 3, {
            "riffle": "max(1,s-1)", "cut": "1", "stack": "1", "move_chunk": "1"})
        res = exact_min_time(prof, 3, F(1, 3), limit=F(10))
        self.assertIsNotNone(res)
        self.assertEqual(res[0], F(2))

    def test_just_below_threshold_falls_back_to_two_passes(self):
        # eps just below 1/3: the single 3-riffle (TV exactly 1/3) is
        # excluded, but two 3-riffles reach TV 7/48 ~ 0.1458 <= eps at cost
        # 2+2 = 4 (riffle cost max(1,s-1) = 2 at s=3).  Every cheaper plan
        # (costs 1..3) has TV >= 7/12 > eps, so 4 is the exact optimum.
        prof = synthetic_profile("ctl-fast", 3, {
            "riffle": "max(1,s-1)", "cut": "1", "stack": "1", "move_chunk": "1"})
        eps = F(1, 3) - F(1, 100)
        res = exact_min_time(prof, 3, eps, limit=F(10))
        self.assertIsNotNone(res)
        cost, path, actual = res
        self.assertEqual(cost, F(4))
        self.assertLessEqual(actual, eps)
        self.assertEqual(actual, F(7, 48))


class TestExactPassCount(unittest.TestCase):
    """Whole-deck forward-GSR pass counting with EXACT TV certificates."""

    def _reference(self):
        return load_profile(os.path.join(
            REPO, "examples", "profiles", "reference_constant_time.json"))

    def test_n6_values_match_operator_evaluation(self):
        # Operator-evaluated production GSR law (2026-12-15): eight
        # full-deck riffles give exact TV 0.007779662314 (24 s at 3 s per
        # pass), eleven give 0.000972492932 (33 s).  Both are minimal:
        # t=7 gives 0.0156 > 1/100 and t=10 gives 0.00194 > 1/1000.
        prof = self._reference()
        t, v = exact_single_pile_min_passes(6, F(1, 100))
        self.assertEqual(t, 8)
        self.assertEqual(v, F(17107658349, 2199023255552))
        self.assertAlmostEqual(float(v), 0.007779662314, places=12)
        t, v = exact_single_pile_min_passes(6, F(1, 1000))
        self.assertEqual(t, 11)
        self.assertEqual(v, F(70075500881517, 72057594037927936))
        self.assertAlmostEqual(float(v), 0.000972492932, places=12)
        # Minimality: one pass fewer exceeds eps.
        law = TV.riffle_steps(TV.point_mass(tuple(range(6))), 0, 6, 7)
        self.assertGreater(TV.tv(law, 6), F(1, 100))
        law = TV.riffle_steps(TV.point_mass(tuple(range(6))), 0, 6, 10)
        self.assertGreater(TV.tv(law, 6), F(1, 1000))

    def test_n2_closed_form(self):
        # Two-card TV(t) = 2**-(t+1): eps=1/100 first at t=6 (TV 1/128),
        # eps=1/1000 first at t=9 (TV 1/1024; t=8 gives 1/512 > 1/1000) —
        # matching the oracle's 18 s / 27 s optima at 3 s per pass.
        self.assertEqual(exact_single_pile_min_passes(2, F(1, 100)),
                         (6, F(1, 128)))
        self.assertEqual(exact_single_pile_min_passes(2, F(1, 1000)),
                         (9, F(1, 1024)))

    def test_closed_form_is_the_literal_law(self):
        for n in (3, 5, 7):
            t, v = exact_single_pile_min_passes(n, F(1, 20))
            law = TV.riffle_steps(TV.point_mass(tuple(range(n))), 0, n, t)
            self.assertEqual(TV.tv(law, n), v)

    def test_one_hand_decks_stay_in_one_pile(self):
        for n, passes in ((13, 10), (50, 13)):
            res = plan(self._reference(), n, F(1, 100))
            self.assertTrue(all(a.kind == "riffle" for a in res.actions))
            self.assertEqual(len(res.actions), passes)
            self.assertLessEqual(single_tv(n, passes), F(1, 100))
            self.assertGreater(single_tv(n, passes - 1), F(1, 100))

    def test_n4_eps_1000(self):
        # Eleven 4-card passes: exact TV 2446677/2**32 ~ 5.70e-4 <= 1/1000,
        # ten passes give ~1.14e-3 > 1/1000.
        t, v = exact_single_pile_min_passes(4, F(1, 1000))
        self.assertEqual(t, 11)
        self.assertEqual(v, F(2446677, 4294967296))

    def test_input_validation(self):
        with self.assertRaises(ValueError):
            exact_single_pile_min_passes(1, F(1, 100))
        with self.assertRaises(ValueError):
            exact_single_pile_min_passes(4, F(0))


class TestPlannerSmallDeckIntegration(unittest.TestCase):
    """plan() merges the pass-count incumbent with the dyadic lower bound."""

    def _reference(self):
        return load_profile(os.path.join(
            REPO, "examples", "profiles", "reference_constant_time.json"))

    def test_n6_interval_10_24(self):
        prof = self._reference()
        res = plan(prof, 6, F(1, 100))
        self.assertEqual(res.status, "BOUNDED")
        self.assertEqual(res.incumbent_seconds, F(24))
        # Two passes, a cut and a stack; without a cut 24 s are needed.
        self.assertEqual(res.lower_bound_seconds, F(10))
        self.assertIn("1 cuts", res.lower_bound_source)
        self.assertEqual(res.tv_upper, F(17107658349, 2199023255552))
        self.assertEqual(len(res.actions), 8)
        self.assertTrue(all(a.kind == "riffle" and a.args == (0, 1)
                            for a in res.actions))
        # The eps=1/1000 row: U=33 (eleven passes), same L.
        res = plan(prof, 6, F(1, 1000))
        self.assertEqual(res.status, "BOUNDED")
        self.assertEqual(res.incumbent_seconds, F(33))
        self.assertEqual(res.lower_bound_seconds, F(10))
        self.assertEqual(res.tv_upper, F(70075500881517, 72057594037927936))
        self.assertEqual(len(res.actions), 11)

    def test_n4_eps_1000_improves_to_33_12(self):
        # Family search used to report 45 s (loose q bound); the exact
        # pass count certifies 33 s, and the dyadic bound lifts L 6 -> 12.
        prof = self._reference()
        res = plan(prof, 4, F(1, 1000), exact_max_n=3)
        self.assertEqual(res.status, "BOUNDED")
        self.assertEqual(res.incumbent_seconds, F(33))
        self.assertEqual(res.lower_bound_seconds, F(12))
        self.assertEqual(res.tv_upper, F(2446677, 4294967296))

    def test_oracle_rows_unchanged(self):
        # The pass-count horizon must not disturb the oracle's OPTIMAL rows.
        prof = self._reference()
        for n, eps, cost in ((2, F(1, 100), F(18)), (3, F(1, 1000), F(27)),
                             (4, F(1, 100), F(21))):
            res = plan(prof, n, eps)
            self.assertEqual(res.status, "OPTIMAL")
            self.assertEqual(res.incumbent_seconds, cost)
            self.assertEqual(res.lower_bound_seconds, cost)
            self.assertTrue(res.exact_oracle)

    def test_cap_one_still_honest_no_plan(self):
        from experiments.human_shuffle.profile import synthetic_profile
        prof = synthetic_profile("cap1_ctl", 1,
                                 {"riffle": "3", "cut": "2", "stack": "2"})
        res = plan(prof, 6, F(1, 100), exact_max_n=0)
        self.assertEqual(res.status, "NO_PLAN_WITHIN_BUDGET")
        self.assertIsNone(res.incumbent_seconds)


if __name__ == "__main__":
    unittest.main()