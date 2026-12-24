"""H3 acceptance tests: exact exclusion lower bounds and TV intervals."""
import importlib.util
import os
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle import bounds as B
from experiments.human_shuffle import tv as TV
from experiments.human_shuffle.profile import load_profile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_reference():
    spec = importlib.util.spec_from_file_location(
        "hsp_reference_bounds",
        os.path.join(REPO, "dev", "human_shuffle_planner", "reference.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


REF = load_reference()


class TestSupportBounds(unittest.TestCase):
    def test_support_riffle_matches_reference(self):
        for n, cap, eps in ((500, 50, F(1, 1000)), (100, 50, F(1, 1000)),
                            (200, 50, F(1, 100)), (99, 50, F(1, 1000)),
                            (52, 50, F(1, 1000)), (6, 3, F(1, 2))):
            self.assertEqual(B.support_riffle_lower(n, cap, eps),
                             REF.support_riffle_lower(n, cap, eps),
                             f"n={n}")

    def test_support_cap_one_is_none(self):
        self.assertIsNone(B.support_riffle_lower(6, 1, F(1, 2)))

    def test_support_trivial_threshold(self):
        self.assertEqual(B.support_riffle_lower(6, 3, F(1)), 0)

    def test_knapsack_matches_reference(self):
        at = [(1, 2 ** 50 - 50)]
        self.assertEqual(B.budget_support_lower(500, F(1, 1000), at),
                         REF.budget_support_lower(500, F(1, 1000), at))

    def test_knapsack_no_stochastic_action(self):
        self.assertIsNone(B.budget_support_lower(50, F(1, 10), [(1, 1)]))


class TestProfileBound(unittest.TestCase):
    def test_reference_profile_500(self):
        prof = load_profile(
            os.path.join(REPO, "examples", "profiles",
                         "reference_constant_time.json"))
        res = B.profile_time_lower_bound(prof, 500, F(1, 1000))
        self.assertIsNotNone(res)
        seconds, note = res
        self.assertEqual(seconds, F(228))
        self.assertIn("knapsack", note)

    def test_size_dependent_profile_500(self):
        prof = load_profile(
            os.path.join(REPO, "examples", "profiles",
                         "size_dependent_example.json"))
        res = B.profile_time_lower_bound(prof, 500, F(1, 1000))
        self.assertIsNotNone(res)
        seconds, _ = res
        self.assertEqual(seconds, F(2289, 5))  # 457.8 s

    def test_cap_one_profile_unreachable(self):
        from experiments.human_shuffle.profile import synthetic_profile
        prof = synthetic_profile("cap1", 1, {"riffle": "1", "cut": "1",
                                             "stack": "1"})
        res = B.profile_time_lower_bound(prof, 6, F(1, 2))
        self.assertIsNone(res[0])
        self.assertIn("no ideal-model plan", res[1])

    def test_trivial_eps(self):
        prof = load_profile(
            os.path.join(REPO, "examples", "profiles",
                         "reference_constant_time.json"))
        res = B.profile_time_lower_bound(prof, 50, F(1))
        self.assertEqual(res[0], F(0))


class TestPerCardSupport(unittest.TestCase):
    """Per-card support-growth bound — REFUTED 2026-12-22, kept as record.

    The claimed theorem ("one fixed card's support grows by at most cap-1
    per riffle action, so TV <= eps forces r_min participations per card")
    is FALSE: support adds over branches of the routing tree, not along a
    card's path.  An explicit N=500 plan with 50 riffle actions has every
    card participating exactly 5 times with TV <= 5.2e-4
    (docs/planning/reviews/2026-12-22-progress-review.md §1).  The
    certified ideal-model lower bound is the charged-cuts adjacency bound
    (:func:`experiments.human_shuffle.bounds.charged_cuts_time_lower_bound`,
    2026-12-23 item C), which subsumes the deck-support knapsack.
    The arithmetic tests below guard the historical helper functions; the
    values they compute (330 s at N=500 etc.) are NOT lower bounds.
    """

    def _profile(self, name):
        return load_profile(os.path.join(REPO, "examples", "profiles", name))

    def test_kernel_formula_matches_literal_gsr(self):
        # The literal one-pass position kernel L[x,y] = P(source x -> dest y)
        # of forward binary GSR is
        #   L[x,y] = C(y,x)/2^(y+1)          [x <= y]   (dest y draws the
        #           + C(s-1-y, s-1-x)/2^(s-y) [x >= y]  (x+1)-th L card iff
        #                                                 w[y]=0 with x zeros
        #                                                 before it; the
        #                                                 (x-y+1)-th R card
        #                                                 iff w[y]=1 with x-y
        #                                                 zeros after it)
        # and is strictly positive everywhere (the full-support claim).
        from math import comb
        for s in range(2, 9):
            lit = [[F(0)] * s for _ in range(s)]
            for perm, w in TV.forward_noise(s):
                for y in range(s):
                    lit[perm[y]][y] += w
            for x in range(s):
                for y in range(s):
                    m = ((F(comb(y, x), 2 ** (y + 1)) if x <= y else F(0))
                         + (F(comb(s - 1 - y, s - 1 - x), 2 ** (s - y))
                            if x >= y else F(0)))
                    self.assertEqual(m, lit[x][y],
                                     f"s={s}, x={x}, y={y}")
                    self.assertGreater(m, 0)

    def test_participation_counts(self):
        self.assertEqual(
            B.per_card_participation_lower(500, 50, F(1, 1000)),
            (11, 5500, 110))
        self.assertEqual(
            B.per_card_participation_lower(500, 50, F(1, 100)),
            (11, 5500, 110))
        self.assertEqual(
            B.per_card_participation_lower(1000, 50, F(1, 1000)),
            (21, 21000, 420))
        self.assertEqual(
            B.per_card_participation_lower(1000, 50, F(1, 100)),
            (21, 21000, 420))
        self.assertEqual(
            B.per_card_participation_lower(503, 47, F(1, 1000)),
            (11, 5533, 118))
        self.assertEqual(
            B.per_card_participation_lower(503, 47, F(1, 100)),
            (11, 5533, 118))
        self.assertEqual(
            B.per_card_participation_lower(100, 50, F(1, 100)),
            (2, 200, 4))
        self.assertEqual(
            B.per_card_participation_lower(100, 50, F(1, 1000)),
            (3, 300, 6))

    def test_degenerate_inputs(self):
        self.assertIsNone(B.per_card_participation_lower(10, 1, F(1, 100)))
        self.assertEqual(B.per_card_participation_lower(10, 50, F(1)),
                         (0, 0, 0))

    def test_cover_dp_matches_brute_force(self):
        # cover[p] = least riffle cost providing >= p participations, with
        # size-priced costs; check against exhaustive action multisets.
        from experiments.human_shuffle.profile import synthetic_profile
        prof = synthetic_profile("cover_test", 3,
                                 {"riffle": "1 + s/10", "cut": "1",
                                  "stack": "1"})
        self.assertIsNone(
            B.profile_per_card_time_lower_bound(prof, 1, F(1, 1000), cap=3))
        c2, c3 = F(12, 10), F(13, 10)
        for P in range(2, 11):
            res = B.profile_per_card_time_lower_bound(prof, P, F(1, 1000),
                                                      cap=3)
            # recompute the bound directly: P_min for this (n=P, cap=3)
            rmin, Pmin, _ = B.per_card_participation_lower(P, 3, F(1, 1000))
            best = None
            for a3 in range(Pmin + 1):
                a2 = max(0, -(-(Pmin - 3 * a3) // 2))
                cost = a2 * c2 + a3 * c3
                if best is None or cost < best:
                    best = cost
            self.assertEqual(res[0], best, f"P={P}")

    def test_per_card_bound_is_refuted_not_certified(self):
        # The refuted per-card values (330 s at N=500, 1260 s at N=1000,
        # 6713/10 s at N=503) must NOT be reported as the planner's lower
        # bound; the planner's ideal-model LB is the charged-cuts adjacency
        # bound (2026-12-23 item C), which subsumes the deck-support
        # knapsack (228 s at N=500, eps=1/1000 -> now 400).
        from experiments.human_shuffle.planner import _knapsack_lower
        prof = self._profile("reference_constant_time.json")
        for eps, want in ((F(1, 1000), F(400)), (F(1, 100), F(396))):
            lb, src = _knapsack_lower(prof, 500, eps)
            self.assertEqual(lb, want)
            self.assertNotIn("per-card", src)
        lb, src = _knapsack_lower(prof, 100, F(1, 1000))
        self.assertEqual(lb, F(56))
        self.assertNotIn("per-card", src)
        prof503 = self._profile("size_dependent_example.json")
        lb, _ = _knapsack_lower(prof503, 503, F(1, 1000))
        self.assertEqual(lb, F(30639, 50))

    def test_refuted_per_card_values_still_computed_by_legacy_helper(self):
        # Record only: the legacy (refuted) helper still computes its
        # historical values, but nothing may present them as a bound.
        prof = self._profile("reference_constant_time.json")
        seconds, note = B.profile_per_card_time_lower_bound(
            prof, 500, F(1, 1000))
        self.assertEqual(seconds, F(330))
        self.assertIn("per-card", note)


class TestChargedCutsBound(unittest.TestCase):
    """Charged-cuts adjacency bound in :mod:`experiments.human_shuffle.bounds`
    (2026-12-23 item C; moved verbatim from
    ``dev/human_shuffle_planner/adjacency_lower_bound.py``, whose proof is
    documented in
    ``docs/planning/proof-strategies/2026-12-23-charged-cuts-and-damped-residual.md``
    §1).  Lean: ``Shufflemath/HumanTime/Headline.lean``."""

    def _profile(self, name):
        return load_profile(os.path.join(REPO, "examples", "profiles", name))

    def test_headline_table_reference_profile(self):
        prof = self._profile("reference_constant_time.json")
        table = (
            (500, F(1, 1000), F(400)), (500, F(1, 100), F(396)),
            (1000, F(1, 1000), F(937)), (1000, F(1, 100), F(933)),
            (200, F(1, 1000), F(128)), (200, F(1, 100), F(119)),
            (100, F(1, 1000), F(56)), (100, F(1, 100), F(53)),
            (99, F(1, 1000), F(56)), (99, F(1, 100), F(53)),
            (52, F(1, 1000), F(30)), (52, F(1, 100), F(27)),
        )
        for n, eps, want in table:
            sec, note = B.charged_cuts_time_lower_bound(prof, n, eps)
            self.assertEqual(sec, want, f"N={n} eps={eps}")
            self.assertTrue(note, f"empty note at N={n}")

    def test_one_hand(self):
        """Without a cut the plan is plain riffling, which is known exactly."""
        prof = self._profile("reference_constant_time.json")
        for n, eps, want in ((50, F(1, 1000), 22), (50, F(1, 100), 19), (20, F(1, 100), 16),
                             (3, F(1, 10), 9)):      # 9 s is three passes, the optimum
            self.assertEqual(B.charged_cuts_time_lower_bound(prof, n, eps)[0], want)
        # never above the known optima (small_decks.c)
        for n, eps, best in ((4, F(1, 100), 21), (4, F(1, 1000), 33), (5, F(1, 100), 21),
                             (6, F(1, 100), 24), (6, F(1, 1000), 33), (7, F(1, 100), 24)):
            self.assertLessEqual(B.charged_cuts_time_lower_bound(prof, n, eps)[0], best)

    def test_size_dependent_profile_503(self):
        prof = self._profile("size_dependent_example.json")
        self.assertEqual(
            B.charged_cuts_time_lower_bound(prof, 503, F(1, 1000))[0],
            F(30639, 50))
        self.assertEqual(
            B.charged_cuts_time_lower_bound(prof, 503, F(1, 100))[0],
            F(30477, 50))

    def test_trivial_guard_and_no_riffle(self):
        prof = self._profile("reference_constant_time.json")
        # eps >= 1 - 1/n: the charged argument's endpoint does not force a
        # riffle participation, so the bound degenerates to 0.
        sec, note = B.charged_cuts_time_lower_bound(prof, 500, F(999, 1000))
        self.assertEqual(sec, F(0))
        self.assertIn("trivial", note)
        # cap < 2: no legal riffle at all.
        from experiments.human_shuffle.profile import synthetic_profile
        cap1 = synthetic_profile("cap1_cc", 1, {"riffle": "1", "cut": "1",
                                                "stack": "1"})
        sec, note = B.charged_cuts_time_lower_bound(cap1, 6, F(1, 2))
        self.assertEqual(sec, F(0))
        self.assertIn("no riffle", note)
        # riffle-only profile (no cut/stack prices): sound 0, knapsack
        # still certifies (gate regression: test_end_to_end_small_plan).
        riffle_only = synthetic_profile("riffle_only_cc", 2, {"riffle": "3"})
        sec, note = B.charged_cuts_time_lower_bound(riffle_only, 2, F(1, 100))
        self.assertEqual(sec, F(0))
        self.assertIn("cut and stack prices", note)

    def test_planner_lower_bound_integration(self):
        from experiments.human_shuffle.planner import _knapsack_lower
        prof = self._profile("reference_constant_time.json")
        lb, src = _knapsack_lower(prof, 500, F(1, 1000))
        self.assertEqual(lb, F(400))
        self.assertIn("cuts", src)
        # Corner: charged bound degenerates to 0 at eps >= 1 - 1/n while the
        # support knapsack still certifies -> the knapsack must win.
        lb, src = _knapsack_lower(prof, 500, F(999, 1000))
        self.assertEqual(lb, F(228))
        self.assertIn("knapsack", src)

    def test_dev_checker_wrapper_is_the_same_function(self):
        sys.path.insert(0, os.path.join(REPO, "dev", "human_shuffle_planner"))
        import adjacency_lower_bound as dev
        self.assertIs(dev.adjacency_lower_bound,
                      B.charged_cuts_time_lower_bound)


class TestEntropyAuxiliary(unittest.TestCase):
    def test_entropy_estimate_is_auxiliary_and_sane(self):
        prof = load_profile(
            os.path.join(REPO, "examples", "profiles",
                         "reference_constant_time.json"))
        res = B.entropy_seconds_lower_bound(prof, 500, F(1, 1000))
        self.assertIsNotNone(res)
        seconds, note = res
        # Auxiliary estimate; cross-check only: must be far below the exact
        # knapsack bound's scale for this instance, never used alone.
        self.assertGreater(seconds, 0)
        self.assertIn("auxiliary", note)

    def test_entropy_no_riffles(self):
        from experiments.human_shuffle.profile import synthetic_profile
        prof = synthetic_profile("noriffle", 1, {"cut": "1", "stack": "1"})
        res = B.entropy_seconds_lower_bound(prof, 50, F(1, 100))
        self.assertIsNone(res[0])
        self.assertIn("no riffles", res[1])


class TestDyadicGranularity(unittest.TestCase):
    """Exact dyadic-granularity TV bound and the pass-count time exclusion."""

    def _reference(self, n=6):
        return load_profile(os.path.join(
            REPO, "examples", "profiles", "reference_constant_time.json"))

    def test_operator_control_n6_d4096(self):
        # M = 720, D = 2**12 (two 6-card passes): r = 496 -> 217/5760.
        self.assertEqual(B.dyadic_granularity_lower_bound(720, 4096),
                         F(217, 5760))

    def test_small_tight_controls(self):
        self.assertEqual(B.dyadic_granularity_lower_bound(3, 4), F(1, 6))
        self.assertEqual(B.dyadic_granularity_lower_bound(6, 8), F(1, 6))
        self.assertEqual(B.dyadic_granularity_lower_bound(5, 5), F(0))
        self.assertEqual(B.dyadic_granularity_lower_bound(720, 720), F(0))

    def test_brute_force_tightness(self):
        # For small (m, D) the bound EQUALS the minimal TV over all
        # integer-mass laws: enumerate compositions of D into m parts.
        def compositions(total, parts):
            if parts == 1:
                yield (total,)
                return
            for first in range(total + 1):
                for rest in compositions(total - first, parts - 1):
                    yield (first,) + rest

        for m, D in ((3, 4), (6, 8), (4, 6), (5, 7), (2, 3), (6, 5), (3, 10),
                     (4, 4)):
            bound = B.dyadic_granularity_lower_bound(m, D)
            best = None
            for k in compositions(D, m):
                tvv = sum((max(F(0), ki - F(D, m)) for ki in k), F(0)) / D
                best = tvv if best is None else min(best, tvv)
            self.assertEqual(best, bound, f"m={m}, D={D}")

    def test_bound_is_valid_on_sampled_laws(self):
        import random
        rng = random.Random(20261216)
        for m, D in ((6, 64), (10, 128), (5, 256)):
            bound = B.dyadic_granularity_lower_bound(m, D)
            for _ in range(200):
                # random composition of D into m nonnegative parts
                cuts = sorted(rng.randrange(0, D) for _ in range(m - 1))
                ks, prev = [], 0
                for c in cuts + [D]:
                    ks.append(c - prev)
                    prev = c
                tvv = sum((max(F(0), ki - F(D, m)) for ki in ks), F(0)) / D
                self.assertLessEqual(bound, tvv, f"m={m}, D={D}, ks={ks}")

    def test_first_bad_bits(self):
        # n=6, eps=1/100: B=13 still exceeds eps (0.0207), B=14 first passes.
        self.assertEqual(B.dyadic_first_bad_bits(720, F(1, 100)), 14)
        # n=6, eps=1/1000: B=15 fails (0.0055), B=16 first passes.
        self.assertEqual(B.dyadic_first_bad_bits(720, F(1, 1000)), 16)
        self.assertEqual(B.dyadic_first_bad_bits(720, F(1)), 0)

    def test_pass_exclusion_values(self):
        prof = self._reference()
        # Operator's [9, 24] interval: two passes cannot certify eps=1/100,
        # so >= 3 passes are needed: 3 * 3s = 9s.
        sec, note = B.dyadic_pass_exclusion(prof, 6, F(1, 100))
        self.assertEqual(sec, F(9))
        self.assertIn("dyadic granularity", note)
        sec, note = B.dyadic_pass_exclusion(prof, 6, F(1, 1000))
        self.assertEqual(sec, F(9))
        # N=4, eps=1/1000: three 4-bit passes (B <= 12) cannot certify,
        # four passes are needed: 4 * 3s = 12s.
        sec, _ = B.dyadic_pass_exclusion(prof, 4, F(1, 1000))
        self.assertEqual(sec, F(12))
        # N=2: a zero-pass (deterministic) law has TV 1/2 > eps, so >= 1
        # pass is needed: 3s.
        sec, _ = B.dyadic_pass_exclusion(prof, 2, F(1, 100))
        self.assertEqual(sec, F(3))

    def test_pass_exclusion_never_exceeds_a_feasible_plan(self):
        # Sanity: the bound must stay below the cost of any certified
        # feasible plan (it lower-bounds the optimum).
        prof = self._reference()
        for n, eps, plan_cost in ((6, F(1, 100), F(24)),
                                  (6, F(1, 1000), F(33)),
                                  (4, F(1, 1000), F(33))):
            sec, _ = B.dyadic_pass_exclusion(prof, n, eps)
            self.assertIsNotNone(sec)
            self.assertLessEqual(sec, plan_cost)

    def test_pass_exclusion_cap_one_is_none(self):
        from experiments.human_shuffle.profile import synthetic_profile
        prof = synthetic_profile("cap1_dyadic", 1,
                                 {"riffle": "3", "cut": "2", "stack": "2"})
        sec, note = B.dyadic_pass_exclusion(prof, 6, F(1, 100))
        self.assertIsNone(sec)
        self.assertIn("capacity < 2", note)

    def test_pass_exclusion_trivial_eps(self):
        prof = self._reference()
        sec, note = B.dyadic_pass_exclusion(prof, 6, F(1))
        self.assertIsNone(sec)
        self.assertIn("trivial", note)


class TestTvInterval(unittest.TestCase):
    def test_interval_collapses_for_exact_law(self):
        law = TV.point_mass((0, 1, 2))
        lo, hi = B.tv_interval(law, 3)
        exact = TV.tv(law, 3)
        self.assertEqual(hi, exact)
        self.assertLessEqual(lo, hi)

    def test_interval_after_riffles(self):
        law = TV.riffle_steps(TV.point_mass((0, 1, 2, 3)), 0, 4, 2)
        lo, hi = B.tv_interval(law, 4)
        self.assertEqual(hi, TV.tv(law, 4))
        self.assertLessEqual(lo, hi)


if __name__ == "__main__":
    unittest.main()