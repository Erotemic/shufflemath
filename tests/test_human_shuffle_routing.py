"""H2 acceptance tests: routing families and their exact certificates.

Cross-checks the chi-square, coalescence, and chunk-count formulas against
the goal-supplied reference module, then verifies that emitted plans
execute through the interpreter with matching exact seconds and that the
certificate bounds recompute identically.
"""
import importlib.util
import os
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle import routing as R
from experiments.human_shuffle.actions import PlanError, flat_deck
from experiments.human_shuffle.profile import ProfileError, load_profile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_reference():
    spec = importlib.util.spec_from_file_location(
        "hsp_reference_routing",
        os.path.join(REPO, "dev", "human_shuffle_planner", "reference.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


REF = load_reference()


class TestFormulasAgainstReference(unittest.TestCase):
    def test_upward_root_at_grid_boundary(self):
        for scale in (10, 1 << 60, 10**30):
            for square in (0, 1, 9):
                x = F(square) + F(1, 2 * scale**2)
                upper = R.sqrt_upper(x, scale)
                self.assertLess((upper - F(1, scale))**2, x)
                self.assertGreaterEqual(upper**2, x)
                self.assertEqual(R.sqrt_upper(F(square), scale)**2, square)
        self.assertGreater(R._sqrt_upper(F(1, 2**121)), 0)

    def test_balanced_sizes_match(self):
        for n, cap in ((1, 1), (4, 3), (50, 50), (100, 50), (503, 47),
                       (1000, 50), (99, 50), (52, 50)):
            self.assertEqual(R.balanced_sizes(n, cap), REF.balanced_sizes(n, cap))

    def test_chi2_matches_reference_grid(self):
        for n, cap in ((100, 50), (200, 50), (500, 50), (1000, 50)):
            sizes = REF.balanced_sizes(n, cap)
            for r in (5, 16, 18, 19):
                self.assertEqual(R.routing_chi2(sizes, r),
                                 REF.routing_chi2(sizes, r),
                                 f"n={n} r={r}")

    def test_expected_chunks_matches(self):
        for n, cap in ((100, 50), (500, 50)):
            sizes = REF.balanced_sizes(n, cap)
            self.assertEqual(R.expected_chunks(sizes), REF.expected_chunks(sizes))

    def test_macro_q_matches(self):
        for n, cap in ((100, 50), (500, 50)):
            sizes = REF.balanced_sizes(n, cap)
            for r in (8, 16):
                self.assertEqual(R.finite_macro_q(sizes, r),
                                 REF.finite_macro_q(sizes, r),
                                 f"n={n} r={r}")

    def test_overlap_table_matches(self):
        sizes = R.balanced_sizes_p(500, 10)
        self.assertEqual(R.balanced_overlap(sizes),
                         REF.balanced_overlap(sizes))

    def test_round_down_and_bounds_valid(self):
        q = F(3, 7)
        qu = R.round_down_q(q)
        self.assertLessEqual(qu, q)
        self.assertGreater(q - qu, 0)
        self.assertLessEqual(qu, F(3, 7))
        # Rounding down must not shrink the bound.
        self.assertGreaterEqual(R.macro_tv_bound(10, qu, 5),
                                R.macro_tv_bound(10, q, 5))

    def test_all_pairs_bound_is_pointwise_tighter(self):
        # The chain-free all-pairs rate (1-q)^t is pointwise <= the chained
        # neighbor bound (n-1)(1-q)^t, and needs pointwise-fewer-or-equal
        # macros (its empirical support is the pair-survival DP, not the
        # neighbor-only event analysis; see macro_tv_bound docstring).
        q = F(3, 7)
        for n, t in [(6, 3), (10, 5), (500, 70)]:
            self.assertLessEqual(R.macro_tv_bound(n, q, t, all_pairs=True),
                                 R.macro_tv_bound(n, q, t))
        for eps in (F(1, 100), F(1, 1000)):
            t_all = R.min_macros(500, q, eps, all_pairs=True)
            t_chain = R.min_macros(500, q, eps)
            self.assertIsNotNone(t_all)
            self.assertLessEqual(t_all, t_chain)


class TestCyclicTopology(unittest.TestCase):
    """Sparse cyclic pair-cover tables: validity, coverage, and trade-offs."""

    def test_tables_are_valid_transportations(self):
        for sizes in [(4,) * 4, (3,) * 3, (6,) * 2, (50,) * 10]:
            for table in R.cyclic_overlap_tables(sizes):
                self.assertEqual([sum(row) for row in table], list(sizes))
                cols = tuple(sum(table[i][j] for i in range(len(sizes)))
                             for j in range(len(sizes)))
                self.assertEqual(cols, tuple(sizes))

    def test_every_pair_shares_a_destination(self):
        for sizes in [(4,) * 4, (3,) * 3, (6,) * 2, (50,) * 10]:
            for table in R.cyclic_overlap_tables(sizes):
                p = len(sizes)
                for i in range(p):
                    for h in range(i + 1, p):
                        self.assertTrue(
                            any(table[i][j] > 0 and table[h][j] > 0
                                for j in range(p)),
                            f"pair ({i},{h}) has no shared destination")

    def test_sparse_cheaper_and_q_monotone(self):
        sizes = (50,) * 10
        dense = R.balanced_overlap(sizes)
        dense_k = sum(sum(row) for row in dense)
        best_q, best_k = None, None
        for table in R.cyclic_overlap_tables(sizes):
            k = sum(sum(1 for c in row if c > 0) for row in table)
            q = R.finite_macro_q(sizes, 16, table)
            self.assertLessEqual(q, R.finite_macro_q(sizes, 16))  # vs dense
            if best_q is None or q > best_q:
                best_q, best_k = q, k
        # A sparse table exists with strictly fewer physical cells and it is
        # the cheaper route (the coupling q may be lower — the trade is real).
        self.assertLess(best_k, dense_k)

    def test_unequal_sizes_and_degenerate_p_are_empty(self):
        self.assertEqual(R.cyclic_overlap_tables((3, 4)), ())
        self.assertEqual(R.cyclic_overlap_tables((5,)), ())


class TestDeterministicPlans(unittest.TestCase):
    def setUp(self):
        self.prof = load_profile(
            os.path.join(REPO, "examples", "profiles", "reference_constant_time.json"))

    def test_small_n_executes_and_certifies(self):
        # N=6, cap=3: two 3-card piles; eps=1/2 is loose.
        prof = self.prof
        plan = R.plan_deterministic_routing(prof, 6, F(1, 2), r_max=6, p_max=3)
        self.assertIsNotNone(plan)
        ex = plan.execute(prof)
        self.assertEqual(sorted(flat_deck(ex.final_layout)), list(range(6)))
        self.assertEqual(len(ex.final_layout), 1)
        c = plan.cert
        self.assertEqual(c.model, "ideal")
        self.assertLessEqual(c.tv_upper, F(1, 2))
        self.assertEqual(ex.total_seconds, c.canonical_seconds)
        # Certificate recomputes identically.
        qu = R.round_down_q(R.finite_macro_q(c.sizes, c.r))
        self.assertEqual(qu, c.q_used)
        self.assertEqual(R.macro_tv_bound(6, qu, c.macros), c.tv_upper)

    def test_single_pile_family_when_n_le_cap(self):
        plan = R.plan_deterministic_routing(self.prof, 3, F(1, 2), r_max=6)
        self.assertIsNotNone(plan)
        c = plan.cert
        self.assertEqual(c.sizes, (3,))
        ex = plan.execute(self.prof)
        self.assertEqual(ex.total_seconds, c.canonical_seconds)
        self.assertLessEqual(c.tv_upper, F(1, 2))

    def test_no_riffle_priced_is_error(self):
        from experiments.human_shuffle.profile import synthetic_profile
        prof = synthetic_profile("nocut", 5, {"cut": "1", "stack": "1"})
        with self.assertRaises(ProfileError):
            R.plan_deterministic_routing(prof, 6, F(1, 2))

    def test_cap_one_ideal_infeasible_family(self):
        from experiments.human_shuffle.profile import synthetic_profile
        prof = synthetic_profile("cap1", 1, {"cut": "1", "stack": "1",
                                             "riffle": "2", "move_chunk": "1"})
        # No pile of size >= 2 can ever be riffled: the searched family is
        # empty, so no feasible plan exists in this family search.
        plan = R.plan_deterministic_routing(prof, 6, F(1, 2))
        self.assertIsNone(plan)


class TestSpeedupEquivalence20261223(unittest.TestCase):
    """The 2026-12-23 speedups (guide 3 §1) must return identical results.

    Pins: (a) the log1p fast path in ``min_macros`` against the exact
    doubling/bisection search it replaced; (b) ``cutoff`` pruning in
    ``plan_deterministic_routing`` — a cutoff strictly above the search's
    own best returns the identical plan, and a cutoff below every plan
    prunes to ``None``; (c) the integer sweep ``chain`` against the
    ``fixed_exchange_tv`` oracle it accelerates.
    """

    def setUp(self):
        self.prof = load_profile(
            os.path.join(REPO, "examples", "profiles", "reference_constant_time.json"))

    @staticmethod
    def _min_macros_reference(n, q, eps, *, max_t=65536, all_pairs=False):
        """Pre-2026-12-23 doubling/bisection search, exact arithmetic only."""
        if q <= 0:
            return None
        if R.macro_tv_bound(n, q, 0, all_pairs=all_pairs) <= eps:
            return 0
        lo, hi = 0, 1
        while R.macro_tv_bound(n, q, hi, all_pairs=all_pairs) > eps:
            hi *= 2
            if hi > max_t:
                return None
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if R.macro_tv_bound(n, q, mid, all_pairs=all_pairs) <= eps:
                hi = mid
            else:
                lo = mid
        return hi

    def test_min_macros_fast_path_matches_exact_search(self):
        cases = [
            (6, F(1, 5), F(1, 2), False),
            (6, F(1, 50), F(1, 100), False),
            (99, F(1, 1000), F(1, 1000), False),
            (99, F(3, 1000000), F(1, 1000), False),
            (500, F(1, 1000000), F(1, 1000), False),
            (500, F(7, 1000000), F(1, 100), False),
            (52, F(1, 500), F(1, 100), True),
            (99, F(1, 2), F(1, 4), True),
        ]
        for n, q, eps, ap in cases:
            t_ref = self._min_macros_reference(n, q, eps, all_pairs=ap)
            t_new = R.min_macros(n, q, eps, all_pairs=ap)
            self.assertEqual(t_new, t_ref,
                             msg=f"n={n} q={q} eps={eps} all_pairs={ap}")
            # A capped max_t reports None exactly when the true t exceeds
            # the cap, and the capped value exactly at the cap.
            if t_ref is not None and t_ref > 1:
                self.assertIsNone(
                    R.min_macros(n, q, eps, max_t=t_ref - 1, all_pairs=ap))
                self.assertEqual(
                    R.min_macros(n, q, eps, max_t=t_ref, all_pairs=ap), t_ref)

    def test_cutoff_identical_plan_and_pruning(self):
        import dataclasses
        # cap=3 excludes the whole-deck single-pile family (n > cap), whose
        # search is deliberately NOT cutoff-pruned, so "cutoff below every
        # plan" really prunes the whole search to None.
        prof = dataclasses.replace(self.prof, max_riffle_cards=3)
        for n, eps in [(6, F(1, 2)), (8, F(1, 4)), (12, F(1, 8))]:
            base = R.plan_deterministic_routing(prof, n, eps, r_max=6)
            self.assertIsNotNone(base)
            # Cutoff strictly above the search's own best: identical plan.
            cut = R.plan_deterministic_routing(
                prof, n, eps, r_max=6,
                cutoff=2 * base.cert.canonical_seconds)
            self.assertIsNotNone(cut)
            self.assertEqual(cut.cert, base.cert)
            self.assertEqual(cut.actions, base.actions)
            # Cutoff below every plan: everything prunes to None.
            self.assertIsNone(
                R.plan_deterministic_routing(prof, n, eps, r_max=6,
                                             cutoff=F(1, 2)))

    def test_exchange_chain_matches_fixed_exchange_tv(self):
        from experiments.literature_model_checks import (chain,
                                                         fixed_exchange_tv)
        params = [(6, 3, 1), (8, 4, 2), (10, 5, 2), (12, 6, 3), (16, 8, 4),
                  (52, 26, 13), (99, 50, 25), (100, 50, 25)]
        for n, m, k in params:
            qs = chain(n, m, k, 8)
            self.assertEqual(len(qs), 9)
            for t in range(9):
                self.assertEqual(qs[t], fixed_exchange_tv(n, m, k, t),
                                 msg=f"n={n} m={m} k={k} t={t}")


class TestRandomizedPlans(unittest.TestCase):
    def setUp(self):
        import dataclasses
        base = load_profile(
            os.path.join(REPO, "examples", "profiles", "reference_constant_time.json"))
        self.prof = dataclasses.replace(base, randomized_counts_enabled=True)

    def test_small_n_executes_and_certifies(self):
        plan = R.plan_randomized_routing(self.prof, 6, F(1, 2))
        self.assertIsNotNone(plan)
        c = plan.cert
        self.assertEqual(c.model, "randomized_counts")
        self.assertLessEqual(c.chi2, 4 * F(1, 2) ** 2)
        ex = plan.execute(self.prof)
        self.assertEqual(ex.total_seconds, c.canonical_seconds)
        self.assertEqual(sorted(flat_deck(ex.final_layout)), list(range(6)))
        # Bound recomputes from chi2 exactly.
        self.assertEqual(c.tv_upper,
                         min(F(1), R._sqrt_upper(c.chi2) / 2))

    def test_opt_in_required(self):
        base = load_profile(
            os.path.join(REPO, "examples", "profiles", "reference_constant_time.json"))
        with self.assertRaises(ProfileError):
            R.plan_randomized_routing(base, 6, F(1, 2))

    def test_expected_bounds_ordering(self):
        plan = R.plan_randomized_routing(self.prof, 8, F(1, 4))
        c = plan.cert
        # E[chunks] may fall below the balanced table's cell count for small
        # n, so only the worst-case bound is guaranteed to dominate:
        self.assertGreaterEqual(c.worst_seconds, c.canonical_seconds)
        self.assertGreaterEqual(c.worst_seconds, c.expected_seconds)


if __name__ == "__main__":
    unittest.main()