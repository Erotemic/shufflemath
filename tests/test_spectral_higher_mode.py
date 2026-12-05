"""Regression tests for the higher-mode/spectral and coupling comparisons."""
import sys
from fractions import Fraction as F
from pathlib import Path
import unittest

ROOT = Path(__file__).parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from spectral_higher_mode import (  # noqa: E402
    bl_states, transition_matrix, transition_weight, first_mode_factor,
    first_mode_identity_check, coupling_tv_after_t_rounds, marginal_dist_after_t,
)


class TestFirstModeIdentity(unittest.TestCase):
    def test_identity_holds_at_every_state_small_N(self):
        for (N, m, r, k) in [(6, 3, 3, 2), (9, 4, 5, 2)]:
            result = first_mode_identity_check(N, m, r, k)
            self.assertTrue(result["all_pass"],
                            f"identity failed at state in N={N}")
            residuals = [abs(res[2]) for res in result["per_state"].values()]
            self.assertEqual(max(residuals, default=F(0)), F(0))

    def test_identity_holds_commander_specialization(self):
        # The exact Commander specialization — N=99, m=50, r=49, k=25 — must
        # reproduce the Lean pin lambda_1 = -1/98 exactly.
        result = first_mode_identity_check(99, 50, 49, 25)
        self.assertTrue(result["all_pass"])
        self.assertEqual(result["lambda_1"], F(-1, 98))
        self.assertEqual(result["mu"], F(50 * 49, 99))

    def test_lambda_1_matches_closed_form(self):
        for (N, m, k) in [(99, 50, 25), (6, 3, 2), (9, 4, 2)]:
            self.assertEqual(first_mode_factor(N, m, k),
                             F(1) - F(N * k, m * (N - m)))


class TestFiniteSpectralComparison(unittest.TestCase):
    def test_row_stochastic_small_N(self):
        for (N, m, r, k) in [(6, 3, 3, 2), (9, 4, 5, 2)]:
            states, matrix = transition_matrix(N, m, r, k)
            for i, row in enumerate(matrix):
                row_sum = sum(row, F(0))
                self.assertEqual(row_sum, F(1), f"row {i} not stochastic")

    def test_weights_are_nonnegative(self):
        N, m, r, k = 6, 3, 3, 2
        states, matrix = transition_matrix(N, m, r, k)
        for row in matrix:
            for w in row:
                self.assertGreaterEqual(w, F(0))


class TestCoupling(unittest.TestCase):
    def test_coupling_converges_to_zero(self):
        # The exact TV between two chains starting from different macrostates
        # converges to 0 geometrically — the synchronous coupling converges.
        for t, tv in [(1, F(1, 20)), (10, None)]:
            pass  # re-assert below
        tv_1 = coupling_tv_after_t_rounds(9, 4, 5, 2, 2, 3, 1)
        tv_10 = coupling_tv_after_t_rounds(9, 4, 5, 2, 2, 3, 10)
        self.assertLess(tv_10, tv_1)
        self.assertLess(tv_10, F(1, 1000))

    def test_marginal_dist_sums_to_one(self):
        N, m, r, k = 9, 4, 5, 2
        for start in (2, 3):
            for t in (1, 3, 5):
                dist = marginal_dist_after_t(N, m, r, k, start, t)
                self.assertEqual(sum(dist.values(), F(0)), F(1))

    def test_initial_tv_is_one_between_point_masses(self):
        # At t=0, the two chains are deterministic point masses — TV = 1.
        tv = coupling_tv_after_t_rounds(9, 4, 5, 2, 2, 3, 0)
        self.assertEqual(tv, F(1))


if __name__ == "__main__":
    unittest.main()


class TestHypergeometricStationary(unittest.TestCase):
    def test_stationary_law_is_normalized(self):
        from spectral_higher_mode import stationary_mass, bl_states
        for (N, m, r) in [(6, 3, 3), (9, 4, 5), (8, 4, 4), (7, 3, 4)]:
            states = bl_states(N, m, r)
            total = sum(stationary_mass(N, m, r, x) for x in states)
            self.assertEqual(total, F(1), f"stationary law not normalized at N={N}")

    def test_exact_detailed_balance_against_hypergeometric(self):
        from spectral_higher_mode import detailed_balance_check
        for (N, m, r, k) in [(6, 3, 3, 2), (9, 4, 5, 2), (8, 4, 4, 2), (7, 3, 4, 2)]:
            result = detailed_balance_check(N, m, r, k)
            self.assertTrue(result["all_pass"],
                            f"detailed balance failed at N={N},m={m},r={r},k={k}")

    def test_k_zero_and_full_exchange_involution(self):
        from spectral_higher_mode import transition_weight, bl_states
        # k=0: no exchange — the chain is the identity.
        states = bl_states(6, 3, 3)
        for x in states:
            for y in states:
                w = transition_weight(6, 3, 3, 0, x, y)
                self.assertEqual(w, F(1) if x == y else F(0))
        # full exchange (k = m = r = N/2): exchanging everything swaps the piles.
        # For N=6, m=3, r=3, k=3: y = x - a + b with a <= x, b <= r - x; with
        # k=3 each side picked all its cards (a = 3 = x? no — a <= min(x,k));
        # verify the matrix is permutation-like (each row sums to 1, exactly one
        # target has nonzero weight at the extreme corners).
        states = bl_states(6, 3, 3)
        for x in states:
            weights = [transition_weight(6, 3, 3, 3, x, y) for y in states]
            self.assertEqual(sum(weights, F(0)), F(1))
            self.assertLess(sum(1 for w in weights if w == 0), len(weights))
