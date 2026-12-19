"""A2 increment-1 guards for the L^2 overlap-chain probe.

Pins the exact-rational core of
``dev/human_shuffle_planner/l2_overlap_chain.py``:

* the PRODUCTION one-card position kernel (old -> new under
  ``tv.riffle_step`` semantics) against the production pushforward,
* double stochasticity of the kernel (the structural reason the
  uniform-position cross-pile average is exactly the idealized ``b``),
* the exact membership-chain rationals of the dense balanced 10x50
  table (4/49, 1/10, -9/490 -- the audit's measured degree-2
  contraction),
* the chain assembly estimate at the headline instance (4 rounds =
  2 macros at eps=1/1000, CONJECTURAL -- this test pins the mirror
  numbers, not a certificate).

Run: ``python3 -I -m unittest discover -s tests`` (pytest not installed
in this environment).
"""
from __future__ import annotations

import os
import sys
import unittest
from fractions import Fraction

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
sys.path.insert(0, os.path.join(REPO, "dev", "human_shuffle_planner"))

import l2_overlap_chain as L  # noqa: E402
from experiments.human_shuffle import routing as RT  # noqa: E402


class TestPositionKernel(unittest.TestCase):
    def test_matches_production_pushforward(self):
        # Every (s, u, v) for s <= 5 against riffle_step point masses.
        checks = L.verify_position_kernel(5)
        self.assertEqual(checks, 1 + 4 + 9 + 16 + 25)

    def test_doubly_stochastic(self):
        for s in range(1, 7):
            K = L.single_pass_kernel(s)
            for u in range(s):
                self.assertEqual(sum(K[u]), 1, (s, u))
            for v in range(s):
                self.assertEqual(sum(K[u][v] for u in range(s)), 1,
                                 (s, v))

    def test_kernel_pow_two_equals_product(self):
        K = L.single_pass_kernel(4)
        self.assertEqual(L.position_kernel_pow(4, 2), L._matmul(K, K))
        self.assertEqual(L.position_kernel_pow(4, 0),
                         tuple(tuple(Fraction(int(i == j))
                                     for j in range(4))
                               for i in range(4)))


class TestMembershipChain(unittest.TestCase):
    def test_dense_10x50_exact_rationals(self):
        sizes = tuple([50] * 10)
        table = RT.balanced_overlap(sizes)
        a, b, lam2 = L.membership_chain(sizes, table)
        self.assertEqual(a, Fraction(4, 49))
        self.assertEqual(b, Fraction(1, 10))
        self.assertEqual(lam2, Fraction(-9, 490))

    def test_cross_pile_uniform_average_is_idealized_b(self):
        # Double stochasticity of K^r makes the uniform-position average
        # of P(same dest | diff piles) exactly the idealized b, for ANY r.
        sizes = (4, 4)
        table = RT.balanced_overlap(sizes)
        a, b, _ = L.membership_chain(sizes, table)
        cp = L.cross_pile_same_dest(sizes, table, 3)
        self.assertEqual(cp["per_pair"][(0, 1)]["avg"], b)


class TestAssemblyEstimate(unittest.TestCase):
    def test_headline_chain_estimate(self):
        rep = L.assembly_estimate(500, Fraction(1, 1000))
        self.assertEqual(rep["a"], "4/49")
        self.assertEqual(rep["b"], "1/10")
        self.assertEqual(rep["lam2"], "-9/490")
        # 4 rounds = 2 macros: 499*(9/490)^4 ~ 5.7e-5 <= 1e-3 while
        # 3 rounds gives 3.1e-3 > 1e-3, so the round count is exactly 4.
        self.assertEqual(rep["t_min_rounds"], 4)
        self.assertEqual(rep["t_min_macros"], 2)
        self.assertEqual(rep["seconds_by_r"][8], "2836")
        self.assertEqual(rep["seconds_by_r"][16], "3796")
        # coupling comparison at r=16 (the incumbent certificate's r).
        self.assertEqual(rep["t_min_coupling_r16"], 133)

    def test_chain_bound_arithmetic(self):
        g = Fraction(9, 490)
        # eps=1/1000 needs exactly 4 rounds ...
        self.assertGreater(499 * g ** 3, Fraction(1, 1000))
        self.assertLessEqual(499 * g ** 4, Fraction(1, 1000))
        # ... and 3 rounds suffice at eps=1/100 (499*g^3 ~ 3.1e-3).
        self.assertLessEqual(499 * g ** 3, Fraction(1, 100))
        self.assertGreater(499 * g ** 2, Fraction(1, 100))


class TestShapeChain(unittest.TestCase):
    """A2 increment 2: exact k-card membership SHAPE chains.

    Pins the exact transition matrices and the exact spectrum nesting
    ``spec(M_2) subset spec(M_3) subset spec(M_4) subset spec(M_5)`` for
    the dense balanced 10x50 table (and the 5x25 table), including the
    closed form lambda_2 = -(s-m)/(s(s-1)) with m = s/p.
    """

    def setUp(self):
        self.sizes10 = tuple([50] * 10)
        self.table10 = RT.balanced_overlap(self.sizes10)
        self.sizes5 = tuple([25] * 5)
        self.table5 = RT.balanced_overlap(self.sizes5)

    def test_k2_reproduces_membership_chain(self):
        shapes, mat = L.membership_chain_shapes(self.sizes10, self.table10, 2)
        self.assertEqual(shapes, [(2,), (1, 1)])
        self.assertEqual(mat[0], [Fraction(4, 49), Fraction(45, 49)])
        self.assertEqual(mat[1], [Fraction(1, 10), Fraction(9, 10)])
        a, b, _ = L.membership_chain(self.sizes10, self.table10)
        self.assertEqual(mat[0][0], a)
        self.assertEqual(mat[1][0], b)

    def test_rows_sum_to_one(self):
        for k in (2, 3, 4, 5):
            _, mat = L.membership_chain_shapes(self.sizes10, self.table10, k)
            for row in mat:
                self.assertEqual(sum(row), 1, k)

    def test_k3_exact_rows(self):
        shapes, mat = L.membership_chain_shapes(self.sizes10, self.table10, 3)
        i3, i21, i111 = (shapes.index(s) for s in ((3,), (2, 1), (1, 1, 1)))
        # hand-verified: 10*C(5,3)/C(50,3) = 1/196,
        # 90*C(5,2)C(5,1)/C(50,3) = 45/196, 120*C(5,1)^3/C(50,3) = 75/98
        self.assertEqual(mat[i3], [Fraction(1, 196), Fraction(45, 196),
                                   Fraction(75, 98)])
        # (1,1,1) row is the exact i.i.d.-uniform-destination law:
        # singleton groups are independent (diff piles => independent
        # noise), each card uniform over the p=10 destinations:
        # [10*(1/10)^3, 3*10*(1/10)^3*(9/10), 10*9*8/10^3] = [1/100, 27/100, 18/25].
        self.assertEqual(mat[i111], [Fraction(1, 100), Fraction(27, 100),
                                     Fraction(18, 25)])
        self.assertEqual(sum(mat[i21]), 1)

    def test_lam2_closed_form(self):
        # lambda_2 = -(s-m)/(s(s-1)), m = s/p:  pair collision rates are
        # a = (m-1)/(s-1) (same pile) and b = m/s (different piles).
        for sizes in (self.sizes10, self.sizes5):
            s = sizes[0]
            m = s // len(sizes)
            _, _, lam2 = L.membership_chain(sizes,
                                            RT.balanced_overlap(sizes))
            self.assertEqual(lam2, -Fraction(s - m, s * (s - 1)))

    def test_spectrum_nesting_10x50(self):
        # Exact char polys; verify the shared factors by exact evaluation
        # and exact polynomial division (no floats in the certificate).
        cps = {}
        for k in (2, 3, 4, 5):
            _, mat = L.membership_chain_shapes(self.sizes10, self.table10, k)
            cps[k] = L._char_poly(mat)

        def peval(coeffs, x):
            acc = Fraction(0)
            for c in coeffs:
                acc = acc * x + c
            return acc

        # k=3 spectrum is exactly {1, -9/490, 3/4900}.
        for r in (Fraction(1), Fraction(-9, 490), Fraction(3, 4900)):
            self.assertEqual(peval(cps[3], r), 0, r)
        # k=4 and k=5 char polys are divisible by the k=3 char poly
        # (exact nesting of the lumped spectra); the quotient has one
        # coefficient more than the degree drop.
        for k in (4, 5):
            q, rem = self._divpoly(cps[k], cps[3])
            self.assertEqual(rem, [Fraction(0)] * len(rem), k)
            self.assertEqual(len(q) - 1,
                             (len(cps[k]) - 1) - (len(cps[3]) - 1), k)

    def test_spectrum_nesting_5x25(self):
        cps = {}
        for k in (2, 3, 4):
            _, mat = L.membership_chain_shapes(self.sizes5, self.table5, k)
            cps[k] = L._char_poly(mat)
        # lambda_2 = -1/30 exactly; the new k=3 root is exactly 1/575.
        self.assertEqual(cps[2], [Fraction(1), Fraction(-29, 30),
                                  Fraction(-1, 30)])
        q, rem = self._divpoly(cps[3], cps[2])
        self.assertEqual(rem, [Fraction(0), Fraction(0)])
        self.assertEqual(q, [Fraction(1), Fraction(-1, 575)])

    def test_contraction_diagnostic(self):
        rep = L.shape_chain_contraction(self.sizes10, self.table10, 2)
        self.assertAlmostEqual(float(rep["lam_k"]), 9 / 490, places=10)
        rep3 = L.shape_chain_contraction(self.sizes10, self.table10, 3)
        # second-largest modulus eigenvalue of the 3-state chain is still
        # the degree-2 rate: the bottleneck is the pair mode.
        self.assertAlmostEqual(float(rep3["lam_k"]), 9 / 490, places=10)

    def test_rejects_infeasible_tables(self):
        with self.assertRaises(ValueError):
            L.membership_chain_shapes((50, 49),
                                      [[5, 5] for _ in range(2)], 2)
        # rows must sum to the pile size
        with self.assertRaises(ValueError):
            L.membership_chain_shapes(tuple([50] * 10),
                                      [[5] * 9 + [4]] * 10, 2)
        # identical rows with equal sizes force cnts = sizes/p (column
        # feasibility), so a non-uniform cnts row is infeasible.
        with self.assertRaises(ValueError):
            L.membership_chain_shapes(tuple([50] * 10),
                                      [[8, 8, 6, 6, 4, 4, 4, 4, 3, 3]] * 10,
                                      2)

    @staticmethod
    def _divpoly(a, b):
        n, m = len(a) - 1, len(b) - 1
        q = [Fraction(0)] * (n - m + 1)
        r = list(a)
        for i in range(n - m + 1):
            coef = r[i] / b[0]
            q[i] = coef
            for j in range(m + 1):
                r[i + j] -= coef * b[j]
        return q, r[n - m + 1:]


if __name__ == "__main__":
    unittest.main()