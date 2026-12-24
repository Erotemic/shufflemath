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
        self.assertEqual(rep["seconds_by_r"][8], "2796")
        self.assertEqual(rep["seconds_by_r"][16], "3756")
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

    def test_spectrum_nesting_k6(self):
        # increment 3: exact nesting extends to k=6 (11 shapes); the new
        # factor has degree p(6)-p(5) = 4 and its roots stay far below the
        # pair bottleneck 9/490 (Durand-Kerner diagnostic, huge margin).
        sizes10 = self.sizes10
        _, mat5 = L.membership_chain_shapes(sizes10, self.table10, 5)
        _, mat6 = L.membership_chain_shapes(sizes10, self.table10, 6)
        cp5, cp6 = L._char_poly(mat5), L._char_poly(mat6)
        q, rem = self._divpoly(cp6, cp5)
        self.assertEqual(rem, [Fraction(0)] * len(rem))
        self.assertEqual(len(q) - 1, 4)
        roots = L._durand_kerner(q)
        self.assertLess(max(abs(z) for z in roots), Fraction(9, 490) / 100)


class TestDegree2Sector(unittest.TestCase):
    """A2 increment 3: the labeled degree-2 sector has NO hidden modes.

    For uniform sizes ``(s,)*p`` with identical rows (cnts = (m,)*p) the
    labeled pile-pair chain on ordered pile pairs has exact rank 2:
    spectrum {1, lambda_2} union {0}^{p^2-2} with
    lambda_2 = -(s-m)/(s(s-1)) = trace - 1.  Hand proof: the antisymmetric
    sector, the diagonal fiber, and the off-diagonal fiber are all in the
    kernel (source-independent rows), and the symmetric sector lumps to the
    2-state shape chain.  This makes the pair-collision rate the exact and
    COMPLETE degree-2 contraction for the L^2 assembly.
    """

    def test_rank_two_and_lambda_two(self):
        for sizes in [(2, 2), (4, 4), (6, 6), (5, 5, 5, 5, 5),
                      (10, 10, 10, 10, 10), (50,) * 10]:
            sizes = tuple(sizes)
            table = RT.balanced_overlap(sizes)
            rep = L.degree2_sector_report(sizes, table)
            self.assertEqual(rep["rank"], 2, sizes)
            self.assertTrue(rep["lambda_2_matches_trace"], sizes)
            self.assertTrue(rep["antisymmetric_in_kernel"], sizes)
            p, s = len(sizes), sizes[0]
            m = s // p
            self.assertEqual(rep["lambda_2"],
                             str(Fraction(-(s - m), s * (s - 1))), sizes)

    def test_headline_lambda_two_is_9_490(self):
        sizes = tuple([50] * 10)
        rep = L.degree2_sector_report(sizes, RT.balanced_overlap(sizes))
        self.assertEqual(rep["lambda_2"], "-9/490")
        self.assertEqual(rep["trace_minus_1"], "-9/490")

    def test_rejects_nonuniform_tables(self):
        with self.assertRaises(ValueError):
            # non-uniform sizes
            L.pile_pair_chain((6, 2), [[3, 1], [3, 1]])
        with self.assertRaises(ValueError):
            # identical rows but columns don't fill (cnts != sizes/p)
            L.pile_pair_chain(tuple([50] * 10),
                              [[8, 8, 6, 6, 4, 4, 4, 4, 3, 3]] * 10)


class TestResidualAwareEstimate(unittest.TestCase):
    """A2 increment 3: residual-aware chain bound at the headline instance.

    Pins the CONJECTURAL (R, r, seconds) results of
    ``residual_aware_estimate``: TV <= (n-1) gamma^R + residual(R, r) with
    gamma = 9/490 exact and two residual assemblies (flat R*p*d_s(r),
    telescope p*d_s(r)/(1-gamma)).  These pin the mirror numbers, not a
    certificate -- the residual decay and the (n-1) constant are open.
    """

    def test_eps_1_1000(self):
        rep = L.residual_aware_estimate(500, Fraction(1, 1000))
        self.assertEqual(rep["R_rounds"], 4)
        self.assertEqual(rep["gamma"], "9/490")
        a = rep["assemblies"]
        self.assertEqual(a["flat"]["r"], 21)
        self.assertEqual(a["flat"]["seconds"], "4356")
        self.assertTrue(a["flat"]["total_le_eps"])
        self.assertEqual(a["telescope"]["r"], 19)
        self.assertEqual(a["telescope"]["seconds"], "4116")
        self.assertTrue(a["telescope"]["total_le_eps"])

    def test_eps_1_100(self):
        rep = L.residual_aware_estimate(500, Fraction(1, 100))
        self.assertEqual(rep["R_rounds"], 4)
        a = rep["assemblies"]
        self.assertEqual(a["flat"]["r"], 18)
        self.assertEqual(a["flat"]["seconds"], "3996")
        self.assertTrue(a["flat"]["total_le_eps"])
        self.assertEqual(a["telescope"]["r"], 16)
        self.assertEqual(a["telescope"]["seconds"], "3756")
        self.assertTrue(a["telescope"]["total_le_eps"])

    def test_delta_table_spot_values(self):
        rep = L.residual_aware_estimate(500, Fraction(1, 1000))
        d = rep["delta_table"]
        # exact a-shuffle TV at s=50: halving per extra pass at large r
        self.assertAlmostEqual(d["16"], 0.0006343519883450761, places=15)
        self.assertAlmostEqual(d["8"], 0.1582415, places=6)
        self.assertGreater(d["8"], d["16"])
        self.assertGreater(d["16"], d["24"])


class TestLabeledSector(unittest.TestCase):
    """A2 increment 4: labeled degree-k chain sector structure.

    For uniform sizes (s,)*p with identical rows, the labeled k-card
    membership chain on ordered pile k-tuples satisfies: chi(shape M_k)
    divides chi(labeled) exactly; lambda_2 = -(s-m)/(s(s-1)) has exact
    multiplicity C(k,2) (one pair-collision mode per tracked pair); and
    every other root has modulus strictly below |lambda_2|.  So the pair
    mode is the exact RATE bottleneck at every degree <= 4 -- the extra
    labeled sectors raise multiplicity (constants), never rates.  Degree 4
    (p^k = 81 states, ~80 s char poly) is recorded in the ledger, not
    pinned here for runtime.
    """

    def test_degree3_structure(self):
        for sizes in [(3, 3, 3), (6, 6, 6)]:
            sizes = tuple(sizes)
            table = RT.balanced_overlap(sizes)
            rep = L.labeled_sector_report(sizes, table, 3)
            self.assertTrue(rep["chi_shape_divides"], sizes)
            self.assertEqual(rep["lambda_2_multiplicity"], 3, sizes)
            self.assertEqual(rep["lambda_2_multiplicity_expected"], 3, sizes)
            self.assertTrue(rep["stationary_eigenvalue_simple"], sizes)
            self.assertTrue(rep["next_below_lambda_2"], sizes)

    def test_lambda_two_values(self):
        for sizes, expected in [((3, 3, 3), "-1/3"), ((6, 6, 6), "-2/15")]:
            rep = L.labeled_sector_report(tuple(sizes),
                                          RT.balanced_overlap(tuple(sizes)), 3)
            self.assertEqual(rep["lambda_2"], expected, sizes)

    def test_rejects_bad_inputs(self):
        table = RT.balanced_overlap((3, 3, 3))
        with self.assertRaises(ValueError):
            # s < k: a group of 4 cards cannot sit in a pile of 3
            L.labeled_k_chain((3, 3, 3), table, 4)
        with self.assertRaises(ValueError):
            # non-uniform sizes
            L.labeled_k_chain((6, 2, 4), [[3, 1, 2]] * 3, 3)


if __name__ == "__main__":
    unittest.main()