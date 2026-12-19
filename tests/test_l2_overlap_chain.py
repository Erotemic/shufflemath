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


if __name__ == "__main__":
    unittest.main()