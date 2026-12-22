"""A2 research-core guards: EXACT ladder structure of the shape (cluster) chain.

Every claim here is exact rational arithmetic (zero-remainder polynomial
division / exact evaluation) verified at the headline dense balanced 10x50
table -- no float root-finding in the pinned facts.  The full derivation and
the float root values live in ``dev/human_shuffle_planner/shape_chain_ladder.py``.

Pinned facts (ledger 2026-12-21 "exact ladder"):

* EXACT FACTORIZATION.  chi_k(x) = (x-1)(x+9/490)(x-3/4900) Q_k(x) for every
  k >= 3, with Q_k monic in Q[x] of degree p(k)-3; chi_2 = (x-1)(x+9/490).
  The pair mode lam2 = -9/490 and triple mode r3 = 3/4900 are exact roots of
  chi_k at every degree (exact evaluation, not just division).
* CUMULATIVE DIVISIBILITY.  Q_3 | Q_4 | Q_5 | ... | Q_8 exactly.
* IDENTIFICATION.  rho_k (the review's W_k-quotient rate) is the top-modulus
  root of R_k = Q_k / Q_{k-1}, NOT of Q_k.  RIGOROUS intervals (exact quadratic
  formula + rational discriminant bisection) pin rho_4 and rho_5; these
  reproduce the review's rho_4 = 4.1e-4 and (via the deg-7 float R_8) rho_8 =
  3.25e-7.
* CONJECTURE.  rho_k <= (c/sqrt s)^k for 4 <= k <= 8 with c = 1.1 (binding at
  k = 8).  Checked here with the rigorous rho_4, rho_5 and float rho_6..rho_8.

Run: ``python3 -m unittest discover -s tests`` (pytest not installed).
"""
from __future__ import annotations

import os
import sys
import unittest
from fractions import Fraction as F

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
sys.path.insert(0, os.path.join(REPO, "dev", "human_shuffle_planner"))

import shape_chain_ladder as SL  # noqa: E402
from l2_overlap_chain import membership_chain_shapes, _char_poly  # noqa: E402
from experiments.human_shuffle import routing as RT  # noqa: E402

S, P = 50, 10
SIZES = tuple([S] * P)
TABLE = RT.balanced_overlap(SIZES)
LAM2 = F(-9, 490)
R3 = F(3, 4900)

_MAT = {}  # memoize the (expensive) shape-chain matrix per degree


def mat_of(k):
    if k not in _MAT:
        _, m = membership_chain_shapes(SIZES, TABLE, k)
        _MAT[k] = m
    return _MAT[k]


def chi_ascending(k):
    return SL.asc(_char_poly(mat_of(k)))


def Q_of(k):
    """Exact Q_k = chi_k / [(x-1)(x+9/490)(x-3/4900)], ascending monic (k>=3)."""
    q, rem = SL.exact_divide(chi_ascending(k), [F(-1), F(1)])
    assert not any(rem)
    q, rem = SL.exact_divide(q, [F(-LAM2), F(1)])
    assert not any(rem)
    q, rem = SL.exact_divide(q, [F(-R3), F(1)])
    assert not any(rem)
    return q


def peval(poly, x):
    v = F(0)
    for c in reversed(poly):
        v = v * x + c
    return v


class TestExactFactorization(unittest.TestCase):
    def test_stationary_and_pair_factors_at_every_degree(self):
        for k in range(2, 9):
            chi = chi_ascending(k)
            self.assertEqual(peval(chi, F(1)), F(0), f"k={k}: x=1 not a root")
            self.assertEqual(peval(chi, LAM2), F(0),
                             f"k={k}: lam2=-9/490 not a root")

    def test_triple_factor_from_degree_three(self):
        for k in range(3, 9):
            chi = chi_ascending(k)
            self.assertEqual(peval(chi, R3), F(0),
                             f"k={k}: r3=3/4900 not a root")

    def test_Q_factorization_exact(self):
        # chi_k = (x-1)(x-lam2)(x-r3) Q_k with zero remainder, k >= 3
        for k in range(3, 9):
            chi = chi_ascending(k)
            q, rem = SL.exact_divide(chi, [F(-1), F(1)])
            self.assertFalse(any(rem), f"k={k}: (x-1) does not divide")
            q, rem = SL.exact_divide(q, [F(-LAM2), F(1)])
            self.assertFalse(any(rem), f"k={k}: (x-lam2) does not divide")
            q, rem = SL.exact_divide(q, [F(-R3), F(1)])
            self.assertFalse(any(rem), f"k={k}: (x-r3) does not divide")
            pk = len(mat_of(k))  # number of shape states = p(k)
            self.assertEqual(len(q) - 1, pk - 3,
                             f"k={k}: deg Q_k != p(k)-3")

    def test_Q3_is_constant_one(self):
        # chi_3 splits completely: Q_3 = 1
        self.assertEqual(Q_of(3), [F(1)])


class TestCumulativeLadder(unittest.TestCase):
    def test_Q_divisibility_chain(self):
        Q = {k: Q_of(k) for k in range(3, 9)}
        for k in range(4, 9):
            self.assertTrue(SL.divides(Q[k], Q[k - 1]),
                            f"Q{k-1} does not divide Q{k}")


class TestLadderGenerality(unittest.TestCase):
    """The factorization + cumulative ladder are NOT a headline-table artifact:
    they hold on a second instance (p=5, s=50, m=10) with the TABLE-SPECIFIC
    universal factors  lam2 = -(s-m)/(s(s-1)),  r3 = 2(p-2)(s-m)/(p s(s-1)(s-2)).
    This is evidence the ladder is a general structural theorem (a filtration of
    the shape chain), not a coincidence of the 10x50 table."""

    P2, S2 = 5, 50

    def setUp(self):
        m = self.S2 // self.P2
        assert self.P2 * m == self.S2
        self.sizes = tuple([self.S2] * self.P2)
        self.table = RT.balanced_overlap(self.sizes)
        self.lam2 = -F(self.S2 - m, self.S2 * (self.S2 - 1))
        self.r3 = 2 * (self.P2 - 2) * (self.S2 - m) / F(
            self.P2 * self.S2 * (self.S2 - 1) * (self.S2 - 2))

    def _Q(self, k):
        _, mat = membership_chain_shapes(self.sizes, self.table, k)
        chi = SL.asc(_char_poly(mat))
        q, rem = SL.exact_divide(chi, [F(-1), F(1)])
        self.assertFalse(any(rem))
        q, rem = SL.exact_divide(q, [F(-self.lam2), F(1)])
        self.assertFalse(any(rem), f"k={k}: table-specific lam2 not a factor")
        q, rem = SL.exact_divide(q, [F(-self.r3), F(1)])
        self.assertFalse(any(rem), f"k={k}: table-specific r3 not a factor")
        return q

    def test_factorization_and_ladder_second_instance(self):
        Q = {k: self._Q(k) for k in range(3, 6)}
        for k in range(4, 6):
            self.assertTrue(SL.divides(Q[k], Q[k - 1]),
                            f"second instance: Q{k-1} does not divide Q{k}")


class TestRigorousRho(unittest.TestCase):
    def test_rho4_rigorous_interval_matches_review(self):
        R4 = Q_of(4)  # R_4 = Q_4 / Q_3 = Q_4 (Q_3 constant)
        tm, _, _ = SL.rig_quad_top(R4)
        # the review's rho_4 = 4.1e-4: rigorous bound 4.1035e-4 < rho_4 < 4.1037e-4
        self.assertLess(4.1035e-4, tm)
        self.assertLess(tm, 4.1037e-4)

    def test_rho5_rigorous_interval(self):
        R5, rem = SL.exact_divide(Q_of(5), Q_of(4))
        self.assertFalse(any(rem))
        tm, _, _ = SL.rig_quad_top(R5)
        # rho_5 = 1.8421697e-5 (top modulus of R_5)
        self.assertLess(1.8420e-5, tm)
        self.assertLess(tm, 1.8423e-5)

    def test_conjecture_c_one_point_one(self):
        # rho_k <= (1.1/sqrt(s))^k for k=4..8; rigorous for k=4,5, float for 6..8
        import math
        from l2_overlap_chain import _durand_kerner
        bound = lambda k: (1.1 / math.sqrt(S)) ** k  # noqa: E731
        Q = {k: Q_of(k) for k in range(3, 9)}
        for k in range(4, 9):
            Rk, rem = SL.exact_divide(Q[k], Q[k - 1])
            self.assertFalse(any(rem), f"Q{k-1} does not divide Q{k}")
            if len(Rk) - 1 == 2:
                tm, _, _ = SL.rig_quad_top(Rk)
            else:
                roots = _durand_kerner(list(reversed(Rk)))
                tm = abs(max(roots, key=abs))
            self.assertLessEqual(tm, bound(k) * (1 + 1e-9),
                                 f"k={k}: rho_k={tm:.6e} exceeds (1.1/sqrt s)^k")


if __name__ == "__main__":
    unittest.main()