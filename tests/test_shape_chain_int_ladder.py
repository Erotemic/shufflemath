"""Tests for the INTEGER ladder + removal-kernel mechanism
(dev/human_shuffle_planner/shape_chain_int_ladder.py).

Pins the two exact structural results:
  (A) int_char_poly (integer fraction-free Faddeev-LeVerrier) agrees with the
      Fraction F-L on cheap degrees -- the k>=9 wall-breaker;
  (B) the combinatorial random-card-REMOVAL kernel P_k satisfies the
      intertwining identity  M_k P_k = P_k M_{k-1}  exactly over Q, with
      P_k injective (rank p(k-1)), at the headline table and a second table.

Run: python3 -m unittest discover -s tests
"""
import sys
import os
from fractions import Fraction as F

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PLANNER = os.path.join(REPO, "dev", "human_shuffle_planner")
for p in (PLANNER, REPO):
    if p not in sys.path:
        sys.path.insert(0, p)

import unittest  # noqa: E402
from l2_overlap_chain import membership_chain_shapes, _char_poly  # noqa: E402
from experiments.human_shuffle import routing as RT  # noqa: E402
import shape_chain_int_ladder as SIL  # noqa: E402

SIZES = tuple([50] * 10)
TABLE = RT.balanced_overlap(SIZES)
SIZES2 = tuple([50] * 5)
TABLE2 = RT.balanced_overlap(SIZES2)

_MAT = {}


def mat_of(k, sizes=SIZES, table=TABLE):
    key = (sizes, k)
    if key not in _MAT:
        _MAT[key] = SIL.shapes_cached(sizes, table, k)
    return _MAT[key]


class TestIntCharPoly(unittest.TestCase):
    """(A) integer fraction-free F-L == Fraction F-L on cheap degrees."""

    def test_matches_fraction_fl_k4(self):
        _, mat = mat_of(4)
        self.assertEqual(SIL.int_char_poly(mat), _char_poly(mat))

    def test_matches_fraction_fl_k5(self):
        _, mat = mat_of(5)
        self.assertEqual(SIL.int_char_poly(mat), _char_poly(mat))

    def test_matches_fraction_fl_k6(self):
        _, mat = mat_of(6)
        self.assertEqual(SIL.int_char_poly(mat), _char_poly(mat))

    def test_row_sums_and_monic(self):
        # sanity: monic, and chi(1) = 0 (stochastic => eigenvalue 1)
        _, mat = mat_of(5)
        chi = SIL.int_char_poly(mat)
        self.assertEqual(chi[0], 1)
        x = F(1)
        acc = F(0)
        for c in chi:
            acc = acc * x + c
        self.assertEqual(acc, 0)


class TestRemovalKernel(unittest.TestCase):
    """(B) M_k P_k = P_k M_{k-1} exactly; P_k row-stochastic + injective."""

    def _check(self, k, sizes, table):
        sh_k, m_k = mat_of(k, sizes, table)
        sh_km1, m_km1 = mat_of(k - 1, sizes, table)
        P = SIL.removal_kernel(sh_k, sh_km1, k)
        # row-stochastic by construction (asserted inside); check support:
        for i, lam in enumerate(sh_k):
            for j, mu in enumerate(sh_km1):
                if P[i][j]:
                    # mu must be a one-card-removal of lam
                    self.assertEqual(sum(mu), k - 1)
        self.assertEqual(SIL.mat_mul(m_k, P), SIL.mat_mul(P, m_km1),
                         f"intertwining fails at k={k}")
        rk = SIL.mat_rank(P)
        self.assertEqual(rk, len(sh_km1),
                         f"P_k not injective at k={k}")

    def test_headline_k4(self):
        self._check(4, SIZES, TABLE)

    def test_headline_k5(self):
        self._check(5, SIZES, TABLE)

    def test_headline_k6(self):
        self._check(6, SIZES, TABLE)

    def test_headline_k7(self):
        self._check(7, SIZES, TABLE)

    def test_alt_table_p5_k4(self):
        self._check(4, SIZES2, TABLE2)

    def test_alt_table_p5_k5(self):
        self._check(5, SIZES2, TABLE2)

    def test_removal_kernel_is_card_removal(self):
        # P(lambda -> mu) = (#cards whose removal gives mu)/k, explicitly
        sh_k, _ = mat_of(5)
        sh_km1, _ = mat_of(4)
        P = SIL.removal_kernel(sh_k, sh_km1, 5)
        for i, lam in enumerate(sh_k):
            expect = {}
            for a in range(len(lam)):
                parts = [x for idx, x in enumerate(lam) if idx != a]
                if lam[a] - 1 >= 1:
                    parts.append(lam[a] - 1)
                red = tuple(sorted(parts, reverse=True))
                expect[red] = expect.get(red, F(0)) + F(lam[a], 5)
            for j, mu in enumerate(sh_km1):
                self.assertEqual(P[i][j], expect.get(mu, F(0)))


if __name__ == "__main__":
    unittest.main()