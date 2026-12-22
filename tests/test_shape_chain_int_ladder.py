"""Tests for the INTEGER ladder + removal-kernel mechanism
(dev/human_shuffle_planner/shape_chain_int_ladder.py).

Pins the two exact structural results:
  (A) int_char_poly (integer fraction-free Faddeev-LeVerrier) agrees with the
      Fraction F-L on cheap degrees -- the k>=9 wall-breaker;
  (B) the combinatorial random-card-REMOVAL kernel P_k satisfies the
      intertwining identity  M_k P_k = P_k M_{k-1}  exactly over Q, with
      P_k injective (rank p(k-1)), at the headline table and a second table;
  (C) the table-independent pure-combinatorial rank rank P_k = p(k-1) over
      ALL partitions for k=2..13 -- the injectivity leg of the ladder
      theorem, PROVED 2026-12-22:
      docs/planning/proof-strategies/2026-12-22-removal-kernel-full-rank.md.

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


class TestDominanceClaim(unittest.TestCase):
    """Leg 2 (injectivity) combinatorial crux: for lambda = mu* + a ROW-1 box,
    every one-box removal mu' = lambda - e_a (a >= 2) satisfies mu' dominates
    mu* strictly in Young dominance.  PROVED 2026-12-22 (full proof in
    docs/planning/proof-strategies/2026-12-22-removal-kernel-full-rank.md):
    S_1(mu') = S_1(mu*) + 1 and S_j(mu') >= S_j(mu*) for j >= 2, because the
    row-1 surplus offsets the -1 from row a in every partial sum.  Verified
    for ALL partitions up to n=14 (2040 (mu*, a) pairs); the original n=10 /
    399-pair pin is kept below.  Pure partition arithmetic -- no matrices."""

    @staticmethod
    def _partitions(n):
        def rec(rem, mx, acc):
            if rem == 0:
                yield tuple(acc)
                return
            for part in range(min(rem, mx), 0, -1):
                yield from rec(rem - part, part, acc + [part])
        yield from rec(n, n, [])

    @staticmethod
    def _dominates(a, b):
        """Sorted dominance partial sums: S_j(a) >= S_j(b) for all j."""
        for j in range(1, max(len(a), len(b)) + 1):
            if sum(a[:j]) < sum(b[:j]):
                return False
        return True

    def test_dominance_holds_all_partitions_upto_10(self):
        checked = 0
        for n in range(1, 11):
            for mu in self._partitions(n):
                lam = (mu[0] + 1,) + mu[1:]  # row-1 box added
                for a in range(1, len(mu)):  # removal from row a >= 2
                    parts = [lam[i] for i in range(len(lam)) if i != a]
                    if lam[a] - 1 >= 1:
                        parts.append(lam[a] - 1)
                    mu_prime = tuple(sorted(parts, reverse=True))
                    self.assertTrue(
                        self._dominates(mu_prime, mu),
                        f"mu'={mu_prime} does not dominate mu*={mu}")
                    self.assertNotEqual(mu_prime, mu,
                                        f"mu'={mu_prime} equals mu*={mu}")
                    checked += 1
        self.assertEqual(checked, 399)  # pins the verified scope

    def test_dominance_strictly_greater_consequence(self):
        # The claim gives mu' > mu* STRICTLY, which is what forces x[mu'] = 0
        # under dominance-maximality of mu* in supp(x) for Ux = 0.  Pin the
        # strictness on a representative family (equal-row runs):
        for mu in [(2, 2), (3, 3, 3), (2, 2, 2, 2), (1, 1), (4, 1, 1),
                   (3, 2, 2), (2, 2, 1, 1)]:
            lam = (mu[0] + 1,) + mu[1:]
            for a in range(1, len(mu)):
                parts = [lam[i] for i in range(len(lam)) if i != a]
                if lam[a] - 1 >= 1:
                    parts.append(lam[a] - 1)
                mu_prime = tuple(sorted(parts, reverse=True))
                # strict: some partial sum is strictly larger
                strict = any(sum(mu_prime[:j]) > sum(mu[:j])
                             for j in range(1, max(len(mu_prime), len(mu)) + 1))
                self.assertTrue(strict, f"not strict: {mu} -> {mu_prime}")

    def test_dominance_holds_all_partitions_upto_14(self):
        # Extended scope pinning the 2026-12-22 proof's verification: every
        # (mu*, a) pair for all partitions up to n=14 (2040 pairs), with the
        # strengthened partial-sum statements the proof uses:
        # S_1(mu') = S_1(mu*) + 1 (strict at j=1) and S_j(mu') >= S_j(mu*).
        checked = 0
        for n in range(1, 15):
            for mu in self._partitions(n):
                lam = (mu[0] + 1,) + mu[1:]  # row-1 box added
                for a in range(1, len(mu)):  # removal from row a >= 2
                    parts = [lam[i] for i in range(len(lam)) if i != a]
                    if lam[a] - 1 >= 1:
                        parts.append(lam[a] - 1)
                    mu_prime = tuple(sorted(parts, reverse=True))
                    self.assertTrue(
                        self._dominates(mu_prime, mu),
                        f"mu'={mu_prime} does not dominate mu*={mu}")
                    self.assertNotEqual(mu_prime, mu)
                    self.assertEqual(sum(mu_prime[:1]), sum(mu[:1]) + 1)
                    for j in range(1, max(len(mu_prime), len(mu)) + 1):
                        self.assertGreaterEqual(sum(mu_prime[:j]),
                                                sum(mu[:j]))
                    checked += 1
        self.assertEqual(checked, 2040)  # pins the verified scope


class TestPureRankAllPartitions(unittest.TestCase):
    """Table-independent rank P_k = p(k-1) over ALL partitions of k and k-1.

    The rank claim was previously pinned only through the table-dependent
    kernel at k=4..7.  Here the production removal_kernel is fed the complete
    partition sets, so nothing depends on the overlap table: rank P_k =
    p(k-1) for k=2..13, matching the PROVED theorem
    (docs/planning/proof-strategies/2026-12-22-removal-kernel-full-rank.md).
    """

    def test_pure_rank_k2_to_13(self):
        parts = TestDominanceClaim._partitions
        for k in range(2, 14):
            sh_k = sorted(parts(k))
            sh_km1 = sorted(parts(k - 1))
            P = SIL.removal_kernel(sh_k, sh_km1, k)
            self.assertEqual(SIL.mat_rank(P), len(sh_km1),
                             f"pure rank fails at k={k}")

    def test_row1_box_support_strict_dominance(self):
        # The maximality-argument ingredient, per (k, mu): the row-1-box shape
        # lam = mu + e_1 has mu in its removal support, and every OTHER
        # support shape strictly dominates mu -- so a dominance-maximal
        # support element of a hypothetical kernel vector isolates its own
        # coefficient and forces it to vanish.
        parts = TestDominanceClaim._partitions
        dom = TestDominanceClaim._dominates
        for k in range(2, 11):
            sh_k = set(parts(k))
            for mu in parts(k - 1):
                lam = (mu[0] + 1,) + mu[1:]
                self.assertIn(lam, sh_k)
                supp = set()
                for a in range(len(lam)):
                    p = [x for i, x in enumerate(lam) if i != a]
                    if lam[a] - 1 >= 1:
                        p.append(lam[a] - 1)
                    supp.add(tuple(sorted(p, reverse=True)))
                self.assertIn(mu, supp)
                for mp in supp:
                    if mp != mu:
                        self.assertTrue(dom(mp, mu), f"{lam} -> {mp} vs {mu}")
                        self.assertLess(sum(mu[:1]), sum(mp[:1]))


class TestRigorousRoots(unittest.TestCase):
    """Exact-rational root certification (dev/human_shuffle_planner/
    rigorous_roots.py + certify_r_ladder.py).  Pins:
      (A) the toolkit self-tests (incl. the 14-clustered-roots R_11 regime
          and the non-vacuous refusal at a wrong disk center);
      (B) the certified rho_k intervals for k=5..11 from the persisted exact
          ladder data contain the high-precision midpoints recorded in the
          2026-12-21 ledger entry, and are tight (relative width < 1e-9).
    This is the regression face of the float-DK refutation: rho_10 =
    1.1073923798e-8 (DK said 2.58e-8, off 2.33x) and rho_11 =
    9.0961875995e-10 (DK said 3.25e-7, off 357x)."""

    # midpoints of the certified intervals (2026-12-21 rigorous run)
    MID = {
        4: 4.10359405178523e-04,
        5: 1.84216972271161e-05,
        6: 1.0780655440121101e-05,
        7: 6.163218611547435e-07,
        8: 3.25233431889534e-07,
        9: 2.2664894485932344e-08,
        10: 1.1073923798357177e-08,
        11: 9.096187599464347e-10,
    }

    def test_toolkit_self_tests(self):
        import io
        import contextlib
        import rigorous_roots as rr
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rr.self_test()
        self.assertIn("ALL SELF TESTS PASS", buf.getvalue())

    def test_certified_intervals_k5_k11(self):
        import io
        import contextlib
        import certify_r_ladder as CRL
        polys = CRL.load_poly_file("ladder_polys_k5_k8.py")
        polys.update(CRL.load_poly_file("ladder_polys_k9_k11.py"))
        for k, mid in self.MID.items():
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                lo, hi = CRL.certify_k(k, polys[f"R{k}"])
            lo_f, hi_f = float(lo), float(hi)
            # the pinned midpoint must lie (with 1e-9 relative slack) inside
            # the certified interval -- robust to isolation-width changes
            self.assertLessEqual(lo_f, mid * (1 + 1e-9),
                                 f"rho_{k}: certified lo {lo_f:.6e} above midpoint")
            self.assertGreater(hi_f, mid * (1 - 1e-9),
                               f"rho_{k}: certified hi {hi_f:.6e} below midpoint")
            # tightness: relative width < 1e-9 (current: ~9e-13)
            self.assertLess((hi_f - lo_f) / mid, 1e-9,
                            f"rho_{k}: interval not tight")

    def test_fast_path_k10_k12(self):
        """The FAST certification path (Sturm-count bisection, certify_k_fast)
        must reproduce the full-isolation enclosures.  k=10 is the cheap
        all-real check; k=12 is the complexity-wall case (~38 s fast vs
        ~590 s full isolation) and pins rho_12 = 4.20023262280911e-10
        (midpoint of the 2026-12-21 certified interval) with c_12 = 1.169745.
        Note R_9's max-modulus root is NEGATIVE (-2.2665e-8) while its top
        positive root is only 4.43e-9 -- the two-sided bisection handles it;
        here we pin the k=10/k=12 enclosures directly."""
        import io
        import contextlib
        import certify_r_ladder as CRL
        polys = CRL.load_poly_file("ladder_polys_k9_k11.py")
        polys.update(CRL.load_poly_file("ladder_polys_k12.py"))
        mids = {
            10: 1.1073923798357177e-08,        # from the k5_k8/k9_k11 run
            12: 4.20023262280911e-10,          # midpoint of certified interval
        }
        for k, mid in mids.items():
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                lo, hi = CRL.certify_k_fast(k, polys[f"R{k}"])
            lo_f, hi_f = float(lo), float(hi)
            self.assertLessEqual(lo_f, mid * (1 + 1e-9),
                                 f"rho_{k} fast: lo {lo_f:.6e} above midpoint")
            self.assertGreater(hi_f, mid * (1 - 1e-9),
                               f"rho_{k} fast: hi {hi_f:.6e} below midpoint")
            # the fast enclosure must be as tight as the full isolation
            self.assertLess((hi_f - lo_f) / mid, 1e-9,
                            f"rho_{k} fast: interval not tight")


if __name__ == "__main__":
    unittest.main()