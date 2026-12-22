"""A2 increment-4 step-2 guards: EXACT spectra of labeled degree-k chains.

Every claim here is exact rational arithmetic verified by zero-remainder
polynomial division -- no float root-finding.  The spectra were discovered
with Durand-Kerner candidate generation, but every root checked here is
independently proved by exact division (``labeled_spectrum.
labeled_chain_rational_roots``) or by an explicit strip assertion.

All checks run against the NONZERO char poly from the rank trick
(``labeled_spectrum.labeled_chain_nonzero_charpoly``: spec(M) \\ {0} =
spec(M | im(M)), exact RREF + Gram coordinates, seconds instead of the
Faddeev-LeVerrier blowup).  Since lam2 != 0, lam2-multiplicities and the
stationary factor are unchanged by dropping zeros; zero multiplicity is
p^k - rank.

Pinned facts (full ledger in ``dev/human_shuffle_planner/
labeled_spectrum.py``):

* k=2: chi = (x-1)(x-lam2) x^{p^2-2}, rank 2.
* k=3: chi = (x-1)(x-lam2)^3 (x-r3) x^{p^3-5} for p >= 3, and
  (x-1)(x-lam2)^3 x^{p^3-4} for p = 2, with
  r3 = 2(p-2)(s-m)/(p s (s-1)(s-2))  [the p=2 vanishing included].
* k=4: (3,6) rank 14, spectrum {1, (-2/15)x6, (1/45)x4, (1/25)x1,
  (2/225)x2, 0x67}; (3,12) C(4,3) block = (x-2/495)^4 (r3 formula again);
  (2,8) rank 8, {1, (-1/14)x6, (9/490)x1, 0x8}.
* k=5: (3,6) rank 41, nonzero spectrum {(-2/15)x10, (1/45)x10, (2/225)x10,
  (1/25)x5, (-1/225)x4, (-2/75)x1}; (8,8) rank 16, {(-1/14)x10, (9/490)x5}.
* k=6: (3,6) and (3,12) both rank 122; rate dominance CERTIFIED by exact
  Sturm (no root enumeration): after stripping (x-1) and the law factors
  {lam2^15, r3^20, (lam2^2/2)^30, (-lam2^2/(s-2))^24} the deg-32
  leftover's squarefree core splits over R with 0 distinct real roots
  outside [-|lam2|,|lam2|] (TestSturmRateDominance, from saved char polys).
* Multiplicity laws C(k,2) for lam2 and C(k,3) for r3 hold at k=3,4,5.
* Rate dominance: every non-lam2 rate is strictly smaller in modulus than
  |lam2| in every pinned instance (exact comparison).
* Rank sequences: p=2 gives 2^{k-1}; p=3 gives (3^{k-1}+1)/2, k=2..5.

Run: ``python3 -m unittest discover -s tests`` (pytest not installed).
"""
from __future__ import annotations

import os
import runpy
import sys
import unittest
from fractions import Fraction
from math import comb

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
sys.path.insert(0, os.path.join(REPO, "dev", "human_shuffle_planner"))

import l2_overlap_chain as L  # noqa: E402
import labeled_spectrum as LS  # noqa: E402
from experiments.human_shuffle import routing as RT  # noqa: E402


def strip(cp, r, mult):
    """Exact strip of (x - r)^mult; raises if it does not divide."""
    q, rem = L._divpoly_exact(cp, L._poly_pow_x_minus_r(r, mult))
    if any(x != 0 for x in rem):
        raise AssertionError(f"(x - {r})^{mult} does not divide")
    return q


def lam2_of(sizes):
    p, s = len(sizes), sizes[0]
    return Fraction(-(s - s // p), s * (s - 1))


def r3_of(sizes):
    p, s = len(sizes), sizes[0]
    m = s // p
    return Fraction(2 * (p - 2) * (s - m), p * s * (s - 1) * (s - 2))


_NZ_CACHE = {}
_SPEC_CACHE = {}


def nz_poly(sizes, k):
    """(nonzero char poly, rank) of the labeled k-chain, exact (cached: the
    k=5, 243-state instance costs ~20 s and several tests share it)."""
    key = (sizes, k)
    if key not in _NZ_CACHE:
        _NZ_CACHE[key] = LS.labeled_chain_nonzero_charpoly(
            sizes, RT.balanced_overlap(sizes), k)
    return _NZ_CACHE[key]


def spec_of(sizes, k):
    """Full exact spectrum report (raises if it does not split over Q)."""
    key = (sizes, k)
    if key not in _SPEC_CACHE:
        _SPEC_CACHE[key] = LS.labeled_spectrum_exact(
            sizes, RT.balanced_overlap(sizes), k,
            precomputed=nz_poly(sizes, k))
    return _SPEC_CACHE[key]


class TestK2Spectrum(unittest.TestCase):
    def test_full_factorization(self):
        sizes = (6, 6, 6)
        cp, r = nz_poly(sizes, 2)
        self.assertEqual(r, 2)
        q = strip(cp, Fraction(1), 1)
        q = strip(q, lam2_of(sizes), 1)
        self.assertEqual(q, [Fraction(1)])
        rep = spec_of(sizes, 2)
        self.assertEqual(rep["spectrum"], {"1": 1, "-2/15": 1})
        self.assertEqual(rep["zeros"], 9 - 2)


class TestK3Spectrum(unittest.TestCase):
    CASES = [(4, 4), (6, 6), (8, 8), (3, 3, 3), (6, 6, 6),
             (4, 4, 4, 4), (5, 5, 5, 5, 5)]

    def test_c2_multiplicity_and_r3_formula(self):
        for sizes in self.CASES:
            with self.subTest(sizes=sizes):
                p = len(sizes)
                cp, r = nz_poly(sizes, 3)
                lam2 = lam2_of(sizes)
                # stationary simple; C(3,2) = 3 exactly
                q = strip(cp, Fraction(1), 1)
                q = strip(q, lam2, 3)
                _, rem4 = L._divpoly_exact(
                    cp, L._poly_pow_x_minus_r(lam2, 4))
                self.assertTrue(any(x != 0 for x in rem4), sizes)
                r3 = r3_of(sizes)
                if r3 == 0:                    # p = 2: slot absorbed in 0
                    self.assertEqual(q, [Fraction(1)], sizes)
                    self.assertEqual(r, 4, sizes)
                else:
                    self.assertEqual(q, [Fraction(1), -r3], sizes)
                    self.assertEqual(r, 5, sizes)
                self.assertEqual(r + (p ** 3 - r), p ** 3)

    def test_r3_rate_dominance(self):
        for sizes in self.CASES:
            with self.subTest(sizes=sizes):
                r3 = r3_of(sizes)
                self.assertLess(abs(r3), abs(lam2_of(sizes)), sizes)

    def test_r3_formula_spot_values(self):
        # the formula's verified values, independent of the strip machinery
        self.assertEqual(r3_of((3, 3, 3)), Fraction(2, 9))
        self.assertEqual(r3_of((6, 6, 6)), Fraction(1, 45))
        self.assertEqual(r3_of((9, 9, 9)), Fraction(1, 126))
        self.assertEqual(r3_of((12, 12, 12)), Fraction(2, 495))
        self.assertEqual(r3_of((4, 4, 4, 4)), Fraction(1, 8))
        self.assertEqual(r3_of((8, 8, 8, 8)), Fraction(1, 56))
        self.assertEqual(r3_of((5, 5, 5, 5, 5)), Fraction(2, 25))
        self.assertEqual(r3_of((4, 4)), Fraction(0))


class TestK4Spectrum(unittest.TestCase):
    def test_p2_s8_full(self):
        sizes = (8, 8)
        rep = spec_of(sizes, 4)
        self.assertEqual(rep["rank"], 8)
        self.assertEqual(rep["spectrum"],
                         {"1": 1, "-1/14": 6, "9/490": 1})
        self.assertEqual(rep["zeros"], 16 - 8)

    def test_p3_s6_full(self):
        rep = spec_of((6, 6, 6), 4)
        self.assertEqual(rep["rank"], 14)
        self.assertEqual(rep["spectrum"], {
            "1": 1, "-2/15": 6, "1/45": 4, "1/25": 1, "2/225": 2})
        self.assertEqual(rep["zeros"], 81 - 14)

    def test_p3_s12_r3_block(self):
        # C(4,3) block rate = r3 formula at s=12: 2/495; extras 14/1815,
        # 2/1089 = lam2^2/2; rank 14 again.
        sizes = (12, 12, 12)
        cp, r = nz_poly(sizes, 4)
        self.assertEqual(r, 14)
        lam2 = lam2_of(sizes)
        q = strip(cp, Fraction(1), 1)
        q = strip(q, lam2, 6)
        q = strip(q, Fraction(2, 495), 4)     # r3(3,12) = 2/495
        q = strip(q, Fraction(14, 1815), 1)
        q = strip(q, Fraction(2, 1089), 2)   # = lam2^2 / 2
        self.assertEqual(q, [Fraction(1)])
        self.assertLess(abs(Fraction(14, 1815)), abs(lam2))


class TestK5Spectrum(unittest.TestCase):
    def test_p2_s8_full(self):
        rep = spec_of((8, 8), 5)
        self.assertEqual(rep["rank"], 16)
        self.assertEqual(rep["spectrum"], {"1": 1, "-1/14": 10, "9/490": 5})
        self.assertEqual(rep["zeros"], 32 - 16)

    def test_p3_s6_full(self):
        rep = spec_of((6, 6, 6), 5)
        self.assertEqual(rep["rank"], 41)
        self.assertEqual(rep["spectrum"], {
            "1": 1, "-2/15": 10, "1/45": 10, "2/225": 10,
            "1/25": 5, "-1/225": 4, "-2/75": 1})
        self.assertEqual(rep["zeros"], 243 - 41)


class TestK6Spectrum(unittest.TestCase):
    """k=6 extension (increment 4 step 4): rank sequence, C(k,2) law, and
    rate dominance all extend to degree 6 at the p=2 instance.  Exact
    spectrum of the (2,8) labeled 6-chain: rank 32 = 2^5, lam2 = -1/14 with
    multiplicity 15 = C(6,2), extras 9/490 x15 (the p=2 extra eigenvalue,
    numerically equal to the headline gamma = |lam2(10,50,m=5)| = 45/2450 --
    coincidence of two different formulas) and a NEW extra -1/98 x1.  Every
    non-stationary rate is strictly below |lam2| = 1/14 (rate dominance)."""

    def test_p2_s8_full(self):
        rep = spec_of((8, 8), 6)
        self.assertEqual(rep["rank"], 32)
        self.assertEqual(rep["spectrum"], {"1": 1, "-1/14": 15,
                                           "9/490": 15, "-1/98": 1})
        self.assertEqual(rep["zeros"], 64 - 32)


class TestStructuralLaws(unittest.TestCase):
    def test_c_k_2_multiplicity_law(self):
        # exact multiplicity of lam2 is C(k,2): divides at C(k,2), not above
        for k in (2, 3, 4, 5):
            sizes = (6, 6) if k == 5 else (6, 6, 6)  # keep k=5 cheap (p=2)
            cp, _ = nz_poly(sizes, k)
            lam2 = lam2_of(sizes)
            _, rem = L._divpoly_exact(
                cp, L._poly_pow_x_minus_r(lam2, comb(k, 2)))
            self.assertTrue(all(x == 0 for x in rem), (k, sizes))
            _, rem2 = L._divpoly_exact(
                cp, L._poly_pow_x_minus_r(lam2, comb(k, 2) + 1))
            self.assertTrue(any(x != 0 for x in rem2), (k, sizes))
        # k=6 at the cheap p=2 instance: multiplicity C(6,2) = 15 exactly
        cp, _ = nz_poly((8, 8), 6)
        lam2 = lam2_of((8, 8))
        _, rem = L._divpoly_exact(
            cp, L._poly_pow_x_minus_r(lam2, comb(6, 2)))
        self.assertTrue(all(x == 0 for x in rem), (6, (8, 8)))
        _, rem2 = L._divpoly_exact(
            cp, L._poly_pow_x_minus_r(lam2, comb(6, 2) + 1))
        self.assertTrue(any(x != 0 for x in rem2), (6, (8, 8)))

    def test_rate_dominance_all_pinned(self):
        # every non-lam2 pinned rate is strictly below |lam2| (exact)
        pinned = {
            (6, 6, 6): {"1/45", "1/25", "2/225", "-1/225", "-2/75"},
            (8, 8): {"9/490", "-1/98"},
            (12, 12, 12): {"14/1815", "2/1089", "2/495"},
            (3, 3, 3): {"2/9"},
            (4, 4, 4, 4): {"1/8"},
            (5, 5, 5, 5, 5): {"2/25"},
            (9, 9, 9): {"1/126"},
        }
        for sizes, rates in pinned.items():
            lam2 = abs(lam2_of(sizes))
            for r in rates:
                self.assertLess(abs(Fraction(r)), lam2, (sizes, r))

    def test_rank_sequences(self):
        # p = 2: rank = 2^{k-1} (instances (8,8), fast: p^k = 2^k states);
        # p = 3: rank = (3^{k-1}+1)/2 (instance (6,6,6), p^k = 3^k states).
        # k=6 pinned for p=2 (rank 32); the p=3 k=6 rank (predicted 122) is
        # measured separately (increment 4 step 4 probe) -- too slow to pin
        # here (729-state RREF).
        for k in (2, 3, 4, 5):
            _, r2 = nz_poly((8, 8), k)
            self.assertEqual(r2, 2 ** (k - 1), ("p2", k))
            _, r3 = nz_poly((6, 6, 6), k)
            self.assertEqual(r3, (3 ** (k - 1) + 1) // 2, ("p3", k))
        _, r2_6 = nz_poly((8, 8), 6)
        self.assertEqual(r2_6, 32, ("p2", 6))


class TestNewCardSectorDecomposition(unittest.TestCase):
    """Projective-family inductive skeleton (research core, Route B).

    The forgetful map F_k: [p]^k -> [p]^{k-1} gives the EXACT intertwining
    M_k F_k* = F_k* M_{k-1} with F_k* a Hilbert isometry, so spec(M_{k-1})
    embeds in spec(M_k) and the new-card sector S_k = {f : E[f | tau_1..
    tau_{k-1}] = 0} splits off orthogonally:
    spec(M_k) = spec(M_{k-1}) disjoint-union spec(M_k|S_k).  Pinned here:
    the nonzero char poly divides exactly, the sector dimension equals the
    rank gap, and the sector carries lam2 with multiplicity EXACTLY k-1 --
    the pair modes f_{ak} = v_{ak} - beta involving card k
    (C(k,2) - C(k-1,2) = k-1).  The extras are rate-dominated (pinned in
    TestStructuralLaws.test_rate_dominance_all_pinned).  Extends the
    isotypic-decomposition note's (3,6) k=4,5 sector checks; the (2,6) k=5
    instance is new (not pinned elsewhere)."""

    CASES = [((8, 8), 4), ((6, 6, 6), 3), ((6, 6), 5), ((8, 8), 5)]

    def test_projective_divisibility_and_sector_lam2(self):
        for sizes, k in self.CASES:
            with self.subTest(sizes=sizes, k=k):
                cp_k, r_k = nz_poly(sizes, k)
                cp_km1, r_km1 = nz_poly(sizes, k - 1)
                lam2 = lam2_of(sizes)
                # projective family: the (k-1)-chain spectrum embeds in the
                # k-chain spectrum, so the nonzero char poly divides exactly
                q, rem = L._divpoly_exact(cp_k, cp_km1)
                self.assertTrue(all(x == 0 for x in rem),
                                (sizes, k, "chi_{k-1} divides chi_k"))
                # sector dimension = rank gap
                self.assertEqual(len(q) - 1, r_k - r_km1,
                                 (sizes, k, "sector dim = rank gap"))
                # lam2 multiplicity in the sector is exactly k-1
                _, rem_k1 = L._divpoly_exact(
                    q, L._poly_pow_x_minus_r(lam2, k - 1))
                self.assertTrue(all(x == 0 for x in rem_k1),
                                (sizes, k, "sector lam2 mult >= k-1"))
                _, rem_k = L._divpoly_exact(
                    q, L._poly_pow_x_minus_r(lam2, k))
                self.assertTrue(any(x != 0 for x in rem_k),
                                (sizes, k, "sector lam2 mult < k"))


class TestSturmRateDominance(unittest.TestCase):
    """Exact Sturm certification of rate dominance at k=6 (2026-12-22).

    The deg-32 leftover after stripping the law factors defeats rational-
    root enumeration; Sturm's theorem counts distinct real roots in an
    interval with NO enumeration.  Pipeline (dev/human_shuffle_planner/
    sturm_rate_dom.py): saved nonzero char poly -> strip (x-1) and the
    four law factors {lam2^C(k,2), r3^C(k,3), (lam2^2/2)^30,
    (-lam2^2/(s-2))^24} to maximal multiplicity -> squarefree part sf via
    gcd(q,q') -> exact detailed balance (reversibility => M self-adjoint
    on l2(pi) => ALL eigenvalues real) -> Sturm count of sf outside
    [-|lam2|,|lam2|] == 0 => rate dominance for the full nonzero spectrum,
    leftover included.  Cross-check: sf splits over R, establishing
    realness independently of detailed balance.

    Both k=6 instances certify: (3,6) and (3,12), rank 122 each, identical
    law-factor structure.  These tests re-run the polynomial pipeline from
    the saved coefficients in data/labeled_chi_k6_p3s{6,12}.py (seconds;
    the 1912 s / 2979 s char-poly computations are NOT redone) and
    re-verify detailed balance from the chain itself -- new k=6 pins.
    """

    DATA_DIR = os.path.join(REPO, "dev", "human_shuffle_planner", "data")

    # name, sizes, expected lam2, expected r3, rank, leftover deg, sf deg,
    # distinct-real total, nonzero-pair count for detailed balance
    CASES = [
        ("p3s6", (6, 6, 6), Fraction(-2, 15), Fraction(1, 45),
         122, 32, 9, 8, 430920),
        ("p3s12", (12, 12, 12), Fraction(-2, 33), Fraction(2, 495),
         122, 32, 9, 8, 531000),
    ]

    def _check_poly(self, name, sizes, exp_lam2, exp_r3, rank,
                    leftover_deg, sf_deg, total_real):
        import sturm_rate_dom as SRD
        ns = runpy.run_path(
            os.path.join(self.DATA_DIR, f"labeled_chi_k6_{name}.py"),
            init_globals={"Fraction": Fraction})
        chi, r = ns["CHI"], ns["RANK"]
        self.assertEqual(r, rank)
        self.assertEqual(len(chi), rank + 1)  # monic nonzero char poly
        self.assertEqual(chi[0], Fraction(1))

        q = SRD.p_div(chi, [SRD.ONE, -SRD.ONE])
        self.assertEqual(len(q) - 1, rank - 1)

        lam2, r3 = lam2_of(sizes), r3_of(sizes)
        self.assertEqual((lam2, r3), (exp_lam2, exp_r3))
        ident = {}
        cur = q
        for nm, root in [("lam2", lam2), ("r3", r3),
                         ("half", lam2 ** 2 / 2),
                         ("neg", -lam2 ** 2 / (sizes[0] - 2))]:
            cur, mult = SRD.strip_max(cur, root)
            ident[nm] = mult
        self.assertEqual(ident, {"lam2": 15, "r3": 20, "half": 30, "neg": 24})
        self.assertEqual(len(cur) - 1, leftover_deg)

        g = SRD.p_gcd(q, SRD.p_deriv(q))
        sf = SRD.p_div(q, g)
        self.assertEqual(len(sf) - 1, sf_deg)
        self.assertEqual(len(g) - 1, rank - 1 - sf_deg)

        c = abs(lam2)  # -c == lam2 sits on the boundary and is a root
        self.assertFalse(SRD.p_eval(sf, c) == 0)
        self.assertTrue(SRD.p_eval(sf, -c) == 0)
        h = SRD.p_div(sf, [SRD.ONE, c])  # factor out the -c boundary root
        seqh = SRD.sturm_seq(h)
        t = SRD.V_minus_inf(seqh) - SRD.V_plus_inf(seqh)
        inside = SRD.V_at(seqh, -c) - SRD.V_at(seqh, c)
        self.assertEqual((t, inside), (total_real, total_real))
        self.assertEqual(t - inside, 0)        # OUTSIDE == 0
        self.assertEqual(t + 1, sf_deg)        # sf splits over R

    def test_sturm_rate_dominance_from_saved_polys(self):
        for (name, sizes, l2, r3, rank, left, sfdeg, tot, _np) in self.CASES:
            with self.subTest(instance=name):
                self._check_poly(name, sizes, l2, r3, rank, left, sfdeg, tot)

    def test_detailed_balance_k6(self):
        """New k=6 pins: exact entrywise pi M == (pi M)^T over every nonzero
        pair (430920 at (3,6), 531000 at (3,12); ~13 s each), plus
        stochastic rows and normalized stationary pi."""
        import sturm_rate_dom as SRD
        for (name, sizes, _l2, _r3, _rank, _left, _sf, _tot, npairs) \
                in self.CASES:
            with self.subTest(instance=name):
                table = RT.balanced_overlap(sizes)
                pis = SRD.stationary(sizes, 6)
                self.assertEqual(sum(pis), 1)
                ok, n_checked = SRD.check_detailed_balance(sizes, table, 6,
                                                           pis)
                self.assertTrue(ok)
                self.assertEqual(n_checked, npairs)


if __name__ == "__main__":
    unittest.main()