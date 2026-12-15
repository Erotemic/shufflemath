"""H1 regression tests for the integer-mass exact oracle internals."""
import io
import os
import random
import sys
import unittest
from contextlib import redirect_stderr
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle import oracle as O
from experiments.human_shuffle import tv as TV
from experiments.human_shuffle.profile import (load_profile, synthetic_profile)

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def reference_profile():
    return load_profile(os.path.join(
        REPO, "examples", "profiles", "reference_constant_time.json"))


class TestIntegerMachinery(unittest.TestCase):
    def test_noise_counts_match_forward_noise(self):
        for s in range(2, 8):
            counts = O.noise_counts(s)
            self.assertEqual(sum(v for _, v in counts), 1 << s)
            ref = TV.forward_noise(s)
            self.assertEqual(len(counts), len(ref))
            for (p1, v1), (p2, w2) in zip(counts, ref):
                self.assertEqual(p1, p2)
                self.assertEqual(F(v1, 1 << s), w2)

    def test_tv_deviation_matches_fraction_tv(self):
        # Random dyadic laws: integer deviation formula == tv.tv().
        rng = random.Random(20261215)
        for n in (3, 4, 5):
            M = 6 if n == 3 else (24 if n == 4 else 120)
            for _ in range(50):
                bits = rng.randrange(0, 8)
                D = 1 << bits
                ks = [rng.randrange(0, max(2, D // M + 4))
                      for _ in range(min(D, M))]
                # normalize to sum D by dumping the remainder on the first
                ks[0] += D - sum(ks)
                if ks[0] < 0:
                    continue
                perms = rng.sample(range(M), len(ks))
                entries = tuple(sorted(
                    ((p,), k) for p, k in zip(perms, ks) if k > 0))
                law = {p: F(k, D) for p, k in entries}
                if sum(law.values()) != 1:
                    continue
                dev = O._tv_deviation(entries, bits, M)
                self.assertEqual(F(dev, 2 * D * M), TV.tv(law, n))

    def test_canonicalization_merges_equal_distributions(self):
        # (2 bits, masses 4,4) and (1 bit... same distribution 1/2,1/2 must
        # canonicalize to one key regardless of the bit count they arrive
        # with.
        a = O._canonical(((0, 4), (1, 4)), 3)
        b = O._canonical(((0, 2), (1, 2)), 2)
        c = O._canonical(((0, 1), (1, 1)), 1)
        self.assertEqual(a, b)
        self.assertEqual(b, c)
        self.assertEqual(a, (1, ((0, 1), (1, 1))))

    def test_riffle_step_matches_fraction_step(self):
        # One integer GSR pass == tv.riffle_step on the same law.
        for n in (3, 4, 5):
            law = TV.point_mass(tuple(range(n)))
            ilaw: O.IntLaw = (0, ((tuple(range(n)), 1),))
            for _ in range(3):
                law = TV.riffle_step(law, 0, n)
                ilaw = O._riffle_step(ilaw[1], ilaw[0], 0, n)
                frac = {p: F(k, 1 << ilaw[0]) for p, k in ilaw[1]}
                self.assertEqual(frac, law)


class TestPruneAdmissibility(unittest.TestCase):
    """prune=True must never change the answer vs the unpruned search."""

    def _controls(self):
        prof = reference_profile()
        fast = synthetic_profile("ctl-fast", 3, {
            "riffle": "max(1,s-1)", "cut": "1", "stack": "1",
            "move_chunk": "1"})
        slow = synthetic_profile("ctl-slow", 3, {
            "riffle": "9*s-17", "cut": "1", "stack": "1",
            "move_chunk": "1"})
        return [
            (prof, 4, F(1, 100), dict(allow_swap=True, limit=F(21))),
            (prof, 4, F(1, 100), dict(allow_swap=True, limit=F(30))),
            (prof, 5, F(2, 3), dict(allow_swap=True, limit=F(6))),
            (prof, 3, F(1, 1000), dict(allow_swap=True, limit=F(27))),
            (fast, 3, F(2, 3), dict(allow_swap=True, limit=F(10))),
            (fast, 3, F(1, 3) - F(1, 100), dict(allow_swap=True,
                                                 limit=F(10))),
            (slow, 3, F(2, 3), dict(allow_swap=True, limit=F(10))),
            (slow, 3, F(2, 3), dict(allow_swap=True, limit=F(2))),
            (prof, 6, F(1, 100), dict(allow_swap=True, limit=F(6))),
        ]

    def test_pruned_and_unpruned_agree(self):
        for prof, n, eps, kw in self._controls():
            a = O.exact_min_time(prof, n, eps, **kw)
            b = O.exact_min_time(prof, n, eps, prune=False, **kw)
            if a is None:
                self.assertIsNone(b, f"n={n} eps={eps} limit={kw['limit']}")
                continue
            self.assertIsNotNone(b, f"n={n} eps={eps} limit={kw['limit']}")
            self.assertEqual(a[0], b[0], f"n={n} eps={eps}")
            self.assertEqual(a[2], b[2], f"n={n} eps={eps}")

    def test_bit_prune_kills_impossible_horizon_fast(self):
        # N=6, eps=1/100 needs >= 14 fair bits (dyadic granularity), i.e.
        # >= 3 passes = 9s; a 6s horizon is impossible from the start.
        prof = reference_profile()
        res = O.exact_min_time(prof, 6, F(1, 100), allow_swap=True,
                               limit=F(6))
        self.assertIsNone(res)
        # The unpruned search on the same horizon also returns None (small
        # enough to verify the prune is not over-aggressive here).
        res0 = O.exact_min_time(prof, 6, F(1, 100), allow_swap=True,
                                limit=F(6), prune=False)
        self.assertIsNone(res0)

    def test_support_prune_matches_unpruned(self):
        # A horizon where the support bound is the binding one: N=4,
        # eps=1/100, cheap horizon below the 21s optimum.
        prof = reference_profile()
        for lim in (F(9), F(12), F(15)):
            a = O.exact_min_time(prof, 4, F(1, 100), allow_swap=True,
                                 limit=lim)
            b = O.exact_min_time(prof, 4, F(1, 100), allow_swap=True,
                                 limit=lim, prune=False)
            self.assertEqual(a, b, f"limit={lim}")


class TestProgressReporting(unittest.TestCase):
    def test_progress_writes_stderr_and_result_unchanged(self):
        prof = reference_profile()
        err = io.StringIO()
        with redirect_stderr(err):
            res = O.exact_min_time(prof, 4, F(1, 100), allow_swap=True,
                                   limit=F(21), progress=0.0)
        self.assertIsNotNone(res)
        self.assertEqual(res[0], F(21))
        self.assertIn("[oracle", err.getvalue())
        self.assertIn("pops=", err.getvalue())


if __name__ == "__main__":
    unittest.main()