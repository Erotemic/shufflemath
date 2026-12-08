#!/usr/bin/env python3
"""Additive operator feedback, not a replacement for any immutable gate.

Run from the Shufflemath root. These deliberately small tests exercise actual
public APIs at 51574673c4a3. They are independent of the existing three packs.
"""
from fractions import Fraction as F
from pathlib import Path
import json
import subprocess
import sys
import unittest

ROOT = Path.cwd()
sys.path.insert(0, str(ROOT))


class ApiEdges(unittest.TestCase):
    def test_direct_first_mode_rejects_impossible_exchange(self):
        from experiments.spectral_first_mode import first_mode_factor
        for N, m, k in [(5, 4, 4), (5, 1, 2), (5, 4, -1), (4, 2, F(1, 2))]:
            with self.subTest(N=N, m=m, k=k):
                with self.assertRaises(ValueError):
                    first_mode_factor(N, m, k)
        self.assertEqual(first_mode_factor(5, 4, 1), F(-1, 4))
        self.assertEqual(first_mode_factor(8, 4, 2), F(0))
        # The zero-exchange identity is mathematically legitimate. Preserve
        # it if the direct API supports it; do not confuse with positive-k
        # ExchangeAdmissible in Lean.
        self.assertEqual(first_mode_factor(5, 4, 0), F(1))

    def test_round_count_is_discrete(self):
        from experiments.spectral_first_mode import worst_case_lower_bound
        for t in [F(1, 2), 0.5, -1]:
            with self.subTest(t=t):
                with self.assertRaises(ValueError):
                    worst_case_lower_bound(5, 4, 1, t)
        self.assertEqual(worst_case_lower_bound(5, 4, 1, 1), F(1, 5))
        self.assertIsInstance(worst_case_lower_bound(5, 4, 1, 2), F)

    def test_minimizing_k_tie_independent_of_input_order(self):
        from experiments.spectral_first_mode import minimizing_k
        # k=1 and k=2 tie at |lambda|=1/3. The documented rule is lower k.
        self.assertEqual(minimizing_k(6, 3, [1, 2]), (1, F(1, 3)))
        self.assertEqual(minimizing_k(6, 3, [2, 1]), (1, F(1, 3)))

    def test_sampled_exchange_discrete_domain(self):
        from experiments.robust_bounds import certificate_tv, certified_status
        for params in [(4, 2, F(1, 2), 1, 1), (4, 2, 1, F(1, 2), 1),
                       (4, 2, 1, 1, F(1, 2)), (4, 2, -1, 1, 1)]:
            with self.subTest(params=params):
                # Explicit domain error, not a deep TypeError or an accidental
                # continuous-exponent computation.
                with self.assertRaises(ValueError):
                    certificate_tv(*params)
                self.assertEqual(certified_status([params], F(1))[0], 'failure')
        self.assertEqual(certificate_tv(4, 2, 1, 0, 0), F(1))
        self.assertEqual(certificate_tv(2, 1, 1, 0, 0), F(1, 2))

    def test_cost_domain(self):
        from experiments.robust_bounds import protocol_cost
        for costs in [(F(-1), F(1), F(1)), (F(1), F(-1), F(1)), (F(1), F(1), F(-1))]:
            with self.subTest(costs=costs):
                with self.assertRaises(ValueError):
                    protocol_cost(4, 2, 1, 2, 2, *costs)
        self.assertEqual(protocol_cost(4, 2, 1, 2, 3, F(1, 2), F(2), F(3)), F(10))
        self.assertEqual(protocol_cost(4, 2, 1, 2, 3, F(0), F(0), F(0)), F(0))

    def test_exact_tolerance_in_json(self):
        # Keep legacy approximate epsilon for existing users; add an exact
        # field, or equivalent lossless representation. Prefer a string so
        # JSON consumers do not silently round large numerators/denominators.
        for raw in ['1/3', '0.000123456789012345678901']:
            with self.subTest(raw=raw):
                p = subprocess.run([sys.executable, '-m', 'experiments.recommend_cli',
                                    '--example', '52', '--epsilon', raw,
                                    '--search-limit', '1', '--output', 'json'],
                                   cwd=ROOT, capture_output=True, text=True, timeout=60)
                self.assertEqual(p.returncode, 0, p.stderr)
                out = json.loads(p.stdout)
                self.assertAlmostEqual(float(out['epsilon']), float(F(raw)))
                # A new explicitly exact string is backward compatible with
                # the numeric field tested by the third immutable pack.
                self.assertIn('epsilon_exact', out)
                self.assertEqual(F(out['epsilon_exact']), F(raw))


if __name__ == '__main__':
    unittest.main(verbosity=2)
