#!/usr/bin/env python3
"""Independent regressions for the claimed-complete 345139a snapshot.
Run from the target repository root, even when this file lives elsewhere.
These are necessary conditions, not a completeness proof.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import json
import subprocess
import sys
import unittest

ROOT = Path.cwd()
if not (ROOT / 'Shufflemath.lean').is_file():
    raise SystemExit('Run from the repository root')
sys.path.insert(0, str(ROOT))


def literal_allocation_tv(N, m, k, rounds):
    """Literal named-card subset exchange; no production transition formula."""
    start = frozenset(range(m))
    universe = frozenset(range(N))
    law = {start: F(1)}
    den = comb(m, k) * comb(N-m, k)
    for _ in range(rounds):
        nxt = {}
        for left, mass in law.items():
            for a in combinations(left, k):
                for b in combinations(universe-left, k):
                    dest = (left-frozenset(a)) | frozenset(b)
                    nxt[dest] = nxt.get(dest, F(0)) + mass/den
        law = nxt
    uniform = F(1, comb(N,m))
    return sum((abs(law.get(frozenset(a), F(0))-uniform)
                for a in combinations(universe,m)), F(0))/2


class RemainingChecks(unittest.TestCase):
    def test_first_mode_lower_bound_is_a_lower_bound(self):
        from experiments.spectral_first_mode import worst_case_lower_bound
        # m=1 and r=1: allocation states are five possible singleton sets.
        # Projection to the original-owner count gives two states. For k=1,
        # the count transitions are [3/4,1/4] and [1,0], stationary [4/5,1/5].
        # Worst-case TV is 1/5 (also the full allocation TV after one swap).
        self.assertEqual(literal_allocation_tv(5,1,1,1), F(1,5))
        for t in range(1,5):
            actual = literal_allocation_tv(5,1,1,t)
            claimed = worst_case_lower_bound(5,1,1,t)
            self.assertGreaterEqual(claimed, F(0))
            self.assertLessEqual(claimed, actual)
        # Prevent repairing the function by returning zero everywhere.
        self.assertEqual(worst_case_lower_bound(5,1,1,1), F(1,5))

    def test_unsupported_mixture_does_not_report_zero_tv(self):
        from experiments.robust_bounds import mixture_over_params
        p = (6,3,1,10,10)
        # One random size-1 subset exchange reaches 9 of 20 allocations.
        # Subsequent local riffles preserve allocation, so TV >= 11/20.
        floor = literal_allocation_tv(6,3,1,1)
        self.assertEqual(floor, F(11,20))
        ans = mixture_over_params([p], {p:F(1)}, F(1), F(1), F(1), F(1,1000))
        reported = ans['expected_tv']
        # Unknown is acceptable when the branch cannot be evaluated. Otherwise
        # a purported expected-TV upper bound must include all probability mass.
        if reported is not None:
            self.assertGreaterEqual(reported, floor)
            self.assertLessEqual(reported, F(1))
        self.assertEqual(ans['certified_count'], 0)

    def test_negative_mixture_weights_rejected(self):
        from experiments.robust_bounds import mixture_over_params
        a,b = (6,3,0,10,10), (6,3,0,11,10)
        with self.assertRaises(ValueError):
            mixture_over_params([a,b], {a:F(-1),b:F(2)}, F(1),F(1),F(1),F(1,1000))

    def test_empty_markov_word_law(self):
        from experiments.clumped_sources import markov_word_law
        self.assertEqual(markov_word_law(0,F(1,2),F(1,2)), {(): F(1)})

    def test_histogram_rejects_unnormalized_initial_law(self):
        from experiments.histogram_protocol import propagate
        table = ((1,0),(0,1))
        with self.assertRaises(ValueError):
            propagate({table:F(1,2)}, [])
        self.assertEqual(propagate({table:F(1)}, []), {table:F(1)})

    def test_histogram_rejects_different_margins(self):
        from experiments.histogram_protocol import propagate
        a,b = ((1,0),(0,1)), ((2,0),(0,1))
        with self.assertRaises(ValueError):
            propagate({a:F(1,2), b:F(1,2)}, [])
        # Distinct tables with the SAME margins are a valid initial law.
        c = ((0,1),(1,0))
        initial = {a:F(1,2), c:F(1,2)}
        self.assertEqual(propagate(initial, []), initial)

    def test_text_and_json_search_status_agree(self):
        args = [sys.executable,'-m','experiments.recommend_cli',
                '--N','6','--m','3','--sizes','1,2','--max-len','6',
                '--rlo','10','--rhi','10','--slo','10','--shi','10',
                '--epsilon','0.01']
        full = json.loads(subprocess.check_output(args+['--output','json'], text=True))
        self.assertTrue(full['feasible'])
        self.assertTrue(full['search_complete'])
        self.assertLess(full['selected']['budget_float'], 0.01)
        truncated = args+['--search-limit','1']
        partial = json.loads(subprocess.check_output(truncated+['--output','json'], text=True))
        self.assertEqual(partial['status'],'incomplete_search')
        self.assertFalse(partial['search_complete'])
        human = subprocess.check_output(truncated+['--output','text'],text=True).lower()
        self.assertNotIn('no candidate in the declared domain satisfies',human)
        self.assertTrue(any(s in human for s in ('incomplete','truncat','partial search','search limit')),
                        'human-readable output must indicate incomplete search')

if __name__ == '__main__':
    unittest.main(verbosity=2)
