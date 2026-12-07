#!/usr/bin/env python3
"""Operator-owned additive semantic gate, reviewed against 7e0467602c71.

Independent expectations. Do not edit/skip to pass. The robust model here is
one uniformly sampled pair of outgoing subsets, then independent local riffles,
from a named deterministic start. Not a fixed positional cut or a conditional
fiber-uniform input. This gate is necessary, not whole-repository acceptance.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
from pathlib import Path
import json
import subprocess
import sys
import unittest

# Keep the gate runnable from an external trusted copy; cwd is target root.
ROOT = Path.cwd()
sys.path.insert(0, str(ROOT))


def cli(*args):
    return subprocess.run([sys.executable, '-m', 'experiments.recommend_cli',
                           *args, '--output', 'json'], cwd=ROOT,
                          capture_output=True, text=True, timeout=60)


def exact_one_exchange_law(N, m, k, r, s):
    """Literal named cards, sorted positional pairing, independent fair labels.

    Each binary pass uses stable label sorting in current position order.
    This is the physical inverse-riffle convention; reversing all within-pile
    permutations gives the same row TV bound for the forward convention.
    No production transition, Eulerian, histogram, or bound formulas imported.
    """
    law = defaultdict(F)
    for left in combinations(range(m), k):
        for right in combinations(range(m, N), k):
            d = list(range(N))
            for i, j in zip(left, right):
                d[i], d[j] = d[j], d[i]
            law[tuple(d)] += 1
    den = sum(law.values())
    law = {d: w / den for d, w in law.items()}
    for start, size, count in [(0,m,r), (m,N-m,s)]:
        words = list(product((0,1), repeat=size))
        for _ in range(count):
            nxt = defaultdict(F)
            for d, w in law.items():
                for word in words:
                    inds = sorted(range(size), key=word.__getitem__)
                    dest = d[:start] + tuple(d[start+i] for i in inds) + d[start+size:]
                    nxt[dest] += w / len(words)
            law = dict(nxt)
    assert sum(law.values()) == 1
    return law


def exact_tv(law, N):
    u = F(1, factorial(N))
    return (sum(abs(w-u) for w in law.values()) + (factorial(N)-len(law))*u)/2


class Remaining(unittest.TestCase):
    def test_explicit_epsilon_overrides_preset(self):
        # Includes the old CLI default explicitly supplied: distinguish absence
        # of the argument from a value coinciding with a former default.
        for eps in ('0.00001', '0.001'):
            with self.subTest(eps=eps):
                p = cli('--example','52','--epsilon',eps,'--search-limit','1')
                self.assertEqual(p.returncode,0,p.stderr)
                ans = json.loads(p.stdout)
                self.assertEqual(F(str(ans['epsilon'])),F(eps))
                self.assertFalse(ans['search_complete'])
                if ans.get('selected') is not None:
                    self.assertLess(F(str(ans['selected'].get('budget', ans['selected'].get('budget_float')))),F(eps))

    def test_epsilon_preset_when_unspecified(self):
        p = cli('--example','52','--search-limit','1')
        self.assertEqual(p.returncode,0,p.stderr)
        self.assertEqual(F(str(json.loads(p.stdout)['epsilon'])),F(1,10))

    def test_invalid_epsilon_rejected(self):
        for eps in ('-0.1','0','1.01','nan','inf'):
            with self.subTest(eps=eps):
                p = cli('--example','52','--epsilon',eps,'--search-limit','1')
                self.assertNotEqual(p.returncode,0)

    def test_asymmetric_pile_range(self):
        from experiments.spectral_first_mode import first_mode_abs_per_exchange
        self.assertEqual(set(first_mode_abs_per_exchange(5,4,range(1,5))),{1})
        self.assertEqual(set(first_mode_abs_per_exchange(5,1,range(1,5))),{1})

    def test_probability_domain(self):
        from experiments.clumped_sources import markov_word_law, iid_word_law
        for n in (0,1,3):
            for p,q in ((F(-1,2),F(1,2)),(F(3,2),F(1,2)),(F(1,2),F(-1,2)),(F(1,2),F(3,2))):
                with self.subTest(n=n,p=p,q=q):
                    with self.assertRaises(ValueError): markov_word_law(n,p,q)
            for p in (F(-1,2),F(3,2)):
                with self.subTest(n=n,iid_p=p):
                    with self.assertRaises(ValueError): iid_word_law(n,p)
        for f in (lambda: markov_word_law(-1,F(1,2),F(1,2)),lambda: iid_word_law(-1,F(1,2))):
            with self.assertRaises(ValueError): f()
        for p,q in product((F(0),F(1,2),F(1)),repeat=2):
            law=markov_word_law(3,p,q)
            self.assertEqual(sum(law.values()),1)
            self.assertTrue(all(v>=0 for v in law.values()))

    def test_quality_word_not_larger_than_deck(self):
        from experiments.quality_data import parse_record,QualityDataError
        with self.assertRaises(QualityDataError):
            parse_record(['bad','word','2','0;1;1;0',''])
        # A prefix may be shorter than the deck; do not forbid such observations.
        self.assertEqual(parse_record(['ok','word','4','0;1','']).payload,(0,1))

    def test_censored_likelihood(self):
        from experiments.quality_data import parse_record,fit_clumpiness
        def word(s):
            return parse_record(['w','word','', ';'.join(s),''])
        def runs(s):
            return parse_record(['r','runs','',s,''])
        # Word: only adjacent observed transitions. Complete runs: length-1
        # continuations and one observed termination each. No switch at a
        # boundary between records. Fit the combined likelihood, not mean length.
        for records,want in [([word('1111')],F(1)),([word('0101')],F(0)),
                             ([word('0011')],F(2,3)),([runs('2;3;1')],F(1,2)),
                             ([word('1111'),runs('2;3;1')],F(2,3)),
                             ([word('00'),word('11')],F(1))]:
            with self.subTest(records=records):
                self.assertEqual(fit_clumpiness(records).q_hat,want)

    def test_sampled_exchange_full_deck_bound(self):
        from experiments.robust_bounds import certificate_tv
        for N,m,k,r,s in ((2,1,1,0,0),(4,2,0,2,2),(4,2,1,0,0),
                          (4,2,1,4,4),(5,2,1,2,3),(5,2,2,2,2),(6,3,1,2,2),
                          (6,3,3,2,2)):
            with self.subTest(N=N,m=m,k=k,r=r,s=s):
                actual=exact_tv(exact_one_exchange_law(N,m,k,r,s),N)
                bound=certificate_tv(N,m,k,r,s)
                self.assertGreaterEqual(bound,actual)
                self.assertLessEqual(bound,1)

    def test_nonvacuous_positive_sampled_exchange(self):
        from experiments.robust_bounds import certificate_tv,certified_status,mixture_over_params
        a=(4,2,1,4,4)
        bound=certificate_tv(*a)
        # Exact allocation floor 1/3. Terminal error can be small; returning 1
        # or unknown for all positive k is not completion of this specified model.
        self.assertGreaterEqual(bound,F(1,3))
        self.assertLess(bound,F(2,5))
        self.assertEqual(certified_status([a],F(2,5))[0],'certified')
        ans=mixture_over_params([a],{a:F(1)},F(1),F(1),F(1),F(2,5))
        self.assertIsNotNone(ans['expected_tv'])
        self.assertGreaterEqual(ans['expected_tv'],exact_tv(exact_one_exchange_law(*a),a[0]))
        self.assertEqual(ans['certified_count'],1)

    def test_invalid_robust_domains(self):
        from experiments.robust_bounds import certificate_tv,certified_status
        for a in ((4,2,-1,4,4),(4,2,3,4,4),(4,2,0,-1,4),(4,5,0,4,4)):
            with self.subTest(a=a):
                with self.assertRaises(ValueError): certificate_tv(*a)
                self.assertNotEqual(certified_status([a],F(1))[0],'certified')


if __name__ == '__main__':
    unittest.main(verbosity=2)
