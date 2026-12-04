#!/usr/bin/env python3
"""Operator-authored black-box regression checks. Run from repository root.

No expected values are obtained from the production functions under test.
These are necessary checks, not a completeness proof. All small enumerations
are literal, independent, exact finite calculations.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import comb, prod, factorial
from pathlib import Path
import json
import subprocess
import sys
import unittest

ROOT = Path.cwd()
if not (ROOT / 'Shufflemath.lean').is_file():
    raise SystemExit('Run from the Shufflemath repository root')
sys.path.insert(0, str(ROOT))


def tv(a, b):
    return sum((abs(a.get(x, 0) - b.get(x, 0)) for x in a.keys() | b.keys()), F(0)) / 2


def literal_row(N, m, r, k, x):
    # Named red cards 0..r-1. Construct one representative with x red on left.
    left = tuple(range(x)) + tuple(range(r, r + m - x))
    right = tuple(sorted(set(range(N)) - set(left)))
    assert len(left) == m and len(right) == N - m
    counts = Counter()
    for a in combinations(left, k):
        for b in combinations(right, k):
            dest = (set(left) - set(a)) | set(b)
            counts[sum(card < r for card in dest)] += 1
    denom = comb(m, k) * comb(N-m, k)
    return {y: F(w, denom) for y, w in counts.items()}


def literal_alloc_run(N, m, seq):
    # Enumerate named-card allocations, not reduced states. Small N only.
    law = {frozenset(range(m)): F(1)}
    for k in seq:
        nxt = Counter()
        for left, mass in law.items():
            right = set(range(N)) - left
            w = mass / (comb(m,k) * comb(N-m,k))
            for a in combinations(sorted(left), k):
                for b in combinations(sorted(right), k):
                    nxt[(left - frozenset(a)) | frozenset(b)] += w
        law = dict(nxt)
    target = {frozenset(x): F(1,comb(N,m)) for x in combinations(range(N),m)}
    return tv(law,target)


def named_piles(table):
    p,c = len(table),len(table[0])
    colors = []
    piles = [[] for _ in range(p)]
    for i in range(p):
        for h in range(c):
            for _ in range(table[i][h]):
                piles[i].append(len(colors))
                colors.append(h)
    return tuple(frozenset(pile) for pile in piles),tuple(colors)


def observe(piles, colors, c):
    return tuple(tuple(sum(colors[x]==h for x in pile) for h in range(c)) for pile in piles)


def literal_hist_run(table, steps):
    start, colors = named_piles(table)
    law = {start:F(1)}
    for i,j,k in steps:
        nxt = Counter()
        for piles,mass in law.items():
            w = mass/(comb(len(piles[i]),k)*comb(len(piles[j]),k))
            for a in combinations(piles[i],k):
                for b in combinations(piles[j],k):
                    dest = list(piles)
                    dest[i]=(piles[i]-frozenset(a))|frozenset(b)
                    dest[j]=(piles[j]-frozenset(b))|frozenset(a)
                    nxt[tuple(dest)]+=w
        law=dict(nxt)
    out=Counter()
    for piles,mass in law.items():
        out[observe(piles,colors,len(table[0]))]+=mass
    return dict(out)


def literal_rank_run(n,biases):
    # Deck tuple stores output-position -> original card. Stable sorting each
    # pass consumes independent labels in current positional order. Convert
    # to input -> output rank only at the final observation.
    law={tuple(range(n)):F(1)}
    for ps in biases:
        nxt=Counter()
        for deck,mass in law.items():
            for labels in product(range(len(ps)),repeat=n):
                w=mass*prod(ps[x] for x in labels)
                if w:
                    dest=tuple(deck[i] for i in sorted(range(n),key=lambda i:labels[i]))
                    nxt[dest]+=w
        law=dict(nxt)
    return {tuple(deck.index(i) for i in range(n)):mass for deck,mass in law.items()}


def literal_hist_stationary(table):
    # Tiny reference: enumerate every distinct deck ordering and observe its
    # color-count table; no use of the proposed factorial formula.
    start,colors=named_piles(table)
    ns=[len(pile) for pile in start]
    offsets=[sum(ns[:i]) for i in range(len(ns)+1)]
    count=0
    for deck in permutations(range(len(colors))):
        piles=[deck[a:b] for a,b in zip(offsets,offsets[1:])]
        count+=observe(piles,colors,len(table[0]))==table
    return F(count,factorial(len(colors)))


class SemanticChecks(unittest.TestCase):
    def test_R3_robust_zero_exchange_allocation_lower_bound(self):
        from experiments.robust_bounds import certificate_tv, certified_status
        lower = F(19,20) # deterministic allocation, two piles of 3
        bound = certificate_tv(6,3,0,10,10)
        self.assertGreaterEqual(bound, lower, 'local shuffles do not change membership')
        status, _ = certified_status([(6,3,0,10,10)], F(1,1000))
        self.assertNotEqual(status, 'certified')

    def test_R3_robust_no_false_certification_family(self):
        from experiments.robust_bounds import certified_status
        for n in range(4,9):
            for m in range(1,n):
                lower = 1-F(1,comb(n,m))
                status,bound = certified_status([(n,m,0,12,12)], F(1,1000))
                self.assertNotEqual(status,'certified',(n,m,lower,bound))

    def test_G9_spectral_literal_rows(self):
        from experiments.spectral_higher_mode import transition_matrix
        count = 0
        for n in range(2,8):
            for m in range(1,n):
                for r in range(n+1):
                    for k in range(min(m,n-m)+1):
                        states, matrix = transition_matrix(n,m,r,k)
                        self.assertEqual(list(states), list(range(max(0,r-(n-m)),min(r,m)+1)))
                        for x,row in zip(states,matrix):
                            expected = literal_row(n,m,r,k,x)
                            with self.subTest(n=n,m=m,r=r,k=k,x=x):
                                self.assertEqual(list(row),[expected.get(y, F(0)) for y in states])
                                self.assertEqual(sum(row),1)
                            count += 1
        self.assertGreater(count,100)

    def test_G9_zero_first_mode_not_one_step_mixing(self):
        from experiments.spectral_higher_mode import first_mode_factor, coupling_tv_after_t_rounds
        expected = tv(literal_row(8,4,4,2,0),literal_row(8,4,4,2,1))
        self.assertEqual(expected,F(1,2))
        self.assertEqual(first_mode_factor(8,4,2),0)
        self.assertEqual(coupling_tv_after_t_rounds(8,4,4,2,0,1,1),expected)

    def test_C7_mixed_state_carrying_named_allocations(self):
        from experiments.bernoulli_laplace import protocol_distance
        for n,m in [(4,2),(5,2),(6,3),(7,3)]:
            for seq in [[],[0],[1],[2],[1,2],[2,1,1],[2,0,1],[1,1,2,1]]:
                with self.subTest(n=n,m=m,seq=seq):
                    self.assertEqual(protocol_distance(n,m,seq),literal_alloc_run(n,m,seq))

    def test_C7_infeasible_one_exchange_and_feasible_control(self):
        from experiments.optimizer_mixed_search import certified_budget
        self.assertGreater(certified_budget(99,50,[24],16,16),F(1,1000))
        self.assertLess(certified_budget(99,50,[25,25,25],16,16),F(1,1000))

    def test_C1_arbitrary_pile_histogram_production(self):
        # New production API specified in semantic-acceptance.md.
        from experiments.histogram_protocol import transition_row, propagate, stationary_mass
        cases=[
            (((1,1,0),(0,1,1),(1,0,1)),[(0,1,1),(1,2,2),(2,0,1)]),
            (((2,0,0),(0,0,1),(0,0,0)),[(0,1,0),(0,2,0),(1,0,1)]),
            (((1,0,0),(0,1,0),(0,0,1),(0,0,0)),[(0,2,1),(3,1,0),(1,2,1)]),
        ]
        for table,seq in cases:
            with self.subTest(table=table,seq=seq):
                # compare all rows reached along a heterogeneous sequence
                seen={table:F(1)}
                for idx,(i,j,k) in enumerate(seq):
                    for t in seen:
                        self.assertEqual(transition_row(t,i,j,k),literal_hist_run(t,[(i,j,k)]))
                    seen=literal_hist_run(table,seq[:idx+1])
                self.assertEqual(propagate({table:F(1)},seq),literal_hist_run(table,seq))
                for t in seen:
                    self.assertEqual(stationary_mass(t),literal_hist_stationary(t))

    def test_R3_independent_pass_label_history(self):
        from experiments.biased_labels import label_history_law, history_collision_bound
        cases=[(3,[]),(0,[[F(1),F(0)]]),(3,[[F(1,2),F(1,2)]]*2),
               (3,[[F(1),F(0)],[F(1,3),F(2,3),F(0)]]),
               (3,[[F(1,4),F(3,4)],[F(0),F(1,3),F(2,3)]])]
        for n,biases in cases:
            with self.subTest(n=n,biases=biases):
                law=label_history_law(n,biases)
                self.assertEqual({p:w for p,w in law.items() if w},literal_rank_run(n,biases))
                self.assertEqual(sum(law.values()),1)
                target={p:F(1,factorial(n)) for p in permutations(range(n))}
                bound=min(F(1),comb(n,2)*prod(sum(p*p for p in ps) for ps in biases))
                self.assertEqual(history_collision_bound(n,biases),bound)
                self.assertLessEqual(tv(law,target),bound)

    def cli(self,*args):
        base = [sys.executable,'-m','experiments.recommend_cli','--N','6','--m','3',
                '--sizes','1,2','--max-len','4','--rlo','10','--rhi','10',
                '--slo','10','--shi','10','--epsilon','.05','--output','json']
        p = subprocess.run(base+list(args),cwd=ROOT,capture_output=True,text=True,timeout=60)
        self.assertEqual(p.returncode,0,p.stderr)
        return json.loads(p.stdout)

    def test_R5_positive_control_and_constraints(self):
        base = self.cli('--working-size','3')
        self.assertTrue(base['feasible'],'do not repair constraints by disabling all search')
        self.assertIsNotNone(base.get('selected'))
        for args in [('--working-size','1'),('--rng-policy','no-randomness')]:
            with self.subTest(args=args):
                constrained = self.cli(*args)
                # For this declared domain all candidates require working piles of 3
                # and 10 binary riffles per pile; no-randomness forbids those too.
                self.assertFalse(constrained['feasible'])
                self.assertIsNone(constrained.get('selected'))

    def test_R5_truncation_not_global_infeasibility(self):
        full = self.cli()
        short = self.cli('--search-limit','1')
        self.assertTrue(full['feasible'])
        self.assertEqual(short['candidates_evaluated'],1)
        self.assertIs(short.get('search_complete'),False,
                      'new explicit JSON field required for incomplete search')
        self.assertEqual(short.get('status'),'incomplete_search')
        self.assertIsNone(short.get('selected'))

    def test_R5_completed_search_has_explicit_status(self):
        full = self.cli()
        self.assertIs(full.get('search_complete'),True)
        self.assertEqual(full.get('status'),'certified')
        self.assertEqual(full['candidates_evaluated'],31)


if __name__ == '__main__':
    unittest.main(verbosity=2)
