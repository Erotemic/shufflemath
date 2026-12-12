#!/usr/bin/env python3
"""Exact counterexamples to unguarded original-owner optimizer feasibility.

Default: independent arithmetic and literal tiny deck allocation checks.
--lean: additionally compile the fail-first production predicate consumer.
The default is a counterexample reproduction, NOT a passing production gate.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import permutations
from math import comb
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'experiments'))
import histogram_protocol as hp


def budget(table, steps, riffles):
    law = hp.propagate({table: F(1)}, steps)
    stationary = {t: hp.stationary_mass(t) for t in law}
    hist = (sum(abs(m - stationary[t]) for t, m in law.items())
            + 1 - sum(stationary.values())) / 2
    term = sum(F(comb(sum(row), 2), 2**r) for row, r in zip(table, riffles))
    return hist, term, hist + term


def event_lower_bound(sizes):
    """No exchange: all physical outputs have the original pile membership."""
    n = sum(sizes)
    target = tuple(range(n))
    offsets = [0]
    for s in sizes:
        offsets.append(offsets[-1] + s)
    def alloc(deck):
        return tuple(frozenset(deck[a:b]) for a, b in zip(offsets, offsets[1:]))
    all_decks = list(permutations(target))
    event = sum(alloc(deck) == alloc(target) for deck in all_decks)
    return 1 - F(event, len(all_decks))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='also require the production Lean gate')
    args = parser.parse_args()
    coarse = budget(((1,), (1,)), [], (0, 0))
    lb = event_lower_bound((1, 1))
    assert coarse == (0, 0, 0) and lb == F(1, 2)
    print(f'Coarse N=2: histogram TV={coarse[0]}, budget={coarse[2]}, physical TV={lb}; epsilon=1/4')
    mixed = budget(((1, 1), (1, 1)), [], (4, 4))
    lb = event_lower_bound((2, 2))
    assert mixed == (F(1, 3), F(1, 8), F(11, 24)) and lb == F(5, 6)
    assert mixed[2] < F(1, 2) < lb
    print(f'Non-diagonal N=4: histogram TV={mixed[0]}, budget={mixed[2]}, physical TV >= {lb}; epsilon=1/2')
    diag = ((1, 0), (0, 1))
    assert budget(diag, [], (0, 0)) == (F(1, 2), 0, F(1, 2))
    assert budget(diag, [(0, 1, 1)], (0, 0)) == (F(1, 2), 0, F(1, 2))
    for bad in [(0, 0, 0), (0, 1, 2)]:
        try:
            hp.propagate({diag: F(1)}, [bad])
        except ValueError:
            pass
        else:
            raise AssertionError(f'Python evaluator accepted illegal step {bad}')
    print('Owner N=2: empty and legal size-1 exchange each have budget=1/2; reject k=1 at maxK=0, self-exchange and over-capacity steps.')
    print('PASS: independent arithmetic and literal allocation event enumeration (not a Lean production test).')
    if args.lean:
        subprocess.run(['lake', 'env', 'lean', str(Path(__file__).with_name('FrameContract.lean'))], cwd=ROOT, check=True)
        print('PASS: production predicate consumer')


if __name__ == '__main__':
    main()
