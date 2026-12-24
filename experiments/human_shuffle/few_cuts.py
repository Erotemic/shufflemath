"""Rule out every plan with a given number of cuts, however often it riffles.

``few_cuts.cpp`` runs through all scripts and drops those where some places cannot hold some
cards.  For each script left, this module follows how many cards of each block are in each pile,
as a linear form in the unknown numbers that the cuts of riffled piles leave on top.
If a set of b cards has always between lo and hi cards among e places, then TV is at least the chance
that a uniform deck does not, a hypergeometric tail.  Riffles may have any law.
Proof and results: docs/planning/proof-strategies/2026-12-24-few-cuts.md.

    python -m experiments.human_shuffle.few_cuts 99 50 4       # about 6 minutes on 28 cores
"""
from __future__ import annotations

import subprocess
import sys
from collections import namedtuple
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache
from itertools import islice
from math import comb
from pathlib import Path

from .native import compiled

SOURCE = Path(__file__).with_name("few_cuts.cpp")
Segment = namedtuple("Segment", "size mixed counts")    # counts: {block: form}
# A form is {variable: coefficient}, with the constant term at None.


def _plus(f, g, sign=1):
    out = dict(f)
    for v, c in g.items():
        out[v] = out.get(v, 0) + sign * c
    return {v: c for v, c in out.items() if c or v is None}


def _total(segments, blocks=None):
    out = {}
    for seg in segments:
        for a, f in seg.counts.items():
            if blocks is None:
                out[a] = _plus(out.get(a, {None: 0}), f)
            elif a in blocks:
                out[None] = _plus(out.get(None, {None: 0}), f)
    return out if blocks is None else out.get(None, {None: 0})


class Script:
    """The piles after the actions of one output line of ``few_cuts.cpp``."""

    def __init__(self, n, cap, line):
        self.cap, self.blocks, self.draws = cap, [n], []
        self.piles = [[Segment(n, False, {0: {None: n}})]]
        ops = list(map(int, line.split()))
        for op, i, x in zip(ops[::3], ops[1::3], ops[2::3]):
            if op == 0:
                top, rest = self._cut(self.piles[i], x)
                self.piles[i] = self._riffle(top)
                self.piles.append(self._riffle(rest))
            else:
                self.piles[i] = self._riffle(self.piles[i] + self.piles[x])
                last = self.piles.pop()
                if x < len(self.piles):
                    self.piles[x] = last

    def _riffle(self, pile):
        size = sum(seg.size for seg in pile)
        return pile if size > self.cap else [Segment(size, True, _total(pile))]

    def _cut(self, pile, k):
        top, rest = [], list(pile)
        while k and rest[0].size <= k:
            k -= rest[0].size
            top.append(rest.pop(0))
        if k:
            size, mixed, counts = rest.pop(0)
            if not mixed:               # a block in its old order becomes two
                (a, _), = counts.items()
                b = len(self.blocks)
                self.blocks[a] = k
                self.blocks.append(size - k)
                upper, lower = {a: {None: k}}, {b: {None: size - k}}
            else:                       # any k of the cards may be on top
                *free, last = counts
                upper, left = {}, {None: k}
                for a in free:
                    v = (len(self.draws), a)
                    upper[a] = {None: 0, v: 1}
                    left = _plus(left, upper[a], -1)
                upper[last] = left
                lower = {a: _plus(counts[a], upper[a], -1) for a in counts}
                self.draws.append((k, [((len(self.draws), a), counts[a]) for a in free], counts[last]))
            top.append(Segment(k, mixed, upper))
            rest.insert(0, Segment(size - k, mixed, lower))
        return top, rest

    def ranges(self, forms):
        """Least and greatest value of each form over all outcomes of the cuts."""
        out = [[None, None] for _ in forms]
        value = {None: 1}

        def at(f):
            return sum(c * value[v] for v, c in f.items())

        def go(i):
            if i == len(self.draws):
                for o, f in zip(out, forms):
                    y = at(f)
                    o[0] = y if o[0] is None else min(o[0], y)
                    o[1] = y if o[1] is None else max(o[1], y)
                return
            k, free, last = self.draws[i]

            def pick(j, left):
                if j == len(free):
                    if left <= at(last):
                        go(i + 1)
                    return
                v, have = free[j]
                for y in range(min(left, at(have)) + 1):
                    value[v] = y
                    pick(j + 1, left - y)
            pick(0, k)
        go(0)
        return out

    def tv_lower(self, enough=0):
        """A lower bound for TV; stops early at ``enough`` with the fixed counts."""
        n, best, moving = sum(self.blocks), 0, []
        for pile in self.piles:
            for segs in [[seg] for seg in pile] + ([pile] if len(pile) > 1 else []):
                e = sum(seg.size for seg in segs)
                for m in range(1, 2 ** (len(self.blocks) - 1)):     # complements say the same
                    blocks = {a for a in range(len(self.blocks)) if m >> a & 1}
                    b, f = sum(self.blocks[a] for a in blocks), _total(segs, blocks)
                    if len(f) == 1:
                        best = max(best, _fixed(n, e, b))
                    else:
                        moving.append((e, b, f))
        if best <= enough:
            for (lo, hi), (e, b, _) in zip(self.ranges([f for _, _, f in moving]), moving):
                best = max(best, _outside(n, e, b, lo, hi))
        return best


@lru_cache(maxsize=None)
def _outside(n, e, b, lo, hi):
    """Chance that e places of a uniform deck do not hold lo to hi cards of a set of b."""
    return 1 - Fraction(sum(comb(b, j) * comb(n - b, e - j)
                            for j in range(max(lo, 0), min(hi, b, e) + 1)), comb(n, e))


@lru_cache(maxsize=None)
def _fixed(n, e, b):
    """The same for a fixed number of cards, whatever that number is."""
    return min(_outside(n, e, b, j, j) for j in range(min(e, b) + 1))


def _least(job):
    n, cap, enough, lines = job
    return min(Script(n, cap, line).tv_lower(enough) for line in lines)


def tv_lower(n: int, cap: int, cuts: int, workers=None) -> Fraction:
    """TV is at least this for every plan with exactly ``cuts`` cuts, n > cap."""
    program = compiled(SOURCE)
    if program is None:
        raise RuntimeError("needs a C++ compiler")
    assert n > cap
    best = Fraction(2, n)               # what the program guarantees for the scripts it drops
    with subprocess.Popen([str(program), str(n), str(cap), str(cuts)], text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as run:
        lines = run.stdout.readlines()
        ends, found = map(int, run.stderr.read().split())
    if run.returncode or found != len(lines):
        raise RuntimeError("few_cuts failed")
    it = iter(lines)
    jobs = ((n, cap, best, part) for part in iter(lambda: list(islice(it, 2000)), []))
    if found < 5000:
        return min([best, *map(_least, jobs)])
    with ProcessPoolExecutor(workers) as pool:
        return min(best, min(pool.map(_least, jobs)))


if __name__ == "__main__":
    print(tv_lower(*map(int, sys.argv[1:])))
