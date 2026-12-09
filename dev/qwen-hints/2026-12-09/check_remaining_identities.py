#!/usr/bin/env python3
"""Independent finite reference examples for the remaining proof work.

Run at repository root. No Lean build implied. The named-card oracle never
uses the production histogram transition or stationary formula to construct
its reference laws. Only the comparison uses histogram_protocol.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path.cwd()))
from experiments import histogram_protocol as hist


def clean(law):
    return {x: w for x, w in law.items() if w}


def tv(a, b):
    return sum(abs(a.get(x, 0) - b.get(x, 0)) for x in a.keys() | b.keys()) / 2


def advance(law, row):
    out = defaultdict(F)
    for x, w in law.items():
        for y, v in row(x).items():
            out[y] += w * v
    out = clean(out)
    assert sum(out.values()) == 1 and all(w > 0 for w in out.values())
    return out


def allocations(caps):
    # Allocation represented by the pile number of each named card.
    return [a for a in product(range(len(caps)), repeat=sum(caps))
            if tuple(a.count(i) for i in range(len(caps))) == caps]


def alloc_row(a, step):
    i, j, k = step
    left = [x for x, owner in enumerate(a) if owner == i]
    right = [x for x, owner in enumerate(a) if owner == j]
    den = comb(len(left), k) * comb(len(right), k)
    out = defaultdict(F)
    for u in combinations(left, k):
        for v in combinations(right, k):
            dest = list(a)
            for x in u:
                dest[x] = j
            for x in v:
                dest[x] = i
            out[tuple(dest)] += F(1, den)
    return dict(out)


def table(a, colors, p, c):
    return tuple(tuple(sum(x == i and h == j for x, h in zip(a, colors))
                       for j in range(c)) for i in range(p))


def project(law, obs):
    out = defaultdict(F)
    for a, w in law.items():
        out[obs(a)] += w
    return dict(out)


def test_histograms():
    nrows = nprefixes = 0
    witness = None
    for caps in [(1, 1, 1), (0, 2, 1), (1, 2, 2), (2, 2, 2), (3, 2, 1)]:
        p, n = len(caps), sum(caps)
        states = allocations(caps)
        a0 = tuple(i for i, cap in enumerate(caps) for _ in range(cap))
        uniform = {a: F(1, len(states)) for a in states}
        steps = [(i, j, k) for i, j in combinations(range(p), 2)
                 for k in range(min(caps[i], caps[j]) + 1)]
        for colors, c in [(a0, p), (tuple(x % 2 for x in range(n)), 2)]:
            obs = lambda a: table(a, colors, p, c)
            fibers = defaultdict(list)
            for a in states:
                fibers[obs(a)].append(a)
            pi = project(uniform, obs)
            for h, w in pi.items():
                assert hist.stationary_mass(h) == w
            # Verify every microscopic source row, not just one representative.
            for a in states:
                for step in steps:
                    assert project(alloc_row(a, step), obs) == hist.transition_row(obs(a), *step)
                    nrows += 1
            # Uniform lift at an arbitrary initial macrostate; original-owner
            # diagonal is a singleton. Check exact lift AND TV at each prefix.
            law = {a: F(1, len(fibers[obs(a0)])) for a in fibers[obs(a0)]}
            macro = {obs(a0): F(1)}
            schedule = [s for s in steps if s[2] == 1] * 3
            if caps == (2, 2, 2) and colors == a0:
                schedule *= 5
            for prefix_count, step in enumerate([None] + schedule):
                if step is not None:
                    law = advance(law, lambda a: alloc_row(a, step))
                    macro = hist.propagate(macro, [step])
                assert project(law, obs) == macro
                for h, fiber in fibers.items():
                    assert all(law.get(a, 0) == macro.get(h, 0) / len(fiber) for a in fiber)
                assert tv(law, uniform) == tv(macro, pi)
                nprefixes += 1
                if caps == (2, 2, 2) and colors == a0 and step is not None:
                    bound = tv(macro, pi) + 3 * F(1, 2**14)
                    if bound < F(1, 1000) and witness is None:
                        witness = (prefix_count, tv(macro, pi), bound)
    assert witness is not None
    print(f'PASS: {nrows} literal allocation rows; {nprefixes} ordered-prefix uniform lifts and TV isometries')
    print('Six-card, 3 piles of 2, repeated pair sweep (01,02,12), k=1; first passing prefix:', witness[0])
    print('  exact allocation TV:', witness[1])
    print('  allocation TV + 3/2^14:', witness[2], float(witness[2]))
    # Different pairs generally do NOT share a commuting eigenbasis.
    a = (0, 1, 2)
    l = advance(alloc_row(a, (0, 1, 1)), lambda x: alloc_row(x, (1, 2, 1)))
    r = advance(alloc_row(a, (1, 2, 1)), lambda x: alloc_row(x, (0, 1, 1)))
    assert l != r and tv(l, r) == 1
    print('PASS: noncommuting three-pile order control')


def physical_row(deck, caps, step):
    i, j, k = step
    offsets = [sum(caps[:u]) for u in range(len(caps))]
    left = range(offsets[i], offsets[i] + caps[i])
    right = range(offsets[j], offsets[j] + caps[j])
    out = defaultdict(F)
    den = comb(caps[i], k) * comb(caps[j], k)
    for u in combinations(left, k):
        for v in combinations(right, k):
            d = list(deck)
            for x, y in zip(u, v):
                d[x], d[y] = d[y], d[x]
            out[tuple(d)] += F(1, den)
    return dict(out)


def riffle_row(deck, caps, i):
    a, b = sum(caps[:i]), sum(caps[:i+1])
    out = defaultdict(F)
    for bits in product((0, 1), repeat=b-a):
        packet = tuple(x for _, x in sorted(zip(bits, deck[a:b]), key=lambda z: z[0]))
        out[deck[:a] + packet + deck[b:]] += F(1, 2**(b-a))
    return dict(out)


def test_relabel():
    count = 0
    for caps, schedule, counts in [((2, 2), [(0, 1, 1)], (4, 4)),
                                    ((1, 2, 2), [(0, 1, 1), (1, 2, 1), (0, 2, 1)], (0, 2, 2)),
                                    ((2, 2, 2), [(0, 1, 1), (0, 2, 1), (1, 2, 1)], (2, 2, 2))]:
        n = sum(caps)
        identity = tuple(range(n))
        uniform = {d: F(1, factorial(n)) for d in permutations(identity)}
        def run(d):
            law = {d: F(1)}
            for step in schedule:
                law = advance(law, lambda x: physical_row(x, caps, step))
            for i, t in enumerate(counts):
                for _ in range(t):
                    law = advance(law, lambda x: riffle_row(x, caps, i))
            return law
        law0 = run(identity)
        for d in [identity, identity[::-1], identity[1:] + identity[:1]]:
            law = run(d)
            assert law == {tuple(d[x] for x in z): w for z, w in law0.items()}
            assert tv(law, uniform) == tv(law0, uniform)
            count += 1
        if caps == (2, 2):
            assert tv(law0, uniform) == F(1, 3)
            print('PASS: four-card physical positive exchange TV = 1/3 (4 binary riffles per pile)')
    print(f'PASS: {count} literal ordered-deck relabeling comparisons')

    # Direct physical witness, including the actual terminal binary passes.
    caps = (2, 2, 2)
    start = tuple(range(6))
    law = {start: F(1)}
    for step in [(0, 1, 1), (0, 2, 1), (1, 2, 1)] * 4:
        law = advance(law, lambda d: physical_row(d, caps, step))
    for i in range(3):
        for _ in range(14):
            law = advance(law, lambda d: riffle_row(d, caps, i))
    uniform = {d: F(1, factorial(6)) for d in permutations(start)}
    actual = tv(law, uniform)
    assert actual <= F(10351, 11796480) < F(1, 1000)
    print('PASS: literal 54-operation six-card protocol TV:', actual, float(actual))


def forced_tail(l, r, p, q):
    """Independent cut-first source law: bit 1 denotes LEFT, 0 RIGHT."""
    out = defaultdict(F)
    def visit(a, b, prefix, w):
        if a == 0 or b == 0:
            out[prefix + (1,) * a + (0,) * b] += w
            return
        pl = p if not prefix else q if prefix[-1] == 1 else 1-q
        visit(a-1, b, prefix + (1,), w*pl)
        visit(a, b-1, prefix + (0,), w*(1-pl))
    visit(l, r, (), F(1))
    return clean(out)


def test_clumped():
    law = forced_tail(2, 2, F(1, 2), F(3, 4))
    uniform = {w: F(1, 6) for w in product((0, 1), repeat=4) if sum(w) == 2}
    assert len(law) == 6 and sum(law.values()) == 1
    assert tv(law, uniform) == F(5, 12)
    # With a fixed cut, even the uniform interleaving law is NOT uniform on S4.
    print('PASS: 2+2 forced-tail law:', {''.join(map(str,w)): str(v) for w,v in sorted(law.items())})
    print('  TV to uniform fixed-cut interleaving = 5/12; uniform-interleaving TV to full uniform = 3/4')


if __name__ == '__main__':
    test_histograms()
    test_relabel()
    test_clumped()
    print('Independent finite checks, not general Lean certificates.')
