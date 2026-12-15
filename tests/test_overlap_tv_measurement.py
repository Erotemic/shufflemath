"""Regression: the exact overlap-TV measurement tool must agree with an
independent brute-force enumeration of the physical word streams.

A previous version of ``dev/human_shuffle_planner/measure_overlap_tv.py``
failed to advance the per-pile offset between riffles, applying every
pile's GSR passes to positions [0, s).  These tests pin the corrected
protocol simulation against a from-scratch enumeration that shares no code
with the tool (its own GSR word semantics, its own routing, its own
mass bookkeeping).
"""
import importlib.util
import os
import sys
import unittest
from fractions import Fraction as F
from itertools import product
from math import factorial

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle import routing as R  # noqa: E402

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_tool():
    spec = importlib.util.spec_from_file_location(
        "hsp_measure_overlap_tv",
        os.path.join(REPO, "dev", "human_shuffle_planner",
                     "measure_overlap_tv.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


TOOL = load_tool()


def _brute_tv(n, sizes, table, r, t):
    """Independent enumeration: every global GSR word stream, mass 1/2**words.

    Rounds of [r passes per pile] alternate with one fixed-table route,
    exactly mirroring the protocol; pass semantics are the literal forward
    binary GSR (cut = number of 0 symbols, left half from the bottom).
    """
    p = len(sizes)
    spans = []
    st = 0
    for s in sizes:
        spans.append((st, st + s))
        st += s

    def route(flat):
        new = []
        for j in range(p):
            for i in range(p):
                lo, _ = spans[i]
                off = sum(table[i][jj] for jj in range(j))
                new.extend(flat[lo + off:lo + off + table[i][j]])
        return tuple(new)

    # Per-round slot structure with FIXED pile offsets.
    round_struct = []
    for _ in range(2 * t):
        off = 0
        rs = []
        for s in sizes:
            for _pass in range(r):
                rs.append((off, s))
            off += s
        round_struct.append(rs)
    word_lists = [list(product((0, 1), repeat=s))
                  for rs in round_struct for (_, s) in rs]

    def apply_pass(deck, off, s, word):
        cut = word.count(0)
        left, right = 0, cut
        perm = []
        for x in word:
            if x == 0:
                perm.append(left)
                left += 1
            else:
                perm.append(right)
                right += 1
        seg = deck[off:off + s]
        return deck[:off] + tuple(seg[i] for i in perm) + deck[off + s:]

    # One route after EVERY round (each macro = 2 rounds, each routed).
    def recurse(rnd, si, deck):
        if si == len(round_struct[rnd]):
            routed = route(deck)
            if rnd + 1 == len(round_struct):
                nonlocal_law[routed] = nonlocal_law.get(routed, 0) + 1
            else:
                recurse(rnd + 1, 0, routed)
            return
        off, s = round_struct[rnd][si]
        fi = sum(len(x) for x in round_struct[:rnd]) + si
        for w in word_lists[fi]:
            recurse(rnd, si + 1, apply_pass(deck, off, s, w))

    nonlocal_law = {}
    recurse(0, 0, tuple(range(n)))

    # total streams = product of word counts
    streams = 1
    for wl in word_lists:
        streams *= len(wl)
    M = factorial(n)
    D = streams
    assert sum(nonlocal_law.values()) == D
    dev = sum(abs(v * M - D) for v in nonlocal_law.values()) \
        + (M - len(nonlocal_law)) * D
    return F(dev, 2 * D * M)


class TestMeasurementAgainstBruteForce(unittest.TestCase):
    def test_n6_two_piles_one_pass(self):
        # The exact case that exposed the missing-offset bug.
        sizes = (3, 3)
        table = R.balanced_overlap(sizes)
        tv = _brute_tv(6, sizes, table, r=1, t=1)
        got = TOOL.protocol_exact_tv(6, sizes, table, r=1, t=1,
                                     support_cap=10 ** 7)
        self.assertEqual(tv, got)

    def test_n4_two_piles(self):
        sizes = (2, 2)
        table = R.balanced_overlap(sizes)
        tv = _brute_tv(4, sizes, table, r=1, t=1)
        got = TOOL.protocol_exact_tv(4, sizes, table, r=1, t=1,
                                     support_cap=10 ** 7)
        self.assertEqual(tv, got)

    def test_cyclic_table_instance(self):
        # p >= 3: degrees d range over 2..p-1, so two-pile decks have no
        # sparse cyclic tables (the dense balanced table is the only option).
        sizes = (2, 2, 2)
        tables = R.cyclic_overlap_tables(sizes)
        self.assertTrue(tables)
        table = tables[0]
        tv = _brute_tv(6, sizes, table, r=1, t=1)
        got = TOOL.protocol_exact_tv(6, sizes, table, r=1, t=1,
                                     support_cap=10 ** 7)
        self.assertEqual(tv, got)

    def test_two_macros_saturating(self):
        sizes = (3, 3)
        table = R.balanced_overlap(sizes)
        tv = _brute_tv(6, sizes, table, r=1, t=2)
        got = TOOL.protocol_exact_tv(6, sizes, table, r=1, t=2,
                                     support_cap=10 ** 7)
        self.assertEqual(tv, got)


if __name__ == "__main__":
    unittest.main()