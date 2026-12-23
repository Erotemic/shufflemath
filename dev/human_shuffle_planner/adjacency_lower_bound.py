#!/usr/bin/env python3
"""Ideal-model time lower bound from adjacent pairs, with cuts charged.

The bound itself now lives in :mod:`experiments.human_shuffle.bounds` as
``charged_cuts_time_lower_bound`` (2026-12-23 work order item C: "move the
checker into bounds.py, use it in _knapsack_lower").  This file is a thin
wrapper kept for its CLI and for the historical name
``adjacency_lower_bound``.

Proof: docs/planning/proof-strategies/2026-12-23-charged-cuts-and-damped-residual.md
section 1.  phi(g) = P(gap g holds some initially adjacent pair x,x+1 in order),
z = 2^K - 1, H = sum_g log2(1 + z phi(g)).  For every integer K >= 1:

    start     H = (n-1) K
    pass on s cards lowers H by < s-1     (time cost("riffle", s))
    cut       lowers H by <= K            (every cut is paired with a stack)
    stack / move never lower H
    TV <= eps forces H <= (n-1) log2(1 + z (1/n + eps)).

Also: every card must be riffled, so at least ceil(n/cap)-1 cuts happen, and
equally many stacks.  All decisions are exact integer arithmetic.

    python3 dev/human_shuffle_planner/adjacency_lower_bound.py --n 500
"""
import argparse
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT)]

from experiments.human_shuffle.bounds import (  # noqa: E402
    charged_cuts_time_lower_bound,
)
from experiments.human_shuffle.profile import load_profile  # noqa: E402

#: Historical name used by the tests and the 2026-12-23 ledger entries.
adjacency_lower_bound = charged_cuts_time_lower_bound


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--n", type=int, action="append")
    ap.add_argument("--profile", default="reference_constant_time")
    a = ap.parse_args()
    prof = load_profile(str(ROOT / "examples/profiles" / f"{a.profile}.json"))
    for n in a.n or [500]:
        for eps in (F(1, 100), F(1, 1000)):
            sec, note = adjacency_lower_bound(prof, n, eps)
            print(f"N={n} {a.profile} eps={eps}: L={float(sec):.2f}s ({note})")


if __name__ == "__main__":
    main()