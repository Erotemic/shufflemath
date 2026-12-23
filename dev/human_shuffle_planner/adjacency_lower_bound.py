#!/usr/bin/env python3
"""Ideal-model time lower bound from adjacent pairs, with cuts charged.

Proof: docs/planning/proof-strategies/2026-12-23-charged-cuts-and-damped-residual.md
section 1.  phi(g) = P(gap g holds some initially adjacent pair x,x+1 in order),
z = 2^K - 1, H = sum_g log2(1 + z phi(g)).  For every integer K >= 1:

    start     H = (n-1) K
    pass on s cards lowers H by < s-1     (time cost("riffle", s))
    cut       lowers H by <= K            (every cut is paired with a stack)
    stack / move never lower H
    TV <= eps forces H <= (n-1) log2(1 + z (1/n + eps)).

Also: every card must be riffled, so at least ceil(n/cap)-1 cuts happen, and
equally many stacks.  All decisions below are exact integer arithmetic.

    python3 dev/human_shuffle_planner/adjacency_lower_bound.py --n 500
"""
import argparse
import sys
from fractions import Fraction as F
from math import lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT)]

from experiments.human_shuffle.bounds import profile_time_lower_bound  # noqa: E402
from experiments.human_shuffle.profile import load_profile  # noqa: E402

K_MAX = 48


def ceil_log2(x: F) -> int:
    """Least integer b >= 0 with 2^b >= x."""
    b = max(0, x.numerator.bit_length() - x.denominator.bit_length() - 1)
    while (x.denominator << b) < x.numerator:
        b += 1
    return b


def bits_needed(n: int, eps: F, K: int) -> int:
    """Integer lower bound on (total pass gaps) + K * (cuts)."""
    q = F(1, n) + eps
    return ceil_log2((F(2 ** K) / (1 + q * (2 ** K - 1))) ** (n - 1))


def min_cuts(n: int, cap: int) -> int:
    return -(-n // cap) - 1


def handling_price(profile, n: int) -> F:
    """Cheapest possible cut plus cheapest possible stack."""
    cut = min(profile.cost("cut", s=s, k=k)
              for s in range(2, n + 1) for k in {1, s // 2})
    stack = min(profile.cost("stack", s=a, t=b)
                for a in (1, n - 1) for b in (1, n - 1))
    return cut + stack


def cover_costs(profile, n: int, need: int):
    """cover[b] = least riffle time whose passes have >= b gaps in total."""
    cap = min(n, profile.max_riffle_cards)
    price = {s: profile.cost("riffle", s=s) for s in range(2, cap + 1)}
    unit = lcm(*(c.denominator for c in price.values()))
    items = [(s - 1, int(c * unit)) for s, c in price.items()]
    cover = [0]
    for b in range(1, need + 1):
        cover.append(min(c + cover[max(0, b - g)] for g, c in items))
    return cover, unit


def adjacency_lower_bound(profile, n: int, eps: F):
    """(seconds, note): the better of adjacency+cuts and support+handling.

    Assumes cut and stack prices are monotone in the sizes/offset, as in all
    checked-in profiles (handling_price samples only the extremes).
    """
    cap = min(n, profile.max_riffle_cards)
    if eps >= 1 - F(1, n) or cap < 2:
        return F(0), "threshold trivial or no riffle"
    c0, kappa = min_cuts(n, cap), handling_price(profile, n)
    bits = {K: bits_needed(n, eps, K) for K in range(1, K_MAX + 1)}
    cover, unit = cover_costs(profile, n, max(bits.values()))
    best, c = None, c0
    while best is None or c * kappa < best[0]:
        need = max(0, max(b - K * c for K, b in bits.items()))
        cand = (F(cover[need], unit) + c * kappa, c, need)
        best = cand if best is None else min(best, cand)
        c += 1
    out = [(best[0], f"adjacency: {best[1]} cuts, {best[2]} pass gaps")]
    sup = profile_time_lower_bound(profile, n, eps)
    if sup is not None and sup[0] is not None:
        out.append((sup[0] + c0 * kappa, f"support knapsack + {c0} cuts/stacks"))
    return max(out)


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
