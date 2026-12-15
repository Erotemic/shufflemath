#!/usr/bin/env python3
"""Exact small-instance measurement of the overlap protocol's TV.

The deterministic 500-card incumbent uses the pair-coupling certificate
``TV <= (n-1)(1-q)^t`` with ``q`` from ``routing.finite_macro_q`` — the
scaffold calls it "intentionally a loose upper bound".  This tool measures
HOW loose: it runs the exact same protocol (setup cuts, t two-round macros
of [r forward-GSR passes per pile + fixed-table route]) as an exact
integer-mass rational law over the flat deck for small scaled-down
instances, and compares

* the EXACT full-deck TV of the protocol, and
* the certified bound ``(n-1)(1-q_used)^t`` (at the same r, t),

plus, per r, the minimal t whose EXACT TV meets eps versus the minimal t
the bound requires — separating "the family needs more macros" from "the
certificate needs more macros".

Law propagation uses shared-denominator integer masses (denominator
2**bits, bits = total fair bits consumed) and the oracle's exact integer
TV deviation formula; a support cap guards memory (instances whose support
exceeds the cap are reported, not silently truncated).  All numbers are
exact; measurements are evidence about bound quality at small n, NOT
certificates at large n.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
from fractions import Fraction

REPO = os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__))))
sys.path.insert(0, REPO)

from experiments.human_shuffle import routing as RT  # noqa: E402
from experiments.human_shuffle.oracle import noise_counts  # noqa: E402


class SupportCap(Exception):
    pass


def route_law(law, sizes, table):
    """Exact law-level application of one fixed-table route (injective)."""
    p = len(sizes)
    spans = []
    start = 0
    for s in sizes:
        spans.append((start, start + s))
        start += s
    offsets = [[sum(table[i][jj] for jj in range(j)) for j in range(p)]
               for i in range(p)]

    def deck_map(flat):
        new = []
        for j in range(p):
            for i in range(p):
                lo, _ = spans[i]
                at = lo + offsets[i][j]
                new.extend(flat[at:at + table[i][j]])
        return tuple(new)

    return {deck_map(d): m for d, m in law.items()}


def riffle_law(law, bits, off, s):
    """One forward GSR pass on positions [off, off+s), integer masses."""
    trans = noise_counts(s)
    out = {}
    for deck, k in law.items():
        prefix = deck[:off]
        seg = deck[off:off + s]
        suffix = deck[off + s:]
        for perm, v in trans:
            key = prefix + tuple(seg[i] for i in perm) + suffix
            out[key] = out.get(key, 0) + k * v
    return out, bits + s


def protocol_exact_tv(n, sizes, table, r, t, support_cap):
    """Exact full-deck TV of the t-macro overlap protocol, or raise."""
    law = {tuple(range(n)): 1}
    bits = 0
    for _macro in range(t):
        for _round in range(2):
            off = 0
            for s in sizes:
                if s >= 2:
                    for _ in range(r):
                        law, bits = riffle_law(law, bits, off, s)
                off += s
            law = route_law(law, sizes, table)
        if len(law) > support_cap:
            raise SupportCap(len(law))
    M = 1
    for i in range(2, n + 1):
        M *= i
    D = 1 << bits
    dev = 0
    for _, k in law.items():
        d = M * k - D
        dev += d if d >= 0 else -d
    dev += (M - len(law)) * D
    return Fraction(dev, 2 * D * M)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--eps", default="1/100")
    ap.add_argument("--instances", default=None,
                    help="JSON list of [n, p, r] (n divisible by p).")
    ap.add_argument("--t-max", type=int, default=5)
    ap.add_argument("--support-cap", type=int, default=4_000_000)
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    eps = Fraction(args.eps)

    if args.instances is not None:
        with open(args.instances) as fh:
            instances = json.load(fh)
    else:
        # Scaled-down analogs of the 500-card 10x50 incumbent: keep the
        # topology small enough for exact saturation.
        instances = [[9, 3, 2], [9, 3, 3], [9, 3, 4],
                     [8, 2, 3], [8, 2, 4],
                     [10, 2, 4], [10, 2, 5],
                     [12, 3, 3], [12, 3, 4],
                     [12, 4, 3], [16, 4, 3], [20, 4, 3]]

    rows = []
    for n, p, r in instances:
        if n % p or n // p < 2:
            continue
        sizes = tuple(n // p for _ in range(p))
        table = RT.balanced_overlap(sizes)
        q_exact = RT.finite_macro_q(sizes, r)
        q_used = RT.round_down_q(q_exact)
        t_bound = RT.min_macros(n, q_used, eps)
        row = {"n": n, "p": p, "s": n // p, "r": r, "q": str(q_exact),
               "t_bound": t_bound, "exact": {}, "capped": None}
        for t in range(0, args.t_max + 1):
            try:
                exact = protocol_exact_tv(n, sizes, table, r, t,
                                          args.support_cap)
            except SupportCap as exc:
                row["capped"] = {"t": t, "support": exc.args[0]}
                break
            row["exact"][t] = str(exact)
            if exact <= eps and "t_exact" not in row:
                row["t_exact"] = t
                if t_bound is not None:
                    row["bound_over_exact_at_t_exact"] = str(Fraction(
                        RT.macro_tv_bound(n, q_used, t), exact))
        rows.append(row)
        te = row.get("t_exact")
        msg = (f"n={n} p={p} s={n // p} r={r}: q={float(q_exact):.6g} "
               f"t_bound={row['t_bound']} t_exact={te}")
        if te is not None:
            msg += (f" bound/exact@t*={row['bound_over_exact_at_t_exact']} "
                    f"~{float(Fraction(row['bound_over_exact_at_t_exact'])):.3g}x")
        if row["capped"]:
            msg += f" SUPPORT-CAPPED at t={row['capped']['t']}"
        print(msg, flush=True)

    if args.out:
        os.makedirs(os.path.dirname(args.out), exist_ok=True)
        with open(args.out, "w") as fh:
            json.dump({"eps": str(eps), "rows": rows}, fh, indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())