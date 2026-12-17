#!/usr/bin/env python3
"""Exact calibration of the pair-coupling UB certificate at small n.

The deterministic 500-card incumbent is certified by the conservative
pair-coupling formula ``TV <= (n-1)(1-q)^t`` (``routing.finite_macro_q``).
The ledger's corrected measurements (2026-12-15) showed that formula is
very loose there: exact TV reaches eps at t=3 where the formula demands
t=33-187.  This tool decomposes WHERE the looseness lives, on the same
protocol (``measure_overlap_tv`` semantics: t macros of two rounds of
[r forward-GSR passes per pile + fixed-table route], balanced-overlap
tables), by computing three numbers per instance and eps:

* ``t_bound``  — the conservative formula's minimal t;
* ``t_dp``     — the EXACT survival of the §D2 coupled pair (shared mode
  coin per batch, uniform-component coalescence for same-pile pairs via
  the transposition-conjugated uniform draw, shared residual draw
  otherwise), i.e. the minimal t with ``(n-1) * s_max(t) <= eps``;
* ``t_exact``  — the exact full-deck TV's minimal t
  (``measure_overlap_tv.protocol_exact_tv``).

The coupling is §D2's documented construction, not an optimal one: the
residual law ``R = (Q - alpha*H)/(1-alpha)`` is a genuine law by the
a-shuffle minimum-mass bound (``alpha/s! <= Q(sigma)``), and the DP
asserts that pointwise floor, the kernel normalization, and

* ``s_max(t) <= (1-q_exact)^t`` — the formula's per-round coalescence
  guarantee is implied by the DP's coupling (soundness), and
* ``exact_TV(t) <= (n-1) * s_max(t)`` — the §D1 coupling chain
  (triangle inequality over transpositions + convexity against U).

All arithmetic is exact (:class:`fractions.Fraction`); measurements are
evidence about bound quality, never certificates at large n.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

REPO = os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__))))
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, REPO)
sys.path.insert(0, HERE)

from experiments.human_shuffle import routing as RT  # noqa: E402
from experiments.human_shuffle.tv import riffle_step  # noqa: E402
from measure_overlap_tv import SupportCap, riffle_law, route_law  # noqa: E402

Pair = Tuple[int, int]


def batch_law(s: int, r: int) -> Dict[Tuple[int, ...], Fraction]:
    """Exact law ``Q`` of one r-pass GSR batch on a single pile of s cards.

    The r sequential :func:`~experiments.human_shuffle.tv.riffle_step`
    passes from the ordered pile, exactly as the protocol applies them.
    """
    from experiments.human_shuffle.tv import point_mass
    law = point_mass(tuple(range(s)))
    for _ in range(r):
        law = riffle_step(law, 0, s)
    return law


def residual_pair_kernels(s: int, r: int) -> Tuple[Fraction, List[List[Fraction]],
                                                   Dict[Pair, List[Fraction]]]:
    """``(alpha, K1, K2)`` for the uniform-component decomposition of ``Q``.

    ``Q = alpha*H + (1-alpha)*R`` with ``H`` uniform on ``S_s`` and ``R``
    the residual law.  CARD-MAP kernels: ``K1[u][v] = P_R(card at u moves
    to v) = P_R(sigma(v) = u)`` and ``K2[(u,v)][a*s+b] = P_R(sigma^{-1}(u)
    = a, sigma^{-1}(v) = b)`` (``a != b``, source pair sorted).  Asserts
    the a-shuffle minimum mass floor ``Q(sigma) >= alpha/s!`` (so ``R`` is
    a genuine law) and kernel normalization/nonnegativity.
    """
    from math import factorial
    Q = batch_law(s, r)
    assert sum(Q.values()) == 1
    # NOTE: the word-model batch law is NOT inverse-symmetric (already at
    # s=4: Q((2,0,3,1)) = 1/16 but Q((1,3,0,2)) = 0).  The protocol applies
    # new[i] = old[perm[i]], so a card at slot j moves to perm^{-1}(j);
    # the kernels below are therefore CARD-MAP kernels, read off the
    # inverse permutation, not the law's own index order.
    alpha = RT.uniform_component(s, r)
    floor = alpha / factorial(s)
    for m in Q.values():
        assert m >= floor, (s, r, "Q below the a-shuffle uniform floor")
    denom = 1 - alpha
    # One-slot CARD-map marginal of R: P_R(card u -> v) = P_R(sigma(v) = u).
    single = [[Fraction(0)] * s for _ in range(s)]
    for perm, m in Q.items():
        pinv = [0] * s
        for i, j in enumerate(perm):
            pinv[j] = i
        for u in range(s):
            single[u][pinv[u]] += m
    K1 = [[(single[u][v] - alpha / s) / denom for v in range(s)]
          for u in range(s)]
    # Two-slot CARD-map marginal of R, keyed by the sorted source pair,
    # rows over ORDERED destination pairs (a, b) with a != b:
    # flat[a*s+b] = P_R(sigma^{-1}(u)=a, sigma^{-1}(v)=b).
    pair_rows = {(u, v): [Fraction(0)] * (s * s)
                 for u in range(s) for v in range(u + 1, s)}
    for perm, m in Q.items():
        pinv = [0] * s
        for i, j in enumerate(perm):
            pinv[j] = i
        for u in range(s):
            for v in range(u + 1, s):
                a, b = pinv[u], pinv[v]
                pair_rows[(u, v)][a * s + b] += m
    K2: Dict[Pair, List[Fraction]] = {}
    for (u, v), row in pair_rows.items():
        flat = [Fraction(0)] * (s * s)
        for a in range(s):
            for b in range(s):
                if a != b:
                    flat[a * s + b] = ((row[a * s + b]
                                        - alpha / (s * (s - 1))) / denom)
        K2[(u, v)] = flat
    # Sanity: laws, normalization.
    for x in range(s):
        assert sum(K1[x]) == 1
        assert all(v >= 0 for v in K1[x])
    for (x, y), flat in K2.items():
        assert all(v >= 0 for v in flat)
        off = sum(flat[u * s + v]
                  for u in range(s) for v in range(s) if u != v)
        assert off == 1, (s, r, x, y)
        assert all(flat[u * s + u] == 0 for u in range(s))
    return alpha, K1, K2


def route_perm(n: int, sizes: Tuple[int, ...],
               table: Tuple[Tuple[int, ...], ...]) -> List[int]:
    """``T[old] = new`` slot under one fixed-table route (injective)."""
    p = len(sizes)
    spans = []
    start = 0
    for s in sizes:
        spans.append((start, start + s))
        start += s
    offsets = [[sum(table[i][j] for j in range(k)) for k in range(p)]
               for i in range(p)]
    src = []  # src[pos] = old slot landing at new position pos
    for j in range(p):
        for i in range(p):
            lo, _ = spans[i]
            at = lo + offsets[i][j]
            for k in range(table[i][j]):
                src.append(at + k)
    T = [0] * n
    for pos, old in enumerate(src):
        T[old] = pos
    return T


def exact_tv_trajectory(n: int, sizes: Tuple[int, ...], table,
                        r: int, T: int, support_cap: int,
                        stop_when=None) -> List[Fraction]:
    """Incremental exact-TV trajectory ``[TV(0), ..., TV(T')]``.

    One law propagated macro by macro with the :mod:`measure_overlap_tv`
    primitives (shared-denominator integer masses; the oracle's exact
    integer TV deviation formula), so the semantics cannot drift from the
    committed measurement tool — but in O(T) macro work instead of the
    O(T^2) from-scratch recomputation of ``protocol_exact_tv``.  Raises
    :class:`SupportCap` if the law exceeds ``support_cap``; ``stop_when``
    (given the trajectory so far) may end the sweep early.
    """
    from math import factorial
    M = factorial(n)

    def tv_now(law, bits):
        D = 1 << bits
        dev = 0
        for _, k in law.items():
            d = M * k - D
            dev += d if d >= 0 else -d
        dev += (M - len(law)) * D
        return Fraction(dev, 2 * D * M)

    law = {tuple(range(n)): 1}
    bits = 0
    traj = [tv_now(law, bits)]
    for t in range(1, T + 1):
        for _round in range(2):
            off = 0
            for sz in sizes:
                if sz >= 2:
                    for _ in range(r):
                        law, bits = riffle_law(law, bits, off, sz)
                off += sz
            law = route_law(law, sizes, table)
        if len(law) > support_cap:
            raise SupportCap(len(law))
        traj.append(tv_now(law, bits))
        if stop_when is not None and stop_when(traj):
            break
    return traj


def pair_survival_trajectory(n: int, sizes: Tuple[int, ...], table,
                             r: int, T: int) -> List[Fraction]:
    """``[s_max(0), ..., s_max(T)]`` of the §D2 coupled pair in one sweep.

    Backward DP over the protocol schedule (reverse of
    ``[batch_0..batch_{p-1}, route] x 2 rounds`` per macro).  State: the
    unordered slot pair carrying the transposition disagreement.  Per
    pile-batch step, for a pair ``(x, y)``:

    * both in pile ``P``: mode U (probability ``alpha``) coalesces (the
      decks' outputs coincide via the transposition-conjugated uniform
      draw); mode R: shared residual ``sigma ~ R`` moves the pair by the
      card map ``sigma^{-1}`` via the two-slot kernel ``K2``;
    * ``x`` in ``P``, ``y`` outside: mode U sends deck 1's slot to a
      uniform ``u`` in ``P`` (shared uniform draw; deck 2's card is
      untouched by ``P``'s batch); mode R: shared ``sigma_P`` moves deck
      1's slot via the card-map kernel ``K1``;
    * both outside: unchanged.

    The protocol is macro-homogeneous (the same table and batch laws run
    every macro), so the maximum of ``w`` after each backward macro step
    is ``s_max(j)`` for the matching horizon ``j``; one sweep therefore
    yields the whole trajectory instead of a from-scratch DP per ``t``.
    Returns the maximum of ``w`` over all starting pairs at each horizon.
    """
    s = sizes[0]
    assert all(x == s for x in sizes)
    alpha, K1, K2 = residual_pair_kernels(s, r)
    Troute = route_perm(n, sizes, table)
    spans = []
    start = 0
    for sz in sizes:
        spans.append((start, start + s))
        start += s
    pairs = [(x, y) for x in range(n) for y in range(x + 1, n)]
    w = {pr: Fraction(1) for pr in pairs}
    traj = [max(w.values())]

    for _ in range(T):
        for _round in range(2):
            # Route step (first in each round's reverse order).
            new = {}
            for (x, y) in pairs:
                a, b = Troute[x], Troute[y]
                key = (a, b) if a < b else (b, a)
                new[(x, y)] = w[key]
            w = new
            # Batch steps, piles in reverse order.
            for i in range(len(sizes) - 1, -1, -1):
                lo, hi = spans[i]
                new = dict(w)
                for (x, y), wv in w.items():
                    xin = lo <= x < hi
                    yin = lo <= y < hi
                    if not (xin or yin):
                        continue
                    if xin and yin:
                        # Same pile: mode U coalesces; mode R shared residual.
                        # K2 rows are indexed by IN-PILE slots (x<y both in P).
                        row = K2[(x - lo, y - lo)]
                        acc = Fraction(0)
                        for u in range(s):
                            for v in range(s):
                                if u == v:
                                    continue
                                gu, gv = lo + u, lo + v
                                key = (gu, gv) if gu < gv else (gv, gu)
                                acc += row[u * s + v] * w[key]
                        new[(x, y)] = (1 - alpha) * acc
                    elif xin:
                        # Deck 1's card moves within P; deck 2's stays.
                        # Mode U: uniform in-pile slot; mode R: shared residual.
                        xl = x - lo
                        accU = Fraction(0)
                        for u in range(lo, hi):
                            key = (u, y) if u < y else (y, u)
                            accU += w[key]
                        accR = Fraction(0)
                        for v in range(lo, hi):
                            key = (v, y) if v < y else (y, v)
                            accR += K1[xl][v - lo] * w[key]
                        new[(x, y)] = alpha * accU / s + (1 - alpha) * accR
                    elif yin:
                        # Deck 2's card moves within P; deck 1's stays.
                        yl = y - lo
                        accU = Fraction(0)
                        for u in range(lo, hi):
                            key = (x, u) if x < u else (u, x)
                            accU += w[key]
                        accR = Fraction(0)
                        for v in range(lo, hi):
                            key = (x, v) if x < v else (v, x)
                            accR += K1[yl][v - lo] * w[key]
                        new[(x, y)] = alpha * accU / s + (1 - alpha) * accR
                w = new
        traj.append(max(w.values()))
    return traj


def pair_survival_dp(n: int, sizes: Tuple[int, ...], table,
                     r: int, t: int) -> Fraction:
    """Exact survival ``s_max(t)`` of the §D2 coupled pair (single horizon)."""
    return pair_survival_trajectory(n, sizes, table, r, t)[t]


def main() -> int:
    from math import factorial
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--eps", default=None,
                    help="comma-separated eps values (default 1/100,1/1000)")
    ap.add_argument("--t-max", type=int, default=48)
    ap.add_argument("--t-tv-max", type=int, default=24,
                    help="horizon cap for the exact-TV trajectory (the DP "
                         "sweep still runs to --t-max)")
    ap.add_argument("--support-cap", type=int, default=500_000)
    ap.add_argument("--instances", default=None,
                    help="JSON list of [n, p, r]; default = measurement-tool set")
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    eps_list = ([Fraction(e) for e in args.eps.split(",")] if args.eps
                else [Fraction(1, 100), Fraction(1, 1000)])
    if args.instances is not None:
        with open(args.instances) as fh:
            instances = json.load(fh)
    else:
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
        # Exact finite-kernel DP trajectory (the new object); one backward
        # sweep yields s_max(j) for every horizon j <= t_max.
        traj = pair_survival_trajectory(n, sizes, table, r, args.t_max)
        dp_bounds = [(n - 1) * s for s in traj]
        for t, s_max in enumerate(traj):
            assert s_max <= (1 - q_exact) ** t, (n, p, r, t)
        t_dp = {}
        for eps in eps_list:
            t_dp[eps] = next((t for t, b in enumerate(dp_bounds) if b <= eps),
                             None)
        row = {"n": n, "p": p, "s": n // p, "r": r, "q": str(q_exact),
               "t_dp": {str(e): t_dp[e] for e in eps_list},
               "t_bound": {}, "t_exact": {}, "capped": None,
               "exact_skipped": None}
        # Conservative formula for comparison.
        for eps in eps_list:
            row["t_bound"][str(eps)] = RT.min_macros(n, q_used, eps)
        # Exact TV only when the whole permutation space fits the support
        # cap (n! <= cap): propagation is then bounded by n! states and
        # the cap cannot fire mid-macro.  Above that, from-scratch
        # propagation can build supports far beyond the cap before the
        # check fires (the 2026-12-15 sweep hit harness memory pressure),
        # so those instances are reported support-infeasible, not attempted.
        # The trajectory is propagated INCREMENTALLY (one law, TV read at
        # each macro) rather than via from-scratch protocol_exact_tv calls,
        # which would be O(t^2) in macro work; the primitives are imported
        # from measure_overlap_tv so the semantics cannot drift.
        if factorial(n) <= args.support_cap:
            def stop_when(traj):
                return all(any(ex <= eps for ex in traj)
                           for eps in eps_list)
            try:
                tv_traj = exact_tv_trajectory(
                    n, sizes, table, r,
                    min(args.t_max, args.t_tv_max),
                    args.support_cap, stop_when)
                for eps in eps_list:
                    row["t_exact"][str(eps)] = next(
                        (t for t, ex in enumerate(tv_traj) if ex <= eps),
                        None)
            except SupportCap as exc:  # unreachable under the n! <= cap gate
                row["capped"] = {"support": exc.args[0]}
                for eps in eps_list:
                    row["t_exact"][str(eps)] = None
        else:
            row["exact_skipped"] = (
                f"n! > support cap {args.support_cap}; from-scratch "
                "propagation infeasible (2026-12-15: n=10 capped at t=1)")
            for eps in eps_list:
                row["t_exact"][str(eps)] = None
        rows.append(row)
        parts = []
        for eps in eps_list:
            k = str(eps)
            td = row["t_dp"].get(k)
            tb = row["t_bound"].get(k)
            te = row["t_exact"].get(k)
            s = (f"t_dp={td} t_bound={tb} t_exact={te} (eps={k})")
            if td and tb:
                s += f" formula/DP={tb / td:.1f}x"
            if td and te:
                s += f" DP/exact={td / te:.1f}x"
            parts.append(s)
        msg = (f"n={n:2d} p={p} s={n // p} r={r}: q={float(q_exact):.6g}  "
               + "  ".join(parts))
        if row["exact_skipped"]:
            msg += f"  [{row['exact_skipped']}]"
        if row["capped"]:
            msg += f"  SUPPORT-CAPPED at t={row['capped']['t']}"
        print(msg, flush=True)
    if args.out:
        os.makedirs(os.path.dirname(args.out), exist_ok=True)
        with open(args.out, "w") as fh:
            json.dump({"eps_list": [str(e) for e in eps_list], "rows": rows},
                      fh, indent=1)
    return 0


if __name__ == "__main__":
    main()