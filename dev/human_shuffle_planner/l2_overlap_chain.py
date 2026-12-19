#!/usr/bin/env python3
"""A2 increment 1: the L^2 overlap-chain machinery, exact-rational core.

Campaign item A2 (`docs/planning/goals/2026-12-18-nonstop-optimality-campaign.md`):
the N=500 upper bound via the L^2 overlap chain.  The current certificate is
the pair-coupling chain ``TV <= (n-1)(1-q)^t`` with ``q`` from
``routing.finite_macro_q`` (q ~ 0.076-0.096 at p=10, r=16); the audit measured
the TRUE degree-2 contraction at ~0.018 per round.  This probe builds the
exact objects that bound the certificate's looseness and assembles the first
chain-based estimate:

1.  ``single_pass_kernel(s)`` / ``position_kernel_pow(s, r)``: the EXACT
    one-card position kernel of forward GSR on an s-pile (old position -> new
    position), r passes by matrix composition.  Closed form for one pass:
    the card at position u carries label w_u (Bernoulli 1/2) and

        new position = #zeros below u                      (label 0)
                     = u + #zeros above u                 (label 1)

    so the PRODUCTION kernel (card motion) is the transpose

        K[u][v] = C(v,u)/2^(v+1)  (u <= v)  +  C(s-v-1, u-v)/2^(s-v)
        (u >= v),

    verified against ``tv.riffle_step`` point-mass pushforward at every
    position for s <= 6.

2.  ``membership_chain(sizes, table)``: the EXACT idealized two-state
    membership chain (same-pile / different-pile) under uniform within-pile
    positions.  For the dense balanced 10x50 table:
    P(same|same) = 10*C(5,2)/C(50,2) = 4/49,  P(same|diff) = 10*25/2500 = 1/10,
    second eigenvalue lambda_2 = 4/49 - 1/10 = -9/490 ~ -0.0184 -- the exact
    rationals behind the audit's measured 0.0816 / 0.100 / 0.018.  (The
    consecutive-block route semantics of ``route_fixed`` and the interleaved
    assignment of ``balanced_overlap``'s Counter give the same numbers.)

3.  ``cross_pile_same_dest(sizes, table, r)``: the EXACT per-round
    probability that two cards from DIFFERENT piles end in the same
    destination pile, as a function of their within-pile positions, under
    r riffle passes -- exact because the two piles are riffled with
    independent noise, so the post-riffle positions are independent with
    laws ``position_kernel(s, r)`` rows.  Reports the range over all
    position pairs and the uniform-position average, to be compared with
    the idealized 1/10.

4.  ``tv_decay_ratio``: the exact full-deck TV trajectory of the protocol
    at small instances (via ``calibrate_pair_coupling.exact_tv_trajectory``),
    its per-round decay ratio rho, compared with |lambda_2| and with the
    coupling's per-round survival 1-q.

5.  Assembly estimate at the headline instance: t_min and canonical seconds
    for ``TV <= (n-1) gamma^t`` at gamma = |lambda_2| (and the coupling's
    1-q for comparison), via the existing ``_overlap_plan_seconds`` mirror.
    STATUS: CONJECTURAL -- the same-pile correlated-riffle joint law, the
    within-pile residual telescope terms d_s(r), and the high-degree tail
    bound are the open parts (A2 increments 2-3); nothing here is yet a
    certificate.

All arithmetic exact (``fractions.Fraction``); measurements are evidence
about bound quality, never certificates at large n.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
from fractions import Fraction
from math import comb
from typing import Dict, List, Optional, Sequence, Tuple

REPO = os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__))))
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, REPO)
sys.path.insert(0, HERE)

from experiments.human_shuffle import routing as RT  # noqa: E402
from experiments.human_shuffle.tv import point_mass, riffle_step  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Exact one-card position kernels
# ---------------------------------------------------------------------------

def single_pass_kernel(s: int) -> Tuple[Tuple[Fraction, ...], ...]:
    """One PRODUCTION GSR pass on an s-pile: K[u][v] = P(old u -> new v).

    The word map of ``tv.forward_noise`` is the old->new assignment
    ``pi_w`` (the j-th consumed card goes to slot ``result[j]``); the
    production deck application ``tv.riffle_positions`` with that perm
    moves the card at old position ``u`` to new position ``pi_w^{-1}(u)``
    (the stable-sort / Lean convention of the A1 bridge).  Hence

        K[u][v] = P(pi_w(v) = u).

    For the word map, the card at old position ``v`` with label
    ``w_v = 0`` lands at ``#zeros below v`` and with ``w_v = 1`` at
    ``v + #zeros above v`` (independent binomials over the disjoint
    intervals), giving

        K[u][v] = C(v, u)/2^(v+1)          for u <= v   (label 0 card)
                + C(s-v-1, u-v)/2^(s-v)   for u >= v   (label 1 card)

    Verified entrywise against ``tv.riffle_step`` point-mass pushforward
    for every position at s <= 6 (``verify_position_kernel``).
    """
    if s < 1:
        raise ValueError("pile size must be >= 1")
    rows: List[List[Fraction]] = []
    for u in range(s):
        row = [Fraction(0)] * s
        for v in range(u, s):  # u <= v: label-0 card at v -> position u
            row[v] += comb(v, u) * Fraction(1, 1 << (v + 1))
        for v in range(0, u + 1):  # u >= v: label-1 card at v -> position u
            row[v] += comb(s - v - 1, u - v) * Fraction(1, 1 << (s - v))
        rows.append(row)
    return tuple(tuple(row) for row in rows)


def _matmul(A, B):
    s = len(A)
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(s))
                       for j in range(s)) for i in range(s))


_KERNEL_CACHE: Dict[Tuple[int, int], Tuple[Tuple[Fraction, ...], ...]] = {}


def position_kernel_pow(s: int, r: int) -> Tuple[Tuple[Fraction, ...], ...]:
    """K^r by repeated squaring on exact Fractions (cached per (s, r))."""
    key = (s, r)
    hit = _KERNEL_CACHE.get(key)
    if hit is not None:
        return hit
    K = single_pass_kernel(s)
    # acc starts at the IDENTITY (not K): initializing acc = K makes the
    # squaring loop return K^(r+1)-type powers (caught by
    # tests/test_l2_overlap_chain.py::test_kernel_pow_two_equals_product).
    acc = tuple(tuple(Fraction(int(i == j)) for j in range(s))
                for i in range(s))
    base = K
    e = r
    while e:
        if e & 1:
            acc = _matmul(acc, base)
        base = _matmul(base, base)
        e >>= 1
    out = acc
    _KERNEL_CACHE[key] = out
    return out


def verify_position_kernel(max_s: int = 6) -> int:
    """Check K[u][v] against the production riffle_step point-mass law."""
    checks = 0
    for s in range(1, max_s + 1):
        K = single_pass_kernel(s)
        for u in range(s):
            law = riffle_step(point_mass(tuple(range(s))), 0, s)
            # riffle_step returns a law over flat decks; extract the
            # new->old position map semantics: mass of "card u lands at v".
            landed = [Fraction(0)] * s
            for deck, mass in law.items():
                # deck[v] = old position of the card now at v
                for v in range(s):
                    if deck[v] == u:
                        landed[v] += mass
            for v in range(s):
                assert landed[v] == K[u][v], (s, u, v, landed[v], K[u][v])
                checks += 1
    return checks


# ---------------------------------------------------------------------------
# 2. Exact idealized membership chain
# ---------------------------------------------------------------------------

def _dest_map(sizes: Sequence[int], table: Sequence[Sequence[int]]):
    """dest(i, u) = destination pile of within-pile position u of pile i.

    route_fixed semantics (actions.py / measure_overlap_tv.route_law): the
    cells of row i are taken as CONSECUTIVE position blocks in table order.
    """
    p = len(sizes)
    maps = []
    for i in range(p):
        m = [0] * sizes[i]
        u = 0
        for j in range(p):
            for _ in range(table[i][j]):
                m[u] = j
                u += 1
        assert u == sizes[i]
        maps.append(tuple(m))
    return maps


def membership_chain(sizes: Sequence[int],
                     table: Sequence[Sequence[int]]
                     ) -> Tuple[Fraction, Fraction, Fraction]:
    """Idealized two-state membership chain under uniform positions.

    Returns ``(a, b, lam2)`` with
    ``a = P(same dest | same pile)``, ``b = P(same dest | diff piles)``
    and the chain's second eigenvalue ``lam2 = a - b`` (the per-round
    degree-2 contraction of the membership chain; the chain is
    [[a, 1-a], [b, 1-b]]).  Homogeneous tables only (equal sizes).
    """
    p = len(sizes)
    if p < 2:
        raise ValueError("need >= 2 piles")
    dests = _dest_map(sizes, table)
    # a_i: P(two uniform distinct positions of pile i -> same destination)
    a_vals: List[Fraction] = []
    for i in range(p):
        s = sizes[i]
        cells: Dict[int, int] = {}
        for j in dests[i]:
            cells[j] = cells.get(j, 0) + 1
        pairs_same = sum(c * (c - 1) for c in cells.values())
        a_vals.append(Fraction(pairs_same, s * (s - 1)) if s >= 2
                      else Fraction(0))
    # b_ij: P(independent uniform positions in piles i, j -> same dest)
    b_vals: List[Fraction] = []
    for i in range(p):
        cnti = [0] * p
        for x in dests[i]:
            cnti[x] += 1
        for j in range(i + 1, p):
            cntj = [0] * p
            for y in dests[j]:
                cntj[y] += 1
            same = sum(cnti[k] * cntj[k] for k in range(p))
            b_vals.append(Fraction(same, sizes[i] * sizes[j]))
    # Homogeneous input (equal sizes, identical table rows) gives one
    # number; heterogeneous tables are out of scope for this probe.
    if len(set(a_vals)) != 1 or len(set(b_vals)) != 1:
        raise ValueError("membership_chain expects a homogeneous table")
    a, b = a_vals[0], b_vals[0]
    return a, b, a - b


# ---------------------------------------------------------------------------
# 3. Exact cross-pile same-destination probability under r riffle passes
# ---------------------------------------------------------------------------

def cross_pile_same_dest(sizes: Sequence[int],
                         table: Sequence[Sequence[int]], r: int
                         ) -> Dict[str, object]:
    """Exact per-round P(same destination | different piles, positions).

    Two cards in different piles are riffled with INDEPENDENT noise, so
    after r passes their new positions are independent with the r-pass
    kernel rows.  For each pile pair (i, j) and position pair (u, v):

        P = sum_{u', v' : dest(i,u') = dest(j,v')} K_r[u][u'] K_r[v][v']

    computed exactly.  Reports the min/max over ALL (pair, position) and
    the uniform-position average per pile pair (positions uniform: the
    audit's idealized b = 1/10 analogue, now with the r-pass position law).
    """
    p = len(sizes)
    dests = _dest_map(sizes, table)
    out: Dict[str, object] = {"per_pair": {}}
    glob_min: Optional[Fraction] = None
    glob_max: Optional[Fraction] = None
    for i in range(p):
        Ki = position_kernel_pow(sizes[i], r)
        for j in range(i + 1, p):
            Kj = position_kernel_pow(sizes[j], r)
            # bucket kernel rows by destination: B[i][u][d] = mass to dest d
            bi = [[Fraction(0)] * p for _ in range(sizes[i])]
            for u in range(sizes[i]):
                for up in range(sizes[i]):
                    m = Ki[u][up]
                    if m:
                        bi[u][dests[i][up]] += m
            bj = [[Fraction(0)] * p for _ in range(sizes[j])]
            for v in range(sizes[j]):
                for vp in range(sizes[j]):
                    m = Kj[v][vp]
                    if m:
                        bj[v][dests[j][vp]] += m
            vals = [[Fraction(0)] * sizes[i] for _ in range(sizes[j])]
            total = Fraction(0)
            for u in range(sizes[i]):
                bu = bi[u]
                for v in range(sizes[j]):
                    bv = bj[v]
                    pr = sum(bu[d] * bv[d] for d in range(p))
                    vals[u][v] = pr
                    total += pr
            avg = Fraction(total, sizes[i] * sizes[j])
            flat = [vals[u][v] for u in range(sizes[i])
                    for v in range(sizes[j])]
            mn, mx = min(flat), max(flat)
            out["per_pair"][(i, j)] = {"min": mn, "max": mx, "avg": avg}
            glob_min = mn if glob_min is None else min(glob_min, mn)
            glob_max = mx if glob_max is None else max(glob_max, mx)
    out["global_min"] = glob_min
    out["global_max"] = glob_max
    return out


# ---------------------------------------------------------------------------
# 4. Exact TV decay at small instances
# ---------------------------------------------------------------------------

def tv_decay(n: int, p: int, r: int, t_max: int = 8,
             support_cap: int = 4_000_000) -> Dict[str, object]:
    """Exact full-deck TV trajectory + per-round decay ratios.

    Uses the measurement primitives (semantics cannot drift from the
    certificate tooling).  Returns the trajectory and the ratios
    rho_t = TV(t+1)/TV(t) where defined.
    """
    from calibrate_pair_coupling import exact_tv_trajectory
    sizes = tuple(n // p for _ in range(p))
    table = RT.balanced_overlap(sizes)
    traj = exact_tv_trajectory(n, sizes, table, r, t_max, support_cap,
                               lambda tr: False)
    ratios = [Fraction(traj[t + 1], traj[t]) if traj[t] else None
              for t in range(len(traj) - 1)]
    q = RT.finite_macro_q(sizes, r)
    return {"n": n, "p": p, "r": r, "tv": [str(x) for x in traj],
            "ratios": [str(x) for x in ratios if x is not None],
            "q": str(q), "one_minus_q": str(1 - q)}


# ---------------------------------------------------------------------------
# 5. Assembly estimate at the headline instance
# ---------------------------------------------------------------------------

def assembly_estimate(n: int = 500, eps: Fraction = Fraction(1, 1000)
                      ) -> Dict[str, object]:
    """Rounds/macros and canonical seconds under TV <= (n-1) gamma^(2t).

    UNITS: ``lam2 = a - b`` of the membership chain is the contraction per
    ROUTING ROUND (one [riffle + route] pass); a MACRO is two rounds
    (A->B, B->A), exactly as ``_overlap_plan_seconds`` and the coupling
    certificate's ``t`` count them.  So the per-macro factor is
    ``gamma**2`` and the bound reads ``TV <= (n-1) * gamma**(2t)``.

    gamma candidates: |lambda_2| of the idealized membership chain (the
    degree-2 contraction) and the coupling's 1-q at r=16 for comparison.
    Seconds via the interpreter-verified mirror ``_overlap_plan_seconds``
    (dense balanced table, p=10).
    """
    from experiments.human_shuffle.profile import load_profile
    profile = load_profile(os.path.join(
        REPO, "examples", "profiles", "reference_constant_time.json"))
    sizes = RT.balanced_sizes(n, profile.max_riffle_cards)
    table = RT.balanced_overlap(sizes)
    a, b, lam2 = membership_chain(sizes, table)
    gamma = abs(lam2)
    out: Dict[str, object] = {"sizes": sizes, "a": str(a), "b": str(b),
                              "lam2": str(lam2), "gamma_per_round": str(gamma)}
    # minimal ROUND count with (n-1) gamma^rounds <= eps
    t_rounds = 0
    bound = Fraction(n - 1)
    while bound > eps and t_rounds < 10_000:
        bound *= gamma
        t_rounds += 1
    out["t_min_rounds"] = t_rounds if bound <= eps else None
    # macros = ceil(rounds / 2) (a macro is two rounds)
    out["t_min_macros"] = -(-t_rounds // 2) if bound <= eps else None
    # coupling comparison at r=16 (the incumbent's r)
    q16 = RT.finite_macro_q(sizes, 16, table)
    qu = RT.round_down_q(q16)
    out["q16"] = str(q16)
    out["t_min_coupling_r16"] = RT.min_macros(n, qu, eps)
    # seconds for the chain estimate at a few r (route cost dominates at
    # small t; report the dense-table mirror)
    secs: Dict[str, object] = {}
    if out["t_min_macros"] is not None:
        for r in (8, 12, 16, 20):
            secs[r] = str(RT._overlap_plan_seconds(
                profile, n, sizes, table, r, out["t_min_macros"]))
    out["seconds_by_r"] = secs
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--skip-verify", action="store_true")
    ap.add_argument("--decay", action="store_true",
                    help="run the exact small-instance TV decay sweep")
    ap.add_argument("--cross", action="store_true",
                    help="run the exact cross-pile kernel sweep at p=10")
    ap.add_argument("--out", default=None)
    args = ap.parse_args()

    report: Dict[str, object] = {}
    if not args.skip_verify:
        report["kernel_checks"] = verify_position_kernel(6)
    sizes10 = tuple([50] * 10)
    table10 = RT.balanced_overlap(sizes10)
    a, b, lam2 = membership_chain(sizes10, table10)
    report["membership_10x50"] = {
        "a_same": str(a), "b_diff": str(b), "lam2": str(lam2),
        "float_lam2": float(lam2),
        "audit_expectation": "4/49, 1/10, -9/490"}
    report["assembly"] = assembly_estimate()
    if args.cross:
        cp = cross_pile_same_dest(sizes10, table10, 16)
        report["cross_pile_r16"] = {
            "global_min": str(cp["global_min"]),
            "global_max": str(cp["global_max"]),
            "avg_pair_0_1": str(cp["per_pair"][(0, 1)]["avg"]),
        }
    if args.decay:
        report["decay"] = [
            tv_decay(9, 3, 4), tv_decay(9, 3, 3), tv_decay(8, 2, 4),
            tv_decay(8, 2, 3),
        ]
    print(json.dumps(report, indent=1, default=str))
    if args.out:
        os.makedirs(os.path.dirname(args.out), exist_ok=True)
        with open(args.out, "w") as fh:
            json.dump(report, fh, indent=1, default=str)
    return 0


if __name__ == "__main__":
    sys.exit(main())