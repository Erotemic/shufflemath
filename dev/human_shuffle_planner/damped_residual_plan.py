#!/usr/bin/env python3
"""Cheaper routing plans: early riffle error is damped by the later rounds.

Proof: docs/planning/proof-strategies/2026-12-23-charged-cuts-and-damped-residual.md
section 2.  With c_k the ideal k-route bound (c_0 = 1) and D_j the TV error of
riffle phase j, a phase with k routes still to come contributes

    w_k D_j,   w_0 = 1,   w_k = min(1, 2 c_{k-1}).

The search uses floats; the returned plan is re-verified with exact rationals
and priced by the production interpreter.  Paper proof + exact Python, not Lean.

    python3 dev/human_shuffle_planner/damped_residual_plan.py --n 500
"""
import argparse
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT)]

from experiments.human_shuffle.actions import Action, interpret  # noqa: E402
from experiments.human_shuffle.plancherel import (  # noqa: E402
    RoutingBound, _final_stack_actions, _setup_cut_actions, balanced_sizes_p,
    d, sqrt_up)
from experiments.human_shuffle.profile import load_profile  # noqa: E402


def phase_error(sizes, passes):
    """TV error of riffling pile i passes[i] times (independent piles)."""
    keep = F(1)
    for s, r in zip(sizes, passes):
        keep *= 1 - (d(s, r) if r else F(1))
    return 1 - keep


def spread(sizes, total):
    """Split `total` passes as evenly as possible, larger piles first."""
    q, extra = divmod(total, len(sizes))
    out = [q] * len(sizes)
    for i in sorted(range(len(sizes)), key=lambda i: -sizes[i])[:extra]:
        out[i] += 1
    return tuple(out)


def weights(chain):
    """chain[k] = c_k; weights for phases with R, R-1, ..., 0 routes to come."""
    return [F(1) if k == 0 else min(F(1), 2 * chain[k - 1])
            for k in range(len(chain) - 1, -1, -1)]


def tv_bound(sizes, chain, phases):
    return chain[-1] + sum(w * phase_error(sizes, ph)
                           for w, ph in zip(weights(chain), phases))


def search(sizes, chain, eps, r_max=26):
    """Fewest total passes with tv_bound <= eps (float DP, exact recheck)."""
    if chain[-1] >= eps:
        return None
    p, t_max = len(sizes), len(sizes) * r_max
    err = [float(phase_error(sizes, spread(sizes, t))) for t in range(t_max + 1)]
    budget = float(eps - chain[-1]) * (1 - 1e-9)
    dp, back = {0: 0.0}, []
    for w in map(float, weights(chain)):
        new, choice = {}, {}
        for t, base in dp.items():
            for extra, e in enumerate(err):
                v = base + w * e
                if v <= budget and v < new.get(t + extra, 9.0):
                    new[t + extra], choice[t + extra] = v, extra
        dp = new
        back.append(choice)
    if not dp:
        return None
    t, phases = min(dp), []
    for choice in reversed(back):
        phases.append(spread(sizes, choice[t]))
        t -= choice[t]
    phases = tuple(reversed(phases))
    return phases if tv_bound(sizes, chain, phases) <= eps else None


def best_plan(profile, n, p, eps, routes):
    """(seconds, R, phases, tv_bound, actions) over the given route counts."""
    sizes = balanced_sizes_p(n, p)
    rb, chain, best = RoutingBound(sizes), [F(1)], None
    for R in range(1, max(routes) + 1):
        chain.append(min(F(1), sqrt_up(rb.chi2(R)) / 2))
        phases = search(sizes, chain, eps) if R in routes else None
        if phases is None:
            continue
        acts = list(_setup_cut_actions(sizes))
        for j, ph in enumerate(phases):
            if j:
                acts.append(Action("route_fixed", (rb.table,)))
            acts += [Action("riffle", (i, r)) for i, r in enumerate(ph) if r]
        acts += _final_stack_actions(p)
        sec = interpret(profile, acts, n, model="ideal").total_seconds
        if best is None or sec < best[0]:
            best = (sec, R, phases, tv_bound(sizes, chain, phases), tuple(acts))
    return best


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--n", type=int, default=500)
    ap.add_argument("--routes", type=int, nargs="+", default=[3, 4])
    ap.add_argument("--profile", default="reference_constant_time")
    a = ap.parse_args()
    prof = load_profile(str(ROOT / "examples/profiles" / f"{a.profile}.json"))
    p = -(-a.n // prof.max_riffle_cards)
    for eps in (F(1, 100), F(1, 1000)):
        b = best_plan(prof, a.n, p, eps, a.routes)
        if b is None:
            print(f"N={a.n} eps={eps}: not certified with routes {a.routes}")
            continue
        print(f"N={a.n} {a.profile} eps={eps}: U={float(b[0]):.2f}s R={b[1]} "
              f"passes/phase={[sum(x) for x in b[2]]} TV<={float(b[3]):.4e}",
              flush=True)


if __name__ == "__main__":
    main()
