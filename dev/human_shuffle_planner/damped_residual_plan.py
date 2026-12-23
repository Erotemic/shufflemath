#!/usr/bin/env python3
"""Cheaper routing plans: early riffle error is damped by the later rounds.

Proof: docs/planning/proof-strategies/2026-12-23-charged-cuts-and-damped-residual.md
section 2.  With c_k the ideal k-route bound (c_0 = 1) and D_j the TV error of
riffle phase j, a phase with k routes still to come contributes

    w_k D_j,   w_0 = 1,   w_k = min(1, 2 c_{k-1}).

The core search lives in experiments/human_shuffle/plancherel.py (used by the
production planner); this script keeps the standalone CLI over a fixed pile
count and route list.  The search uses floats; returned plans are re-verified
with exact rationals and priced by the production interpreter.  The bound is
the weightedTelescope product form (Shufflemath/Perturbation.lean).  Paper
proof + exact Python for the search, not Lean.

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
    RoutingBound, _damped_search, _damped_tv_bound, _damped_weights,
    _phase_error, _spread, _final_stack_actions, _setup_cut_actions,
    balanced_sizes_p, d, sqrt_up,
)
from experiments.human_shuffle.profile import load_profile  # noqa: E402

# Stable names kept for tests and notes: the library functions are the
# single source of truth for the damped-residual arithmetic.
phase_error = _phase_error
spread = _spread
weights = _damped_weights
tv_bound = _damped_tv_bound


def search(sizes, chain, eps, r_max=26):
    return _damped_search(sizes, chain, eps, r_max)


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