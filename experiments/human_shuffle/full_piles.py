"""Two full piles that exchange half their cards on every route: plans certified by degree.

The numbers do not depend on prices.  ``dev/human_shuffle_planner/two_full_piles.py`` computes them; the proof is in
docs/planning/proof-strategies/2026-12-26-two-full-piles.md.  Status: paper proof + Python with proved rounding, Lean pending.
"""
from __future__ import annotations

from fractions import Fraction as F

from .actions import Action, PlanError, interpret
from .routing import _final_stack_actions, _setup_cut_actions

CAP = 50
# deck: (passes of the first and the second pile, phase by phase; bound for the TV, rounded up)
PLANS = {
    99: ((((7, 7), (11, 10), (7, 7)), F(958, 10 ** 5)), (((7, 7), (10, 10), (10, 10), (7, 7)), F(729, 10 ** 6))),
    100: ((((7, 7), (11, 10), (7, 7)), F(975, 10 ** 5)), (((7, 7), (10, 10), (10, 10), (7, 7)), F(761, 10 ** 6))),
}


def plan_full_piles(profile, n: int, eps: F, *, below=None):
    """Cheapest of the plans above (cost, tv_upper, actions, notes) that costs less than ``below``, or None."""
    if profile.max_riffle_cards != CAP or n not in PLANS:
        return None
    sizes, best = (CAP, n - CAP), None
    half = CAP // 2
    table = ((half, half), (half, n - CAP - half))
    for passes, tv in PLANS[n]:
        if tv > eps:
            continue
        acts = list(_setup_cut_actions(sizes))
        for j, (r, q) in enumerate(passes):
            acts += [Action("route_fixed", (table,))] * (j > 0) + [Action("riffle", (0, r)), Action("riffle", (1, q))]
        acts += _final_stack_actions(2)
        try:
            cost = interpret(profile, acts, n, model="ideal").total_seconds
        except PlanError:
            continue
        if below is None or cost < below:
            below = cost
            best = cost, tv, tuple(acts), (
                f"full piles certificate, by degree: piles={sizes}, routes={'F' * (len(passes) - 1)}, "
                f"passes/phase={[r + q for r, q in passes]}; TV<={float(tv):.4e} <= eps; paper proof + Python with "
                "proved rounding (experiments/human_shuffle/full_piles.py), Lean pending — NOT machine-checked",)
    return best
