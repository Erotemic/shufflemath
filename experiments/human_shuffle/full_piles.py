"""Two full piles that exchange half their cards on every route: plans certified by degree.

The numbers do not depend on prices.  ``dev/human_shuffle_planner/two_full_piles.py`` computes them; the proof is in
docs/planning/proof-strategies/2026-12-26-two-full-piles.md.  Status: paper proof + Python with proved rounding, Lean pending.
"""
from __future__ import annotations

from fractions import Fraction as F

from .actions import Action, PlanError, interpret, join_actions, split_actions

CAP = 50
# Phase counts for A and B, then full-deck TV in millionths rounded up.
_BOUNDS = (
    # phases                               99    100
    (((7, 7), (10, 10), (7, 7)),          6650, 7560),
    (((7, 7), (11, 10), (7, 7)),          4990, 4750),
    (((7, 7), (8, 8), (8, 8), (7, 6)),     890,  928),
    (((7, 7), (8, 8), (8, 8), (7, 7)),     589,  573),
    (((7, 7), (10, 10), (10, 10), (7, 7)),  91,   65),
)
PLANS = {
    n: tuple((passes, F(bounds[i], 10 ** 6)) for passes, *bounds in _BOUNDS)
    for i, n in enumerate((99, 100))
}


def full_pile_deal(n: int):
    """Pile sizes and source-by-destination counts used in every certified phase change."""
    if n not in PLANS:
        raise ValueError("no full-piles certificate for this size")
    half = CAP // 2
    return (CAP, n - CAP), ((half, half), (half, n - CAP - half))


def plan_full_piles(profile, n: int, eps: F, *, below=None):
    """Cheapest of the plans above (cost, tv_upper, actions, notes) that costs less than ``below``, or None."""
    if profile.max_riffle_cards < CAP or n not in PLANS:
        return None
    sizes, table = full_pile_deal(n)
    best = None
    for passes, tv in PLANS[n]:
        if tv > eps:
            continue
        acts = list(split_actions(sizes))
        for j, (r, q) in enumerate(passes):
            acts += [Action("route_fixed", (table,))] * (j > 0) + [Action("riffle", (0, r)), Action("riffle", (1, q))]
        acts += join_actions(2)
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
