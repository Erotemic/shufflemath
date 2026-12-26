"""Plans for clumpy riffles: deal evenly between piles and riffle every pile well.

TV <= distance of the plan with perfect piles + the distances of all pile shuffles from uniform, since perfect piles can be
put back one at a time.  Piles: :func:`clumpy.coupled`.  Dealing: the ideal chains of ``two_sided.py``.
"""
from __future__ import annotations

from fractions import Fraction as F
from typing import List, Optional, Tuple

from ..literature_model_checks import chain as exchange_chain
from .actions import Action, PlanError, interpret
from .clumpy import MAX_PILE, coupled
from .plancherel import RoutingBound
from .routing import _final_stack_actions, _setup_cut_actions
from .two_sided import _layouts

MOST_ROUTES = 12


def _phases(piles, stay: F, room: F, count: int) -> Optional[Tuple[List[List[int]], F]]:
    """Few passes over ``piles`` in each of ``count`` phases, distances adding up to at most ``room``; and their sum."""
    share = room / (count * len(piles))
    rows = {s: (F(1), *coupled(s, stay, share)) for s in set(piles)}
    r = {s: next((k for k, tv in enumerate(row) if tv <= share), None) for s, row in rows.items()}
    if None in r.values():
        return None
    phases = [[r[s] for s in piles] for _ in range(count)]
    used = count * sum(rows[s][r[s]] for s in piles)
    for phase in phases:
        for i, s in enumerate(piles):
            more = rows[s][phase[i] - 1] - rows[s][phase[i]]
            if used + more <= room:
                phase[i], used = phase[i] - 1, used + more
    return phases, used


def _candidates(n: int, cap: int):
    """(sizes, table, riffled piles, distance after 0, 1, ... routes)."""
    if n <= cap:
        yield (n,), (), 1, [F(0)]
        return
    for sizes, table, active in _layouts(n, cap):
        if len(sizes) == 2:
            ideal = exchange_chain(n, min(sizes), table[0][1], MOST_ROUTES)
        else:
            bound = RoutingBound(sizes, table)
            ideal = [F(1)] + [bound.tv("F" * R) for R in range(1, MOST_ROUTES + 1)]
        yield sizes, table, active, ideal


def plan_clumpy(profile, n: int, eps: F, stay: F) -> Optional[Tuple[F, F, Tuple[Action, ...], Tuple[str, ...]]]:
    """Planner candidate (cost, tv_upper, actions, notes) or None."""
    best = None
    for sizes, table, active, ideal in _candidates(n, min(profile.max_riffle_cards, MAX_PILE)):
        for routes, chain in enumerate(ideal):
            found = _phases(sizes[:active], stay, eps - chain, routes + 1) if chain < eps else None
            if found is None:
                continue
            acts = list(_setup_cut_actions(sizes))
            for j, phase in enumerate(found[0]):
                acts += [Action("route_fixed", (table,))] * (j > 0) + [Action("riffle", (i, r)) for i, r in enumerate(phase)]
            acts += _final_stack_actions(len(sizes))
            try:
                seconds = interpret(profile, acts, n, model="ideal").total_seconds
            except PlanError:
                continue
            if best is None or seconds < best[0]:
                best = seconds, chain + found[1], tuple(acts), (
                    f"clumpy riffles: piles {sizes}, {routes} routes, passes/phase={[sum(x) for x in found[0]]}; paper proof + "
                    "Python in doubles, margin for rounding (experiments/human_shuffle/clumpy_plans.py), Lean pending",)
            if chain * 100 < eps:
                break
    return best
