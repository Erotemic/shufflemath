"""Plans for clumpy riffles: deal evenly between piles and riffle every pile well.

TV <= distance of the plan with perfect piles + the errors of all pile shuffles, since perfect piles can be put back one at
a time, the last first.  An error counts as far as the later phases, by then perfect, do not undo it (:func:`_rules`).
Piles: :func:`clumpy.coupled`.  Dealing: the ideal chains of ``two_sided.py``.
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


def _rules(sizes, table, active: int, routes: int):
    """{(pile, later routes): rule}: places of the pile with the chance that an exchange there outlives the later phases.

    Two places that go to the same riffled pile are forgotten there.  ``apart[a][b]``: chance that two cards at random
    places of piles a and b never meet in one.
    """
    piles = range(len(sizes))
    apart = [[F(a != b or a >= active) for b in piles] for a in piles]
    out = {}
    for later in range(1, routes + 1):
        for i in range(active):
            blocks, start = [], 0
            for v in piles:
                blocks.append((v, range(start, start + table[i][v])))
                start += table[i][v]
            rule, before = [], []
            for v, places in sorted(blocks, key=lambda b: -len(b[1])):
                for x in places:
                    rule.append((x, sum(apart[u][v] for u in before) / len(before) if before else F(0)))
                    before.append(v)
            out[i, later] = tuple(rule)
        apart = [[_meet(sizes, table, active, apart, a, b) for b in piles] for a in piles]
    return out


def _meet(sizes, table, active, apart, a, b):
    if a == b:                      # a resting pile moves on as one block
        return F(0) if a < active else max(apart[v][v] for v in range(len(sizes)) if table[a][v])
    return sum(F(table[a][u] * table[b][v], sizes[a] * sizes[b]) * apart[u][v]
               for u in range(len(sizes)) for v in range(len(sizes)))


def _phases(sizes, table, active: int, stay: F, room: F, routes: int) -> Optional[Tuple[List[List[int]], F]]:
    """Few passes for the riffled piles in every phase, errors adding up to at most ``room``; and their sum."""
    share = room / ((routes + 1) * active)
    rules = _rules(sizes, table, active, routes)
    rows = {}                       # (pile, later routes): bounds after 0, 1, ... passes
    for s in set(sizes[:active]):
        mine = [key for key in rules if sizes[key[0]] == s]
        distinct = tuple(dict.fromkeys(rules[key] for key in mine))
        found = coupled(s, stay, share / 4, rules=distinct)
        if not found:
            return None
        plain = (F(1), *found[0])
        for i in range(active):
            if sizes[i] == s:
                rows[i, 0] = plain
        for key in mine:
            rows[key] = tuple(map(min, plain, (F(1), *found[1 + distinct.index(rules[key])])))

    def passes(level):
        r = {key: next((k for k, x in enumerate(row) if x <= level), None) for key, row in rows.items()}
        return None if None in r.values() or sum(rows[key][k] for key, k in r.items()) > room else r
    low, best = share, passes(share)
    if best is None:
        return None
    high = room
    for _ in range(30):             # the largest common level that fits
        level = (low + high) / 2
        r = passes(level)
        if r is None:
            high = level
        else:
            low, best = level, r
    used = sum(rows[key][k] for key, k in best.items())
    for key in sorted(best, key=lambda key: rows[key][best[key] - 1]):
        more = rows[key][best[key] - 1] - rows[key][best[key]]
        if best[key] > 1 and used + more <= room:
            best[key], used = best[key] - 1, used + more
    return [[best[i, routes - j] for i in range(active)] for j in range(routes + 1)], used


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
            found = _phases(sizes, table, active, stay, eps - chain, routes) if chain < eps else None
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
