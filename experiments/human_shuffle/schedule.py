"""Schedule disjoint riffle jobs between serial handling steps of a validated script."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import groupby
from math import ceil, gcd, lcm
from typing import Tuple

from .actions import PlanExecution


@dataclass(frozen=True)
class Round:
    first: int
    last: int
    assignments: Tuple[Tuple[int, ...], ...]  # zero-based pile numbers, dealer first
    shuffle: F
    handling: F
    lower: F


@dataclass(frozen=True)
class Schedule:
    rounds: Tuple[Round, ...]
    serial_handling: F
    players: int

    @property
    def seconds(self):
        return self.serial_handling + sum(r.shuffle + r.handling for r in self.rounds)

    @property
    def lower(self):
        return self.serial_handling + sum(r.lower for r in self.rounds)

    def instructions(self, *, checked=False):
        if checked:
            yield "Lean checked the pile assignments and elapsed time for this plan. Player 1 deals."
        else:
            yield "Parallel timing by paper proof and exact Python, outside Lean. Player 1 deals."
        yield (f"{self.seconds} s with {self.players} players, including {self.serial_handling} s of original handling "
               f"and {sum(r.handling for r in self.rounds)} s for handoffs.")
        if not checked:
            yield f"Any assignment for this script with the same handling breaks needs at least {self.lower} s."
        yield "Return piles to their numbered places before the next handling step."
        for r in self.rounds:
            if len(r.assignments) < 2:
                continue
            yield f"Steps {r.first + 1} to {r.last + 1} together, {r.shuffle + r.handling} s including handoffs."
            for i, piles in enumerate(r.assignments, 1):
                yield f"  Player {i} takes " + ", ".join(f"pile {j + 1}" for j in piles)


def _round(steps, players, handoff):
    durations = {}
    for step in steps:
        pile = step.action.args[0]
        durations[pile] = durations.get(pile, F(0)) + step.seconds
    jobs = sorted(durations, key=lambda j: (-durations[j], j))
    n = len(jobs)
    k = min(n, players)
    total = sum(durations.values())
    first, last = steps[0].index, steps[-1].index
    if k == 1:
        return Round(first, last, (tuple(jobs),), total, F(0), total)

    # Each player's load is a multiple of this common time unit. Only
    # round the parallel work, since handoffs are priced independently.
    unit = F(gcd(*(t.numerator for t in durations.values())),
             lcm(*(t.denominator for t in durations.values())))

    def load_bound(work, workers):
        return unit * ceil(work / (workers * unit)) if unit else F(0)

    # At least ceil(i/k) of the i longest jobs land on a single player.
    base = max(load_bound(total, k), max((i // k + 1) * durations[j] for i, j in enumerate(jobs)))
    # If d piles leave the dealer, even the cheapest n-d dealer jobs and
    # cheapest d helper jobs must fit. Handoffs serialize outside the shuffle.
    small = [F(0)]
    for j in reversed(jobs):
        small.append(small[-1] + durations[j])
    lower = min(d * handoff + max(base, small[n-d], load_bound(small[d], k - 1)) for d in range(n))
    best = Round(first, last, (tuple(jobs),), total, F(0), lower)

    def consider(groups):
        nonlocal best
        groups = tuple(tuple(group) for group in groups if group)
        work = max(sum(durations[i] for i in group) for group in groups)
        cost = (n - len(groups[0])) * handoff
        if cost + work < best.shuffle + best.handling:
            best = Round(first, last, groups, work, cost, lower)

    # Try d shortest jobs on helpers, assigning each to the earliest free
    # helper. Equal jobs are optimally balanced for each value of d.
    for d in range(1, n):
        if handoff * d + base >= best.shuffle + best.handling:
            break
        groups = [[] for _ in range(min(d, k - 1))]
        loads = [F(0)] * len(groups)
        for j in jobs[n-d:]:
            i = min(range(len(groups)), key=loads.__getitem__)
            groups[i].append(j)
            loads[i] += durations[j]
        consider([jobs[:n-d], *groups])

    # For mixed sizes also balance the whole batch, making the busiest
    # player by pile count the dealer to save handoffs.
    groups = [[] for _ in range(k)]
    loads = [F(0)] * k
    for j in jobs:
        i = min(range(k), key=loads.__getitem__)
        groups[i].append(j)
        loads[i] += durations[j]
    consider(sorted(groups, key=len, reverse=True))
    return best


def schedule(run: PlanExecution, players: int, handoff: F = F(0)) -> Schedule:
    """Players share a profile. Charge one serial round trip for each delegated pile."""
    if players < 1 or handoff < 0:
        raise ValueError("need at least one player and nonnegative handoff time")
    rounds, serial = [], F(0)
    for riffles, block in groupby(run.steps, key=lambda s: s.action.kind == "riffle"):
        if riffles:
            rounds.append(_round(tuple(block), players, F(handoff)))
        else:
            serial += sum(s.seconds for s in block)
    return Schedule(tuple(rounds), serial, players)


def scheduling_options(parser):
    parser.add_argument("--players", type=int, default=1, help="players including the dealer, with equal handling profiles")
    parser.add_argument("--handoff", type=F, default=F(0), help="serial seconds per delegated pile, round trip")
