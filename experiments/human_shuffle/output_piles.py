"""Shuffle for several ordered output piles, reserving the unused cards underneath.

Paper proof plus exact Python. See docs/planning/proof-strategies/2026-12-27-pooled-draws.md.
"""
from __future__ import annotations

import argparse
import secrets
from dataclasses import dataclass
from fractions import Fraction
from math import ceil
from typing import Optional, Tuple

from .actions import (Action, PlanError, PlanExecution, flat_deck, interpret, join_actions,
                      packet_actions, prefix_actions, split_actions)
from .observations import Table, common_pass_bound, sample_table
from .profile import HumanProfile, load_profile
from .routing import balanced_sizes
from .schedule import schedule, scheduling_options


@dataclass(frozen=True)
class OutputPlan:
    """The bound averages over fresh tables when the model uses them."""
    draws: int
    tv_upper: Fraction
    execution: PlanExecution
    table: Optional[Table] = None
    worst_seconds: Optional[Fraction] = None

    @property
    def passes(self):
        return sum(s.action.args[1] for s in self.execution.steps if s.action.kind == "riffle")


def _batch(sizes, r):
    return [Action("riffle", (i, r)) for i, size in enumerate(sizes) if size > 1]


def sampled_outputs(profile: HumanProfile, n: int, draws: int, eps: Fraction) -> OutputPlan:
    """Generate one playable realization. Never select a table by its cost or convenience."""
    if not profile.randomized_counts_enabled:
        raise PlanError("enable randomized_counts_enabled to use an external random table")
    if not 1 <= draws <= n or profile.max_riffle_cards < 2:
        raise PlanError("need 1 <= draws <= deck size and capacity >= 2")
    sources = balanced_sizes(n, profile.max_riffle_cards)
    outputs = balanced_sizes(draws, profile.max_riffle_cards)
    columns = outputs + ((n - draws,) if draws < n else ())
    # Check capacity for every possible table before sampling. A retry can bias the law.
    if min(n, len(sources) + len(columns)) > profile.max_storage_piles:
        raise PlanError("insufficient table space for the all-realizations storage bound")
    if profile.max_stack_cards is not None and n > profile.max_stack_cards:
        raise PlanError("stack limit too small for the final deck")
    prices = profile.costs_constant
    operations = ("riffle", "cut", "stack", "move_chunk", "sample_counts")
    if not all(op in prices for op in operations):
        raise PlanError("all-realizations price bound needs constant prices including sample_counts")
    sizes = tuple(s for s in sources + outputs if s > 1)
    r, upper = common_pass_bound(sizes, Fraction(0), Fraction(eps))
    # Each nonzero cell yields one packet. The first needs no carry.
    packets = min(n, len(sources) * len(columns))
    worst = (prices["sample_counts"] + len(sizes) * r * prices["riffle"] +
             (packets - 1) * (prices["cut"] + prices["stack"] + prices["move_chunk"]))
    table = sample_table(sources, columns, secrets.randbelow)
    actions = ([Action("sample_counts", ())] + split_actions(sources) + _batch(sources, r)
               + packet_actions(table) + _batch(outputs, r) + join_actions(len(columns)))
    run = interpret(profile, actions, n, model="randomized_counts")
    return OutputPlan(draws, upper, run, table, worst)


def _signature(run, draws):
    """Identity labels at observed outputs and ordered inputs of all riffles."""
    return (flat_deck(run.final_layout)[:draws],
            tuple((s.layout_before[s.action.args[0]], s.action.args[1])
                  for s in run.steps if s.action.kind == "riffle"))


def project_prefix(profile: HumanProfile, full: PlanExecution, draws: int) -> PlanExecution:
    """Remove irrelevant riffles. Try collecting all unused final columns as one reserve."""
    if full.model != "ideal":
        raise PlanError("projection requires a fixed script")
    actions = prefix_actions(full, draws)
    run = interpret(profile, actions, full.n)
    last = next((i for i in reversed(range(len(actions))) if actions[i].kind == "route_fixed"), None)
    if last is None:
        return run
    table, = actions[last].args
    suffix = actions[last + 1:]
    p = len(table[0])
    if suffix[-(p - 1):] != tuple(join_actions(p)):
        return run
    sizes = list(map(sum, zip(*table)))
    stop = next(i for i in range(1, p + 1) if sum(sizes[:i]) >= draws)
    if stop >= p - 1:
        return run
    reduced = [(*row[:stop], sum(row[stop:])) for row in table]
    trial = (*actions[:last], *packet_actions(reduced), *suffix[:1-p], *join_actions(stop + 1))
    try:
        cheaper = interpret(profile, trial, full.n)
    except PlanError:
        return run
    if cheaper.total_seconds < run.total_seconds and _signature(cheaper, draws) == _signature(run, draws):
        return cheaper
    return run


def fixed_outputs(profile: HumanProfile, n: int, draws: int, eps: Fraction) -> OutputPlan:
    """Project a full-deck two-sided certificate. Charge the remaining handling."""
    from .two_sided import plan_two_sided

    if not 1 <= draws <= n or not 0 < eps <= 1:
        raise PlanError("need 1 <= draws <= deck size and 0 < epsilon <= 1")
    answer = plan_two_sided(profile, n, eps)
    if answer is None:
        raise PlanError("no two-sided plan for this deck and threshold")
    _, upper, actions, _ = answer
    full = interpret(profile, actions, n)
    run = project_prefix(profile, full, draws)
    return OutputPlan(draws, upper, run)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--unproved", required=True, action="store_true", help="accept evidence outside Lean")
    parser.add_argument("--profile", required=True)
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--draws", type=int, required=True)
    parser.add_argument("--epsilon", type=Fraction, required=True)
    parser.add_argument("--sample-counts", action="store_true", help="use one new private random table")
    parser.add_argument("--steps", action="store_true")
    scheduling_options(parser)
    args = parser.parse_args()
    if args.players < 1 or args.handoff < 0:
        parser.error("need positive players and nonnegative handoff time")
    try:
        method = sampled_outputs if args.sample_counts else fixed_outputs
        result = method(load_profile(args.profile), args.n, args.draws, args.epsilon)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    run = result.execution
    print(f"Outside Lean. Independent GSR riffles. Only the first {args.draws} of {args.n} in order.")
    if result.table is not None:
        print("Paper proof + exact Python. Use these instructions ONCE. Keep the random table private.")
        print("TV averages over fresh tables. Reusing or choosing a table invalidates the bound.")
        print("Packets from the top of each source, in output order" +
              (" with the reserve last." if args.draws < args.n else "."))
        for i, row in enumerate(result.table, 1):
            print(f"Source {i}   " + "  ".join(map(str, row)))
        print(f"At most {result.worst_seconds} s for any table, including consultation.")
    else:
        print("Fixed script. Paper proof and Python with proved rounding.")
    print(f"{run.profile_name} [{run.provenance}], {result.passes} riffles, {run.total_seconds} s this run.")
    print(f"Joint TV at most {ceil(result.tv_upper * 1000000) / 1000000:.6f}, target {args.epsilon}.")
    if args.steps:
        print(*run.plain_lines(), sep="\n")
    if args.players > 1:
        print(*schedule(run, args.players, args.handoff).instructions(), sep="\n")


if __name__ == "__main__":
    main()
