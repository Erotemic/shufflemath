"""Shuffle for several ordered output piles, reserving the unused cards underneath.

Paper proofs in docs/planning/proof-strategies/2026-12-27-colored-draws.md
and 2026-12-27-pooled-draws.md. Independent GSR riffles and exact cuts.
"""
from __future__ import annotations

import argparse
import secrets
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, isqrt
from typing import NamedTuple, Optional, Tuple

from .actions import (Action, PlanError, PlanExecution, flat_deck, interpret, join_actions,
                      packet_actions, prefix_actions, split_actions)
from .observations import Table, common_pass_bound, sample_table
from .profile import HumanProfile, load_profile
from .routing import balanced_sizes
from .schedule import schedule, scheduling_options


class BalancedBatches(NamedTuple):
    """Arguments shared by balanced_actions and draw_certificate."""
    piles: int
    cell: int
    observed: int
    first: int
    middle: int
    last: int


@dataclass(frozen=True)
class OutputPlan:
    """The bound averages over fresh tables when the model uses them."""
    draws: int
    tv_upper: Fraction
    execution: PlanExecution
    table: Optional[Table] = None
    worst_seconds: Optional[Fraction] = None
    batches: Optional[BalancedBatches] = None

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


def balanced_actions(piles: int, cell: int, observed: int, first: int, middle: int, last: int):
    """Compile both routes into counted cuts and stacks, including the single reserve."""
    if min(cell, first, middle, last) < 1 or not 1 <= observed < piles:
        raise PlanError("need positive batches and cells, at least one output and a reserve")
    sizes = (piles * cell,) * piles
    full = (cell,) * piles
    final = (cell,) * observed + (cell * (piles - observed),)
    return (split_actions(sizes) + _batch(sizes, first) + packet_actions([full] * piles)
            + _batch(sizes, middle) + packet_actions([final] * piles)
            + _batch(sizes[:observed], last) + join_actions(observed + 1))


def balanced_outputs(profile: HumanProfile, n: int, draws: int, eps: Fraction,
                     max_passes: int = 16) -> Optional[OutputPlan]:
    """Cheapest certified equal-cell plan with common counts within each layer.

    Solve for one or two complete outputs covering the requested prefix.
    The cap on passes is a search parameter, not a necessary limit.
    """
    from .colored_draws import draw_certificate, high_degree_chi2, pair_chi2
    eps = Fraction(eps)
    if not 1 <= draws <= n or not 0 < eps <= 1 or max_passes < 1:
        raise PlanError("invalid draws, epsilon or search limit")
    best = None
    for p in range(2, min(isqrt(n), profile.max_storage_piles) + 1):
        cell, rem = divmod(n, p*p)
        s = p * cell
        observed = (draws + s - 1) // s
        if rem or s > profile.max_riffle_cards or observed > 2 or observed >= p:
            continue
        try:
            interpret(profile, balanced_actions(p, cell, observed, 1, 1, 1), n)
        except PlanError:
            continue
        if eps < 1 and high_degree_chi2(p, cell) + pair_chi2(p, cell, observed) >= 4 * eps**2:
            continue
        # Every riffle has the same price and the handling is independent of counts.
        found = None
        for first in range(1, max_passes + 1):
            for middle in range(1, max_passes + 1):
                for last in range(1, max_passes + 1):
                    count = p * (first + middle) + observed * last
                    if found and count > found[0]:
                        break
                    cert = draw_certificate(p, cell, observed, first, middle, last)
                    if cert.upper <= eps:
                        trial = count, cert.upper, first, middle, last
                        found = min(found, trial) if found else trial
                        break
                    if cert.ideal + cert.singles + cert.interaction >= eps:
                        break
        if found:
            _, upper, a, b, d = found
            batches = BalancedBatches(p, cell, observed, a, b, d)
            execution = interpret(profile, balanced_actions(*batches), n)
            if best is None or execution.total_seconds < best.execution.total_seconds:
                best = OutputPlan(draws, upper, execution, batches=batches)
    return best


def fixed_outputs(profile: HumanProfile, n: int, draws: int, eps: Fraction) -> OutputPlan:
    """Try the direct color bound, falling back to projection of a full-deck script."""
    from .two_sided import plan_two_sided

    direct = balanced_outputs(profile, n, draws, eps)
    if direct is not None:
        return direct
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
        profile = load_profile(args.profile)
        result = method(profile, args.n, args.draws, args.epsilon)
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
    elif result.batches:
        p, cell, outputs, first, middle, last = result.batches
        print("Fixed counts. Paper proof and exact Python. No external randomness.")
        print(f"Make {p} piles of {p*cell} cards. Riffle each {first} times.")
        print(f"From each send {cell} from the top to middle pile 1, then {cell} to pile 2, up to pile {p}.")
        target = "the output" if outputs == 1 else "each of two outputs"
        print(f"Riffle each middle pile {middle} times. From each send {cell} to {target}, then reserve the other {cell*(p-outputs)}.")
        print("Keep earlier packets above later ones throughout. Never reverse a packet.")
        print(f"Riffle each output {last} times. Stack in order, reserve at the bottom. Stop after {args.draws} draws.")
    else:
        print("Fixed script. Paper proof and Python with proved rounding.")
    print(f"{run.profile_name} [{run.provenance}], {result.passes} riffles, {run.total_seconds} s this run.")
    print(f"Joint TV at most {ceil(result.tv_upper * 1000000) / 1000000:.6f}, target {args.epsilon}.")
    if result.table is None and all(op in profile.costs_constant for op in ("riffle", "cut", "stack")):
        from .draws import draw_counts
        passes, cuts = draw_counts(args.n, profile.max_riffle_cards, args.draws, args.epsilon)
        prices = profile.costs_constant
        lower = passes * prices["riffle"] + cuts * (prices["cut"] + prices["stack"])
        if lower:
            print(f"One-player fixed scripts for these draws need at least {lower} s. "
                  f"Time factor at most {ceil(100 * run.total_seconds / lower) / 100:.2f}.")
    if args.steps:
        print(*run.plain_lines(), sep="\n")
    if args.players > 1:
        print(*schedule(run, args.players, args.handoff).instructions(), sep="\n")


if __name__ == "__main__":
    main()
