"""Full-deck routines using nearly equal piles, counted packets and no filler cards.

Paper proof and exact Python. See docs/planning/proof-strategies/2026-12-27-repeated-routes.md.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil
from typing import Tuple

from .actions import Action, PlanError, PlanExecution, interpret, join_actions, packet_actions, split_actions
from .observations import Table, common_pass_bound
from .probability import independent_chi2, sqrt_upper
from .profile import HumanProfile, load_profile
from .repeated_routes import repeated_chi2
from .routing import balanced_overlap, balanced_sizes
from .schedule import schedule, scheduling_options


@dataclass(frozen=True)
class EvenPiles:
    """One common pass count per pile, repeated before, between and after deals."""
    sizes: Tuple[int, ...]
    table: Table
    deals: int
    passes: int
    tv_upper: F

    def play(self, profile: HumanProfile) -> PlanExecution:
        """Deal one row at a time so at most twice the pile count needs space."""
        batch = [Action("riffle", (i, self.passes)) for i, s in enumerate(self.sizes) if s > 1]
        actions = split_actions(self.sizes) + batch
        actions += (packet_actions(self.table) + batch) * self.deals
        return interpret(profile, actions + join_actions(len(self.sizes)), sum(self.sizes))


def simple_rule(n: int, eps: F) -> EvenPiles:
    """Check the printed 50-card rule at this deck size and threshold."""
    if not 101 <= n <= 1000 or eps not in (F(1, 3), F(1, 10)):
        raise PlanError("the printed rule covers 101 to 1000 cards at 1/3 or 1/10")
    sizes = balanced_sizes(n, 50)
    table = balanced_overlap(sizes)
    deals = 2 + (n > 350) + (n > 850)
    passes = 11 if eps == F(1, 3) else 13
    ideal = sqrt_upper(repeated_chi2(table, deals)) / 2
    noise = sqrt_upper(independent_chi2(sizes * (deals + 1), passes)) / 2
    if ideal + noise > eps:
        raise PlanError("the printed rule failed the TV check")
    return EvenPiles(sizes, table, deals, passes, ideal + noise)


def plan_even(profile: HumanProfile, n: int, eps: F, max_deals: int = 4) -> Tuple[EvenPiles, PlanExecution]:
    """Choose the cheapest of 1..max_deals repeats with equal passes in every batch."""
    eps = F(eps)
    if not 0 < eps <= 1 or max_deals < 1 or n < 4 or not 2 <= profile.max_riffle_cards < n:
        raise PlanError("need at least four cards, 2 <= hand < deck, 0 < epsilon <= 1 and a positive deal limit")
    sizes = balanced_sizes(n, profile.max_riffle_cards)
    table = balanced_overlap(sizes)
    best = None
    for deals in range(1, max_deals + 1):
        ideal = sqrt_upper(repeated_chi2(table, deals)) / 2
        if ideal >= eps:
            continue
        passes, upper = common_pass_bound(sizes * (deals + 1), ideal, eps)
        plan = EvenPiles(sizes, table, deals, passes, upper)
        run = plan.play(profile)
        if best is None or run.total_seconds < best[1].total_seconds:
            best = plan, run
    if best is None:
        raise PlanError("no certified plan in this family within the deal limit")
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--unproved", required=True, action="store_true", help="accept evidence outside Lean")
    parser.add_argument("--profile", required=True)
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--epsilon", type=F, required=True)
    parser.add_argument("--simple", action="store_true", help="use the printed rule for hands of 50")
    parser.add_argument("--steps", action="store_true", help="show each physical cut, stack and riffle batch")
    scheduling_options(parser)
    args = parser.parse_args()
    try:
        profile = load_profile(args.profile)
        if args.players < 1 or args.handoff < 0:
            raise PlanError("need positive players and a nonnegative handoff time")
        if args.simple:
            plan = simple_rule(args.n, args.epsilon)
            run = plan.play(profile)
        else:
            plan, run = plan_even(profile, args.n, args.epsilon)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print("Full deck. Paper proof and exact Python, outside Lean. Independent GSR riffles and exact cuts.")
    print("Make these piles in order  ", *plan.sizes)
    print(f"Riffle each pile {plan.passes} times. Skip single cards. Do {plan.deals} packet deals in all.")
    print("Read each row from the top. Send the packets to new piles in order, earlier rows on top.")
    for i, row in enumerate(plan.table, 1):
        print(f"  Pile {i:>2}   ", *row)
    print(f"After each deal riffle each new pile {plan.passes} times. At the end stack in order.")
    print(f"Full TV at most {ceil(plan.tv_upper * 10**6) / 10**6:.6f}, target {args.epsilon}.")
    print(f"{run.profile_name} [{run.provenance}], {plan.passes * len(run.stochastic_indices)} riffles, "
          f"{run.total_seconds} s alone, up to {max(len(s.layout_after) for s in run.steps)} piles.")
    print("Seconds by operation  ", *(f"{k} {v}" for k, v in run.breakdown(profile).items() if v))
    if all(op in profile.costs_constant for op in ("riffle", "cut", "stack")):
        from .bounds import charged_cuts_time_lower_bound
        lower, _ = charged_cuts_time_lower_bound(profile, args.n, args.epsilon)
        if lower:
            print(f"Fixed scripts need at least {lower} s alone. "
                  f"Time factor at most {ceil(100 * run.total_seconds / lower) / 100:.2f}.")
    if args.steps:
        print(*run.plain_lines(), sep="\n")
    if args.players > 1:
        print(*schedule(run, args.players, args.handoff).instructions(), sep="\n")


if __name__ == "__main__":
    main()
