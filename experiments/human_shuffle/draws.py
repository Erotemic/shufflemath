"""Shuffle for the first k ordered draws from a large deck.

Paper proof and exact Python, outside the Lean catalogue. See
docs/planning/proof-strategies/2026-12-27-pooled-draws.md and
docs/planning/proof-strategies/2026-12-27-recursive-pools.md.
Run with python3 -m experiments.human_shuffle.draws --help.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import ceil, comb, perm
from typing import Iterator, Optional, Tuple, Union

from .actions import Action, PlanError, PlanExecution, interpret
from .bounds import coin_passes
from .cut_obstructions import allocation_cuts
from .profile import HumanProfile, load_profile
from .observations import common_pass_bound
from .pool_bounds import merge_seconds, queried_pass_bound
from .probability import sqrt_upper
from .routing import balanced_sizes


@dataclass(frozen=True)
class Pool:
    """Shuffle the top 'take' cards from each child together.

    Each (child, take) is a disjoint part of the original deck. An integer
    child means a single pile to riffle. A Pool child contributes from its
    shuffled packet. Every child leaves some cards in reserve.
    """
    packets: Tuple[Tuple[Union[int, Pool], int], ...]

    def __post_init__(self):
        if len(self.packets) < 2:
            raise ValueError("a pool needs at least two packets")
        for child, take in self.packets:
            if not 0 < take < _cards(child) or take > _size(child):
                raise ValueError("packet must fit the shuffled pile and leave a reserve")


Node = Union[int, Pool]


def _cards(node: Node) -> int:
    """Number of original cards, including the reserve."""
    return node if isinstance(node, int) else sum(_cards(c) for c, _ in node.packets)


def _size(node: Node) -> int:
    """Number of cards riffled together at this step."""
    return node if isinstance(node, int) else sum(t for _, t in node.packets)


def balanced_pool(n: int, cap: int, groups: int = 1) -> Pool:
    """Near-equal source piles, pooled directly or in equal groups first."""
    sizes = balanced_sizes(n, cap)
    if groups < 1 or len(sizes) % groups or len(sizes) // groups < 2:
        raise ValueError("groups must divide the pile count with at least two piles per group")
    width = len(sizes) // groups
    take = min(cap // width, min(sizes) - 1)
    pools = [Pool(tuple((s, take) for s in sizes[i:i + width]))
             for i in range(0, len(sizes), width)]
    if groups == 1:
        return pools[0]
    return Pool(tuple((p, min(cap // groups, _size(p))) for p in pools))


def recursive_pool(n: int, cap: int, width: int = 2) -> Node:
    """Halve until at most width hands suffice, then pool those hands directly."""
    if n < 2 or not 2 <= width <= cap or cap < 4:
        raise ValueError("need n >= 2, capacity >= 4 and 2 <= width <= capacity")
    if n <= cap:
        return n
    if n <= width * cap:
        return balanced_pool(n, cap)
    a = n // 2
    left = recursive_pool(a, cap, width)
    right = recursive_pool(n-a, cap, width)
    take = min(cap // 2, _size(left), _size(right))
    return Pool(((left, take), (right, take)))


def pool_chi2(pool: Node, draws: int) -> Fraction:
    """Exact ordered-prefix chi-square divergence for ideal local shuffles."""
    if not 1 <= draws <= _size(pool):
        raise ValueError("draws must fit the shuffled packet")

    @lru_cache(maxsize=None)
    def moments(node: Node, limit: int):
        if isinstance(node, int):
            return (Fraction(1),) * (limit+1)
        (first, size), *rest = node.packets
        population = _cards(first)
        row = moments(first, min(size, limit))
        # Consecutive packets can be grouped for counting without any
        # extra physical shuffles. Each child is queried in random order.
        for child, take in rest:
            b = _cards(child)
            row = merge_seconds(population, b, size, take, row,
                                moments(child, min(take, limit)), min(size+take, limit))
            population += b
            size += take
        return row

    return moments(pool, draws)[draws] - 1


def _levels(root: Node):
    row = [root]
    while row:
        yield tuple(map(_size, row))
        row = [child for node in row if isinstance(node, Pool) for child, _ in node.packets]


def uniform_pool_tv(pool: Pool, draws: int) -> Fraction:
    """Exact ordered-prefix TV if each local shuffle is uniform.

    Row d groups the d-subsets of the original cards by their likelihood
    ratio to a uniform d-subset. The value is the number of such subsets.
    Zero ratios can be omitted because TV is the sum of positive excesses.
    """
    if not 1 <= draws <= _size(pool):
        raise ValueError(f"draws must be between 1 and the final pool size {_size(pool)}")

    @lru_cache(maxsize=None)
    def rows(node: Node, limit: int):
        if isinstance(node, int):
            return [{Fraction(1): comb(node, d)} for d in range(limit + 1)]
        table = [{Fraction(1): 1}]
        total = 0
        for child, take in node.packets:
            population = _cards(child)
            total += take
            new = [Counter() for _ in range(min(limit, total) + 1)]
            for j, row in enumerate(rows(child, min(take, limit))):
                weight = Fraction(comb(take, j), comb(population, j))
                for d, previous in enumerate(table[:limit - j + 1]):
                    for x, a in previous.items():
                        for y, b in row.items():
                            new[d + j][x * y * weight] += a * b
            table = new
        n = _cards(node)
        return [{x * Fraction(comb(n, d), comb(total, d)): a for x, a in row.items()}
                for d, row in enumerate(table)]

    excess = sum(((x - 1) * a for x, a in rows(pool, draws)[draws].items() if x > 1), Fraction())
    return excess / comb(_cards(pool), draws)


def _steps(node: Node, pos: int, keep: int, passes: int) -> Iterator[Action]:
    """Replace one stack by a packet and a reserve."""
    if isinstance(node, Pool):
        for i, (child, take) in enumerate(node.packets):
            # The previous packet and reserve precede the unprocessed cards.
            at = pos + (2 if i else 0)
            if i + 1 < len(node.packets):
                yield Action("cut", (at, _cards(child)))
            yield from _steps(child, at, take, passes)
            if i:
                yield Action("move", (at, pos + 1))
                yield Action("stack", (pos, pos + 1))
                yield Action("stack", (pos + 1, pos + 2))
    yield Action("riffle", (pos, passes))
    if keep < _size(node):
        yield Action("cut", (pos, keep))
        if isinstance(node, Pool):
            yield Action("stack", (pos + 1, pos + 2))


def draw_counts(n: int, cap: int, draws: int, eps: Fraction) -> Tuple[int, int]:
    """Necessary passes and cuts for *any* fixed GSR script with this ordered prefix.

    Trace the observed places backwards. A pass adds at most cap - 1 possible
    sources. In the forward direction each cut creates at most one new block
    of cards that have never been riffled.
    """
    eps = Fraction(eps)
    if not (1 <= draws <= n and cap >= 2 and 0 < eps <= 1):
        raise ValueError("need 1 <= draws <= n, cap >= 2 and 0 < epsilon <= 1")
    cap = min(cap, n)
    if eps >= 1 - Fraction(1, perm(n, draws)):
        return 0, 0
    passes = coin_passes(perm(n, draws), cap, eps)
    cuts = allocation_cuts(n, cap, draws, eps)
    for k in range(1, draws + 1):
        target = ceil((1 - eps) * comb(n, k))
        lo, hi = k, n
        while lo < hi:
            mid = (lo + hi) // 2
            if comb(mid, k) < target:
                lo = mid + 1
            else:
                hi = mid
        passes = max(passes, (lo - k + cap - 2) // (cap - 1))
        # A never-riffled card in an observed place would force TV >= 1 - 1/n.
        touched = lo if eps < 1 - Fraction(1, n) else lo - k
        cuts = max(cuts, (touched - 1) // cap)
    return passes, cuts


@dataclass(frozen=True)
class DrawPlan:
    """The TV bound covers only the first 'draws' cards, in order."""
    draws: int
    passes_per_pile: int
    uniform_pool_tv: Optional[Fraction]  # None when using the second moment
    tv_upper: Fraction
    execution: PlanExecution
    lower_seconds: Optional[Fraction]


def plan_draws(profile: HumanProfile, pool: Node, draws: int, eps: Fraction, *,
               by_moment: bool = False) -> DrawPlan:
    """Use the first common pass count certified by the product chi-square bound."""
    eps = Fraction(eps)
    if not 0 < eps <= 1:
        raise ValueError("epsilon must be in (0, 1]")
    n = _cards(pool)
    if not 1 <= draws <= _size(pool):
        raise ValueError("draws must fit the shuffled packet")

    def execute(r):
        steps = tuple(_steps(pool, 0, _size(pool), r))
        if isinstance(pool, Pool):
            steps += (Action("stack", (0, 1)),)
        return interpret(profile, steps, n)

    # This validates capacities and prices before doing the probability calculation.
    trial = execute(1)
    sizes = [len(step.layout_before[step.action.args[0]]) for step in trial.steps
             if step.action.kind == "riffle"]
    if by_moment:
        ideal = sqrt_upper(pool_chi2(pool, draws)) / 2
    else:
        ideal = uniform_pool_tv(pool, draws) if isinstance(pool, Pool) else Fraction()
    if ideal >= eps:
        raise PlanError(f"uniform pool TV bound {float(ideal):.6g} leaves no room at {eps} "
                        "for this bound. Try another grouping or fewer draws.")
    if by_moment:
        r, upper = queried_pass_bound(tuple(_levels(pool)), draws, ideal, eps)
    else:
        r, upper = common_pass_bound(sizes, ideal, eps)
    prices = profile.costs_constant
    lower = None
    if all(op in prices for op in ("riffle", "cut", "stack")):
        passes, cuts = draw_counts(n, profile.max_riffle_cards, draws, eps)
        lower = passes * prices["riffle"] + cuts * (prices["cut"] + prices["stack"])
    return DrawPlan(draws, r, None if by_moment else ideal, upper, execute(r), lower)


def choose_balanced_plan(profile: HumanProfile, n: int, draws: int, eps: Fraction) -> Tuple[int, DrawPlan]:
    """Cheapest certified equal grouping with this many near-equal source piles.

    Compare direct pooling with every equal grouping of the same piles into
    one intermediate layer. Count cuts, stacking, moves and all riffles.
    """
    cap = profile.max_riffle_cards
    piles = len(balanced_sizes(n, cap))
    if not 1 <= draws <= min(n, cap) or not 0 < eps <= 1:
        raise ValueError("need draws that fit one hand and 0 < epsilon <= 1")
    best = None
    for groups in range(1, min(piles // 2, cap) + 1):
        if piles % groups or piles // groups > cap:
            continue
        pool = balanced_pool(n, cap, groups)
        if draws > _size(pool):
            continue
        try:
            candidate = plan_draws(profile, pool, draws, eps)
        except PlanError:
            continue
        if best is None or candidate.execution.total_seconds < best[1].execution.total_seconds:
            best = groups, candidate
    if best is None:
        raise PlanError("no balanced pool certified for these draws, prices and pile limits")
    return best


def choose_recursive_plan(profile: HumanProfile, n: int, draws: int,
                          eps: Fraction) -> Tuple[int, DrawPlan]:
    """Compare the distinct bottom groupings of a tree of near-halves."""
    cap = profile.max_riffle_cards
    if n < 2 or cap < 4 or not 1 <= draws <= min(cap, n) or not 0 < eps <= 1:
        raise ValueError("need a hand of four or more, draws that fit and 0 < epsilon <= 1")
    # A width changes the tree only when it first covers a subtree.
    widths = {2}
    populations = {n}
    while populations:
        widths.update((s+cap-1)//cap for s in populations if cap < s <= cap*cap)
        populations = {x for s in populations if s > 2*cap for x in (s//2, (s+1)//2)}
    best = None
    for width in sorted(widths):
        pool = recursive_pool(n, cap, width)
        if draws > _size(pool):
            continue
        try:
            candidate = plan_draws(profile, pool, draws, eps, by_moment=True)
        except PlanError:
            continue
        if best is None or candidate.execution.total_seconds < best[1].execution.total_seconds:
            best = width, candidate
    if best is None:
        raise PlanError("no recursive pool certified for these draws, prices and pile limits")
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--unproved", action="store_true", required=True,
                        help="accept a paper proof and exact Python outside Lean")
    parser.add_argument("--profile", required=True, help="planner profile JSON")
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--draws", type=int, required=True)
    parser.add_argument("--epsilon", type=Fraction, required=True)
    method = parser.add_mutually_exclusive_group()
    method.add_argument("--recursive", nargs="?", type=int, const=0, metavar="WIDTH",
                        help="halve recursively, compare bottom group sizes or fix one (2 for pairs)")
    method.add_argument("--groups", type=int,
                        help="fix the number of equal groups (default: compare all that fit)")
    parser.add_argument("--steps", action="store_true", help="show all cuts, moves and stacks")
    args = parser.parse_args()
    try:
        profile = load_profile(args.profile)
        groups = args.groups
        width = args.recursive
        if width == 0:
            width, result = choose_recursive_plan(profile, args.n, args.draws, args.epsilon)
        elif width is not None:
            pool = recursive_pool(args.n, profile.max_riffle_cards, width)
            result = plan_draws(profile, pool, args.draws, args.epsilon, by_moment=True)
        elif groups is None:
            groups, result = choose_balanced_plan(profile, args.n, args.draws, args.epsilon)
        else:
            pool = balanced_pool(args.n, profile.max_riffle_cards, groups)
            result = plan_draws(profile, pool, args.draws, args.epsilon)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))

    run = result.execution
    print(f"Paper proof + exact Python, outside Lean. Independent GSR riffles. "
          f"First {args.draws} draws in order ONLY. No guarantee for the rest.")
    print(f"{args.n} cards, {run.profile_name} [{run.provenance}], {run.total_seconds} s")
    description = f"Recursive width: {width}" if width is not None else f"Groups: {groups}"
    print(f"{description}. {len(run.stochastic_indices)} piles × {result.passes_per_pile} riffles. "
          f"TV at most {ceil(result.tv_upper * 10**6) / 10**6:.6f}, target {args.epsilon}.")
    if result.lower_seconds:
        ratio = ceil(100 * run.total_seconds / result.lower_seconds) / 100
        print(f"Fixed scripts for these draws need at least {result.lower_seconds} s. "
              f"Time factor at most {ratio:.2f}.")
    else:
        print("No positive time lower bound reported for this profile.")
    if width is not None:
        print("Seconds by operation: " + ", ".join(
            f"{key} {val}" for key, val in run.breakdown(profile).items() if val))
    if args.steps:
        print(*run.plain_lines(), sep="\n")


if __name__ == "__main__":
    main()
