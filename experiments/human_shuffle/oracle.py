"""Exact minimum-time search over the physical grammar (H1).

Dijkstra over states ``(layout, entire exact law)`` with strictly positive
rational action costs.  Soundness notes (per the goal and scaffold §C):

* Two states are identified only when their layouts AND full rational laws
  are literally equal; equal TV alone is NOT an equivalence.
* With positive costs, Dijkstra pops states in nondecreasing cost; the first
  popped feasible single-stack state is optimal among all states of cost
  <= its cost, and a caller-supplied ``limit`` bounds the explored domain:
  every script of cost <= limit is decided.  With incumbent U and minimum
  positive action cost c_min, exploring strictly below U decides optimality
  (equality at the incumbent is acceptable).
* The stochastic primitive is the literal forward binary GSR word semantics
  in :mod:`~.tv` — validated against the reference module and the supplied
  tiny controls, not against this implementation alone.

Grammar (v1): ``cut`` (any pile, any position), ``riffle`` (any pile of size
2..min(M, N)), ``stack`` (adjacent piles), ``move``/swap (adjacent piles,
opt-in via ``allow_swap``).  ``move`` reorders two adjacent piles WITHOUT
touching card order inside them, which on the flat deck is the fixed
position permutation exchanging the two adjacent spans.
"""
from __future__ import annotations

from fractions import Fraction
from heapq import heappop, heappush
from itertools import count
from typing import Dict, List, Optional, Sequence, Tuple

from .profile import HumanProfile, ProfileError
from .tv import Law, point_mass, riffle_step, tv

State = Tuple[Tuple[Tuple[int, ...], ...], Tuple[Tuple[Tuple[int, ...], Fraction], ...]]
Path = Tuple[Tuple[str, Tuple[int, ...]], ...]


def _apply_pile_swap(deck: Tuple[int, ...], start: int, s: int, t: int):
    """Position permutation exchanging adjacent spans of sizes s, t."""
    return (deck[:start] + deck[start + s:start + s + t]
            + deck[start:start + s] + deck[start + s + t:])


def exact_single_pile_min_passes(n: int, eps: Fraction,
                                 max_passes: int = 64
                                 ) -> Optional[Tuple[int, Fraction]]:
    """Minimal count of whole-deck forward-GSR passes with exact TV <= eps.

    Starts from the point-mass law on ``n`` cards and applies ``t``
    consecutive one-pass riffles over the whole deck (``tv.riffle_step``,
    the literal forward binary GSR), returning ``(t, tv_value)`` at the
    first ``t`` whose EXACT full-deck TV is ``<= eps``; ``None`` when no
    ``t <= max_passes`` qualifies.  This is the exact-certified
    single-pile incumbent path: the count is a pass count, and pricing is
    the caller's job (``t`` passes at the profile's per-pass riffle price).
    Ideal model only.
    """
    if n < 2:
        raise ValueError("deck size must be >= 2")
    if eps <= 0 or eps > 1:
        raise ValueError("epsilon must be in (0, 1]")
    if max_passes < 1:
        raise ValueError("max_passes must be >= 1")
    law = point_mass(tuple(range(n)))
    for t in range(1, max_passes + 1):
        law = riffle_step(law, 0, n)
        value = tv(law, n)
        if value <= eps:
            return t, value
    return None


def exact_min_time(
    profile: HumanProfile,
    n: int,
    eps: Fraction,
    *,
    allow_swap: bool = False,
    limit: Optional[Fraction] = None,
    riffle_max: Optional[int] = None,
) -> Optional[Tuple[Fraction, Path, Fraction]]:
    """Exact optimum of the declared grammar, or None within ``limit``.

    Returns ``(cost, path, tv)`` for the first feasible state popped, or
    ``None`` when no feasible state exists within ``limit`` (None means
    "no plan within the searched domain", NOT global infeasibility unless
    the domain was unbounded by an incumbent-based argument).

    Raises ProfileError/ValueError on an unusable grammar (zero/missing
    costs for enabled actions, cap < 2 with no riffles, ...).
    """
    if n < 1:
        raise ValueError("deck size must be >= 1")
    if eps <= 0 or eps > 1:
        raise ValueError("epsilon must be in (0, 1]")
    cap = riffle_max if riffle_max is not None else profile.max_riffle_cards
    cap = min(cap, n)
    if limit is not None and limit < 0:
        raise ValueError("limit must be nonnegative")

    if not profile.has_cost("cut") and not profile.has_cost("riffle") \
            and not profile.has_cost("stack") and not (allow_swap and profile.has_cost("move_chunk")):
        raise ProfileError("grammar has no priced actions; cannot plan")

    initial: State = ((tuple(range(n)),),
                      ((tuple(range(n)), Fraction(1)),))
    counter = count()
    heap: List = [(Fraction(0), next(counter), initial, ())]
    best: Dict[State, Fraction] = {initial: Fraction(0)}

    while heap:
        cost, _, state, path = heappop(heap)
        if best[state] != cost:
            continue
        layout, packed = state
        law = dict(packed)
        if len(layout) == 1 and len(layout[0]) == n and tv(law, n) <= eps:
            # A single ordered stack in ANY card order is a legal final
            # state; TV is measured to uniform on S_n.
            return cost, path, tv(law, n)
        if limit is not None and cost > limit:
            # Dijkstra: everything remaining costs >= cost > limit.
            return None

        def push(new_layout, new_law, action_cost, op):
            new_cost = cost + action_cost
            if limit is not None and new_cost > limit:
                return
            key: State = (new_layout, tuple(sorted(new_law.items())))
            if key not in best or new_cost < best[key]:
                best[key] = new_cost
                heappush(heap, (new_cost, next(counter), key, path + (op,)))

        start = 0
        for i, pile in enumerate(layout):
            s = len(pile)
            # cut(pile, k)
            if profile.has_cost("cut"):
                for k in range(1, s):
                    new_layout = layout[:i] + (pile[:k], pile[k:]) + layout[i + 1:]
                    push(new_layout, law, profile.cost("cut", s=s, k=k),
                         ("cut", (i, k)))
            # riffle(pile) — one charged GSR pass
            if profile.has_cost("riffle") and 2 <= s <= cap:
                push(layout, riffle_step(law, start, s),
                     profile.cost("riffle", s=s), ("riffle", (i, 1)))
            if i + 1 < len(layout):
                t = len(layout[i + 1])
                # stack(adjacent i, i+1)
                if profile.has_cost("stack"):
                    merged = layout[:i] + (pile + layout[i + 1],) + layout[i + 2:]
                    push(merged, law, profile.cost("stack", s=s, t=t),
                         ("stack", (i,)))
                # move/swap: reorder the two adjacent piles
                if allow_swap and profile.has_cost("move_chunk"):
                    moved = {_apply_pile_swap(d, start, s, t): w
                             for d, w in law.items()}
                    push(layout[:i] + (layout[i + 1], pile) + layout[i + 2:],
                         moved, profile.cost("move_chunk", s=t),
                         ("swap", (i,)))
            start += s

    return None


def exclusion_certificate(
    profile: HumanProfile,
    n: int,
    eps: Fraction,
    incumbent_cost: Fraction,
    *,
    allow_swap: bool = False,
    riffle_max: Optional[int] = None,
) -> Tuple[bool, Optional[Fraction]]:
    """Search the open domain ``cost < incumbent_cost`` for a feasible plan.

    Returns ``(found, witness)``.  ``found == False`` certifies that every
    legal script of cost strictly below ``incumbent_cost`` is infeasible in
    the declared grammar/model (a genuine exclusion, given the Dijkstra
    soundness notes above).  ``found == True`` returns a strictly cheaper
    feasible plan, so the incumbent is not optimal.
    """
    # Dijkstra pops states in nondecreasing cost and the first feasible pop
    # is the global minimum, so: witness cost >= incumbent (or nothing
    # feasible within the horizon) certifies that NO legal script of cost
    # strictly below the incumbent is feasible.
    witness = exact_min_time(profile, n, eps, allow_swap=allow_swap,
                             limit=incumbent_cost, riffle_max=riffle_max)
    if witness is None or witness[0] >= incumbent_cost:
        return False, None
    return True, witness