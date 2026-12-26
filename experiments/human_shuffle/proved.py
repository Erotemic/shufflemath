"""Plans and lower bounds that Lean has proved, at the prices of any profile.

``catalogue.tsv`` is written by Lean from the very list that ``catalogue_good``
(``Shufflemath/HumanTime/Catalogue.lean``) is about; ``dev/human_shuffle_planner/export_catalogue.lean``
gives its format.  Nothing here is about shuffling: scripts are translated action by action and priced,
and a lower bound is the cheapest pair of counts that meets the proved inequalities.
"""
from __future__ import annotations

from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from typing import List, NamedTuple, Optional, Tuple

from .actions import Action, PlanError, interpret

PATH = Path(__file__).with_name("catalogue.tsv")

#: `sizeDependent` in `Headline.lean`, the one profile with prices by size that has a bound in Lean.
SIZE_DEPENDENT = {"riffle": "1 + s/10", "cut": "2 + min(k,s-k)/5", "stack": "1 + (s+t)/50", "move_chunk": "1 + s/30"}


class Entry(NamedTuple):
    cards: int
    cap: int
    eps: F
    sized: Optional[F]                      # least seconds at SIZE_DEPENDENT
    low: Tuple[Tuple[int, int, int], ...]   # (a, b, w): a passes + b cuts >= w
    script: str                             # actions on numbered slots


@lru_cache(maxsize=None)
def catalogue() -> Tuple[Entry, ...]:
    out = []
    for line in PATH.read_text().splitlines():
        cards, cap, eps, _, sized, low, script = line.split("\t")
        out.append(Entry(int(cards), int(cap), F(eps), None if sized == "-" else F(sized),
                         tuple(tuple(map(int, x.split(","))) for x in low.split(";")), script))
    return tuple(out)


def on_row(script: str, n: int) -> Tuple[Action, ...]:
    """A script on numbered slots as planner actions on the piles that are there, counted along the row.

    Lean charges a carry when a packet passes another pile; here that is a ``move``."""
    slots: List[int] = [0]      # occupied slots, in order
    size = {0: n}
    acts = []
    for word in script.split():
        kind, args = word[0], word[1:]
        if kind == "r":
            slot, times = map(int, args.split("*"))
            acts.append(Action("riffle", (slots.index(slot), times)))
            continue
        i, j, *k = map(int, args.split(","))
        at = slots.index(i)
        if kind == "c":
            if j < i or j in size or not 0 < k[0] < size[i]:
                raise PlanError(f"cannot translate {word}")
            size[i], size[j] = k[0], size[i] - k[0]
            slots = sorted([*slots, j])
            acts.append(Action("cut", (at, k[0])))
            if slots.index(j) != at + 1:
                acts.append(Action("move", (at + 1, slots.index(j))))
        else:
            under = slots.index(j)
            if abs(at - under) == 1:
                acts.append(Action("stack", (at, under)))
            elif under > at:
                acts += [Action("move", (under, at + 1)), Action("stack", (at, at + 1))]
            else:
                acts += [Action("move", (under, at)), Action("stack", (at - 1, at))]
            size[i] += size.pop(j)
            slots.remove(j)
    return tuple(acts)


@lru_cache(maxsize=None)
def _actions(entry: Entry) -> Tuple[Action, ...]:
    return on_row(entry.script, entry.cards)


def _best_plan(profile, n: int, eps: F):
    """Cheapest plan in Lean as ``(cost, place in the catalogue)``, or None."""
    best = None
    for at, e in enumerate(catalogue()):
        if e.cards != n or e.cap > profile.max_riffle_cards or e.eps > eps:
            continue
        try:
            cost = interpret(profile, _actions(e), n, model="ideal").total_seconds
        except (PlanError, ValueError):     # not enough room, or an action without a price
            continue
        if best is None or cost < best[0]:
            best = cost, at
    return best


def plan_entry(profile, n: int, eps: F) -> int:
    """Place in the catalogue of the plan of :func:`proved_plan`."""
    return _best_plan(profile, n, eps)[1]


def proved_plan(profile, n: int, eps: F):
    """Cheapest plan ``(cost, eps proved, actions, notes)`` in Lean, or None."""
    best = _best_plan(profile, n, eps)
    if best is None:
        return None
    e = catalogue()[best[1]]
    return best[0], e.eps, _actions(e), (
        f"Lean-proved plan for {n} cards within {e.eps} (catalogue_good, Shufflemath/HumanTime/Catalogue.lean)",)


def _least(entry: Entry, riffle: F, handling: F) -> Tuple[F, int, int]:
    """Cheapest counts of passes and cuts that meet all of ``entry.low``."""
    best, cuts = None, 0
    while best is None or cuts * handling < best[0]:
        need = [(a, w - b * cuts) for a, b, w in entry.low]
        if all(a > 0 or w <= 0 for a, w in need):
            passes = max([0, *(-(-w // a) for a, w in need if a > 0)])
            cand = passes * riffle + cuts * handling, passes, cuts
            best = cand if best is None else min(best, cand)
        cuts += 1
    return best


def _best_lower(profile, n: int, eps: F):
    """Largest lower bound in Lean as ``(seconds, source, place in the catalogue)``."""
    best = None, "Lean has no lower bound for this deck at these prices", None
    names = ("riffle", "cut", "stack")
    for at, e in enumerate(catalogue()):
        if e.cards != n or e.cap < profile.max_riffle_cards or e.eps < eps:
            continue
        if all(name in profile.costs_constant for name in (*names, "move_chunk")):
            r, c, s = (profile.costs_constant[name] for name in names)
            seconds, passes, cuts = _least(e, r, c + s)
            found = seconds, f"Lean: {passes} passes, {cuts} cuts and stacks", at
        elif e.sized is not None and all(profile.costs_formula.get(k) == v for k, v in SIZE_DEPENDENT.items()):
            found = e.sized, "Lean: prices by size", at
        else:
            continue
        if best[0] is None or found[0] > best[0]:
            best = found
    return best


def bound_entry(profile, n: int, eps: F) -> int:
    """Place in the catalogue of the bound of :func:`proved_lower`."""
    return _best_lower(profile, n, eps)[2]


def proved_lower(profile, n: int, eps: F) -> Tuple[Optional[F], str]:
    """Largest lower bound in Lean: at constant prices, or at :data:`SIZE_DEPENDENT`."""
    return _best_lower(profile, n, eps)[:2]
