"""Physical action grammar, layout state, and the plan interpreter (H0).

The physical state for a fixed action script is a *layout*: an ordered list
of piles, each a tuple of named-card labels.  Deterministic actions permute
positions only; ``riffle`` actions are the stochastic ones (the layout is
unchanged, the card law inside the riffled pile changes).  A ``route``
action materializes one realized count table of the randomized-count model:
given the table it is deterministic, and its cost is exactly the cuts,
stacks, and chunk moves it performs plus the priced consultation.

The interpreter validates every step against the profile (capacities,
declared costs, conservation, pile-count limits), and produces a replayable
execution trace with a per-step seconds breakdown and exact total.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import List, Optional, Sequence, Tuple

from .profile import HumanProfile, ProfileError


class PlanError(ValueError):
    """Raised when a plan/action is illegal under the profile or layout."""


# ---------------------------------------------------------------------------
# Layout
# ---------------------------------------------------------------------------

Layout = Tuple[Tuple[int, ...], ...]
"""Ordered piles of named-card labels; the flat deck is the concatenation."""


def initial_layout(n: int) -> Layout:
    return (tuple(range(n)),)


def flat_deck(layout: Layout) -> Tuple[int, ...]:
    return tuple(card for pile in layout for card in pile)


def validate_layout(layout: Layout, n: Optional[int] = None) -> None:
    cards = flat_deck(layout)
    if sorted(cards) != list(range(len(cards))):
        raise PlanError(f"card conservation violated: {cards!r}")
    if any(not pile for pile in layout):
        raise PlanError("empty piles are not a legal layout state")
    if n is not None and len(cards) != n:
        raise PlanError(f"layout holds {len(cards)} cards, expected {n}")


# ---------------------------------------------------------------------------
# Actions
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Action:
    """One physical action instance.

    Kinds:
      ``cut(pile, k)``       split pile ``pile`` after its first ``k`` cards.
      ``stack(i, j)``        concatenate pile ``i`` then pile ``j`` (indices
                             into the current layout; other piles keep order).
                             Piles that are not neighbours also cost a move.
      ``move(src, dst)``     reposition pile ``src`` so it occupies index
                             ``dst`` of the layout list (insertion semantics).
      ``riffle(pile, r)``    ``r`` consecutive forward binary GSR passes on
                             pile ``pile`` (stochastic; layout unchanged).
      ``sample_counts()``     consult one freshly sampled table when executing
                             its individual cuts and stacks explicitly.
      ``route(table)``       one realized count table of the randomized-count
                             model: ``table[i][j]`` cards of source pile ``i``
                             go to destination pile ``j``.  The action covers
                             the whole layout (all piles are sources, all
                             piles are destinations); destinations are formed
                             by stacking chunks in fixed source order.  The
                             table is a *sampled* realization: this action
                             belongs to the priced ``randomized_counts``
                             model and is charged the consultation.
      ``route_fixed(table)`` the same deterministic repartition with a
                             protocol-constant table (no sampling, no
                             consultation charge).  This is the ideal model's
                             overlap routing; its TV certificates come from
                             the deterministic pair-coupling bound, never
                             from the chi-square machinery.
    """

    kind: str
    args: Tuple[int, ...]

    def __str__(self) -> str:
        return f"{self.kind}{self.args}"


def split_actions(sizes: Sequence[int]) -> List[Action]:
    """Sequential cuts splitting one pile into ``sizes``.

    ``cut(pile, k)`` leaves the first k cards as a fixed pile and the
    remainder one index later, so pile ``i`` of the layout is the running
    remainder and the relative offset is ``sizes[i]``.
    """
    return [Action("cut", (i, s)) for i, s in enumerate(sizes[:-1])]


def join_actions(p: int) -> List[Action]:
    return [Action("stack", (0, 1)) for _ in range(p - 1)]


# ---------------------------------------------------------------------------
# Deterministic application (layout transition + exact cost)
# ---------------------------------------------------------------------------

def _check_capacity(profile: HumanProfile, piles: int, sizes: Sequence[int]) -> None:
    if piles > profile.max_storage_piles:
        raise PlanError(
            f"layout would hold {piles} piles; profile allows {profile.max_storage_piles}")
    if profile.max_stack_cards is not None:
        for s in sizes:
            if s > profile.max_stack_cards:
                raise PlanError(
                    f"pile of {s} cards exceeds the handling/stack cap "
                    f"{profile.max_stack_cards}")


@lru_cache(maxsize=None)
def carries(table) -> Tuple[Tuple[int, ...], ...]:
    """Ways to deal ``table``, each as the sizes of the chunks carried past another pile.

    Either the chunk that keeps its pile stays put and all others are carried; or the
    chunks lie in a row and the piles are collected one after the other, each at its
    first chunk.  The row empties as they go, so the last pile finds its chunks side
    by side: a full table takes (p-1)^2 carries, not p(p-1)."""
    ways = [tuple(c for i, row in enumerate(table) for j, c in enumerate(row) if c and i != j)]
    row = [(i, j) for i, r in enumerate(table) for j, c in enumerate(r) if c]
    carried = []
    for j in range(len(table[0])):
        first, *rest = [x for x in row if x[1] == j]
        for x in rest:
            if row.index(x) > row.index(first) + 1:
                carried.append(table[x[0]][j])
            row.remove(x)
    if [j for _, j in row] == list(range(len(row))):  # the piles end up in order
        ways.append(tuple(carried))
    return tuple(ways)


def route_parts(profile, sizes, table) -> Tuple[Fraction, Fraction, Fraction]:
    """Seconds of cutting, stacking and carrying in a route: cut the nonzero chunks off every pile one by one,
    stack the chunks of every destination in source order (at the actual sizes), and
    carry chunks in the cheapest of the ways of `carries`."""
    cuts = stacks = Fraction(0)
    for size, row in zip(sizes, table):
        for c in [c for c in row if c][:-1]:
            cuts += profile.cost("cut", s=size, k=c)
            size -= c
    for column in zip(*table):
        chunks = [c for c in column if c]
        total = 0
        for c in chunks:
            if total:
                stacks += profile.cost("stack", s=total, t=c)
            total += c
    return cuts, stacks, min(sum((profile.cost("move_chunk", s=c) for c in way), Fraction(0))
                             for way in carries(tuple(map(tuple, table))))


def route_seconds(profile, sizes, table) -> Fraction:
    """Handling price of a route."""
    return sum(route_parts(profile, sizes, table))


def apply_action(
    profile: HumanProfile, layout: Layout, action: Action, n: int
) -> Tuple[Layout, Fraction]:
    """Return (new layout, exact seconds).  Raises PlanError on illegality."""
    if action.kind == "cut":
        if len(action.args) != 2:
            raise PlanError(f"cut needs (pile, k), got {action.args!r}")
        p, k = action.args
        if not (0 <= p < len(layout)):
            raise PlanError(f"cut: no pile {p} in layout {layout!r}")
        size = len(layout[p])
        if not (1 <= k < size):
            raise PlanError(f"cut: k={k} out of range for pile of size {size}")
        new = layout[:p] + (layout[p][:k], layout[p][k:]) + layout[p + 1:]
        _check_capacity(profile, len(new), [len(x) for x in new])
        return new, profile.cost("cut", s=size, k=k)

    if action.kind == "stack":
        if len(action.args) != 2:
            raise PlanError(f"stack needs (i, j), got {action.args!r}")
        i, j = action.args
        if not (0 <= i < len(layout) and 0 <= j < len(layout)) or i == j:
            raise PlanError(f"stack: bad pile indices {(i, j)} in {layout!r}")
        a, b = layout[i], layout[j]
        merged = a + b
        new = tuple(pile for idx, pile in enumerate(layout) if idx not in (i, j))
        # Insert the merged pile at min(i, j) to keep a deterministic order.
        at = min(i, j)
        new = new[:at] + (merged,) + new[at:]
        _check_capacity(profile, len(new), [len(x) for x in new])
        cost = profile.cost("stack", s=len(a), t=len(b))
        if abs(i - j) > 1:  # pile j is carried past the piles in between
            cost += profile.cost("move_chunk", s=len(b))
        return new, cost

    if action.kind == "move":
        if len(action.args) != 2:
            raise PlanError(f"move needs (src, dst), got {action.args!r}")
        src, dst = action.args
        if not (0 <= src < len(layout)) or not (0 <= dst < len(layout)):
            raise PlanError(f"move: bad indices {(src, dst)} in {layout!r}")
        if src == dst:
            raise PlanError("move: no-op moves are not actions")
        pile = layout[src]
        rest = tuple(p for idx, p in enumerate(layout) if idx != src)
        new = rest[:dst] + (pile,) + rest[dst:]
        return new, profile.cost("move_chunk", s=len(pile))

    if action.kind == "riffle":
        if len(action.args) != 2:
            raise PlanError(f"riffle needs (pile, r), got {action.args!r}")
        p, r = action.args
        if not (0 <= p < len(layout)):
            raise PlanError(f"riffle: no pile {p} in layout {layout!r}")
        if r < 1:
            raise PlanError(f"riffle: r={r} must be >= 1")
        size = len(layout[p])
        if size < 2:
            raise PlanError(f"riffle: pile of size {size} cannot be riffled")
        if size > profile.max_riffle_cards:
            raise PlanError(
                f"riffle: pile of {size} exceeds max riffle capacity "
                f"{profile.max_riffle_cards}")
        cost = Fraction(r) * profile.cost("riffle", s=size)
        return layout, cost  # stochastic: layout unchanged

    if action.kind == "sample_counts":
        if action.args or not profile.randomized_counts_enabled:
            raise PlanError("sample_counts takes no arguments and requires randomized counts")
        return layout, profile.cost("sample_counts")

    if action.kind in ("route", "route_fixed"):
        consult = action.kind == "route"
        if len(action.args) != 1 or not isinstance(action.args[0], tuple):
            raise PlanError(f"{action.kind} needs (table,), got {action!r}")
        table = action.args[0]
        sizes = [len(pile) for pile in layout]
        if len(table) != len(layout):
            raise PlanError(
                f"route table has {len(table)} rows, layout has {len(layout)} piles")
        for i, row in enumerate(table):
            if len(row) != len(layout):
                raise PlanError(f"route table row {i} has {len(row)} columns")
            if sum(row) != sizes[i]:
                raise PlanError(
                    f"route table row {i} sums to {sum(row)}, pile {i} has {sizes[i]}")
        if any(sum(row) == 0 for row in table):
            raise PlanError("route table rows must be nonempty (sources)")
        if any(sum(table[i][j] for i in range(len(table))) == 0
               for j in range(len(layout))):
            raise PlanError("route table columns must be nonempty (destinations)")
        for s in sizes:
            if s > profile.max_riffle_cards:
                raise PlanError(
                    f"route: pile of {s} exceeds riffle capacity; the model's "
                    "local shuffles would not fit the declared capability")
        cost = route_seconds(profile, sizes, table)
        if consult:
            if not profile.randomized_counts_enabled:
                raise PlanError(
                    "route actions belong to the separately priced "
                    "randomized-count model, which this profile disables")
            if not profile.has_cost("sample_counts"):
                raise PlanError(
                    "randomized_counts model requires a priced sample_counts "
                    "consultation cost")
            cost += profile.cost("sample_counts")
        # Realized destination layouts: chunks of each destination in source order.
        new: List[Tuple[int, ...]] = []
        flat = flat_deck(layout)
        # Physical chunk extraction: source pile i occupies a contiguous span
        # of the flat deck (piles are never interleaved).
        start = 0
        spans = []
        for s in sizes:
            spans.append((start, start + s))
            start += s
        for j in range(len(layout)):
            pile: List[int] = []
            for i in range(len(table)):
                lo, hi = spans[i]
                off = sum(table[i][jj] for jj in range(j))
                pile.extend(flat[lo + off: lo + off + table[i][j]])
            new.append(tuple(pile))
        validate_layout(tuple(new), n)
        return tuple(new), cost

    raise PlanError(f"unknown action kind {action.kind!r}")


# ---------------------------------------------------------------------------
# Plan interpreter
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class PlanStep:
    index: int
    action: Action
    layout_before: Layout
    layout_after: Layout
    seconds: Fraction
    cumulative_seconds: Fraction


@dataclass(frozen=True)
class PlanExecution:
    """Validated replayable execution of a plan under a profile."""

    profile_name: str
    provenance: str
    n: int
    steps: Tuple[PlanStep, ...]
    total_seconds: Fraction
    final_layout: Layout
    stochastic_indices: Tuple[int, ...]
    model: str  # "ideal" or "randomized_counts"

    def breakdown(self, profile: HumanProfile) -> dict:
        """Seconds spent on each kind of handling; they add up to the total."""
        out = dict.fromkeys(("riffle", "cut", "stack", "carry", "sample"), Fraction(0))
        for step in self.steps:
            kind, args, sizes = step.action.kind, step.action.args, [len(x) for x in step.layout_before]
            if kind in ("route", "route_fixed"):
                parts = route_parts(profile, sizes, args[0])
                for name, seconds in zip(("cut", "stack", "carry"), parts):
                    out[name] += seconds
                out["sample"] += step.seconds - sum(parts)
            elif kind == "sample_counts":
                out["sample"] += step.seconds
            elif kind == "stack":
                alone = profile.cost("stack", s=sizes[args[0]], t=sizes[args[1]])
                out["stack"] += alone
                out["carry"] += step.seconds - alone
            else:
                out["carry" if kind == "move" else kind] += step.seconds
        return out

    def plain_lines(self) -> List[str]:
        """The steps in words.  Piles are numbered from 1 in a row; the top of a pile comes first."""
        lines = []
        for step in self.steps:
            kind, args, sizes = step.action.kind, step.action.args, [len(x) for x in step.layout_before]
            if kind == "sample_counts":
                text = ["Use the fresh count table generated for this run only."]
            elif kind == "cut":
                p, k = args
                text = [f"Cut pile {p + 1} ({sizes[p]} cards): the top {k} stay pile {p + 1}, "
                        f"the other {sizes[p] - k} go next to them as pile {p + 2}."]
            elif kind == "riffle":
                p, r = args
                text = [f"Riffle pile {p + 1} ({sizes[p]} cards) {r} time{'s' * (r > 1)}."]
            elif kind == "stack":
                i, j = args
                text = [f"Put pile {i + 1} on top of pile {j + 1}; the result is pile {min(i, j) + 1} of {len(sizes) - 1}."]
            elif kind == "move":
                text = [f"Move pile {args[0] + 1} to place {args[1] + 1} in the row."]
            else:
                text = ["Redeal the piles in packets, without shuffling."]
                rows = {}
                for i, row in enumerate(args[0], 1):
                    rows.setdefault(tuple(row), []).append(i)
                for row, who in rows.items():
                    text.append(f"Pile {', '.join(map(str, who))}, from the top: "
                                + ", ".join(f"{c} to new pile {j}" for j, c in enumerate(row, 1) if c) + ".")
                text.append("In every new pile the packet from the lowest old pile is on top, and so on down.")
            lines.append(f"{step.index + 1:>3}. {text[0]} (+{float(step.seconds):g} s, {float(step.cumulative_seconds):g} s so far)")
            lines += ["       " + x for x in text[1:]]
        return lines

    def instruction_lines(self) -> List[str]:
        """The actions as the planner writes them, with a seconds breakdown."""
        lines: List[str] = []
        total = Fraction(0)
        for step in self.steps:
            total += step.seconds
            note = ""
            if step.action.kind == "riffle":
                note = f" [GSR x{step.action.args[1]} on pile of {len(step.layout_before[step.action.args[0]])}]"
            elif step.action.kind == "route":
                note = " [realized count table; consult declared random source]"
            lines.append(
                f"{step.index + 1:>3}. {step.action}{note} "
                f"(+{float(step.seconds):g}s; total {float(total):g}s)")
        lines.append(f"Total: {float(self.total_seconds):g}s "
                     f"(exact {self.total_seconds})")
        return lines


def interpret(
    profile: HumanProfile,
    actions: Sequence[Action],
    n: int,
    *,
    model: str = "ideal",
    expect_final_single_pile: bool = True,
) -> PlanExecution:
    """Validate and execute ``actions`` from the ordered identity stack."""
    if n < 1:
        raise PlanError("deck size must be >= 1")
    if model not in ("ideal", "randomized_counts"):
        raise PlanError(f"unknown model {model!r}")
    if model == "randomized_counts" and not profile.randomized_counts_enabled:
        raise PlanError(
            "profile does not enable the randomized-count model; enabling it "
            "is an explicit opt-in, never silent")
    layout = initial_layout(n)
    validate_layout(layout, n)
    steps: List[PlanStep] = []
    stochastic: List[int] = []
    total = Fraction(0)
    for idx, action in enumerate(actions):
        before = layout
        if (model == "ideal" and action.kind in ("route", "sample_counts")):
            raise PlanError("route actions are not part of the ideal model")
        layout, seconds = apply_action(profile, layout, action, n)
        total += seconds
        if action.kind == "riffle":
            stochastic.append(idx)
        steps.append(PlanStep(idx, action, before, layout, seconds, total))
    validate_layout(layout, n)
    if expect_final_single_pile:
        if len(layout) != 1 or len(layout[0]) != n:
            raise PlanError(
                f"plan ends in layout {layout!r}, not a single ordered stack "
                f"of {n} cards")
    return PlanExecution(
        profile_name=profile.name,
        provenance=profile.provenance,
        n=n,
        steps=tuple(steps),
        total_seconds=total,
        final_layout=layout,
        stochastic_indices=tuple(stochastic),
        model=model,
    )

def packet_actions(table: Sequence[Sequence[int]]) -> List[Action]:
    """Stream a rectangular route into columns in source order, skipping zero cells.

    All sources start in a row. At each step the finished or growing
    columns precede the unprocessed suffix. At most rows + columns piles
    are on the table, even when the reserve contains most of the deck.
    """
    if not table or not table[0] or any(len(row) != len(table[0]) for row in table):
        raise PlanError("need a nonempty rectangular route")
    if any(not isinstance(x, int) or x < 0 for row in table for x in row):
        raise PlanError("packet sizes must be nonnegative integers")
    if any(not sum(row) for row in table) or any(not sum(col) for col in zip(*table)):
        raise PlanError("empty source or destination")
    actions, columns = [], []
    for row in table:
        left = sum(row)
        for j, size in enumerate(row):
            if not size:
                continue
            source = len(columns)
            left -= size
            if left:
                actions.append(Action("cut", (source, size)))
            if j in columns:
                actions.append(Action("stack", (columns.index(j), source)))
            else:
                at = sum(c < j for c in columns)
                if at != source:
                    actions.append(Action("move", (source, at)))
                columns.insert(at, j)
    return actions


def prefix_actions(run: PlanExecution, draws: int) -> Tuple[Action, ...]:
    """Keep only riffles that can influence the first draws, preserving their joint law.

    A label in the replay layout names a wire through all deterministic
    handling. At a retained riffle any one output may depend on every input.
    """
    if not 1 <= draws <= run.n:
        raise PlanError("draw count outside the deck")
    live = set(flat_deck(run.final_layout)[:draws])
    keep = []
    for step in reversed(run.steps):
        action = step.action
        if action.kind == "riffle":
            wires = step.layout_before[action.args[0]]
            if live.isdisjoint(wires):
                continue
            live.update(wires)
        keep.append(action)
    return tuple(reversed(keep))
