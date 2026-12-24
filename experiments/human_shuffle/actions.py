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
        # Count the actual physical suboperations: each source is cut into
        # its nonzero chunks (chunks-1 cuts), each destination receives its
        # chunks (chunks-1 stacks), each nonzero chunk is moved once, plus
        # the priced count-table consultation when the model is enabled.
        nonzero = [(i, j, table[i][j]) for i in range(len(table))
                   for j in range(len(layout)) if table[i][j] > 0]
        # Charge the realized physical suboperations exactly: each source is
        # cut into its nonzero chunks left-to-right (cut price at the actual
        # offset), each destination stacks its received chunks in source
        # order (stack price at the actual cumulative size), each nonzero
        # chunk is moved once, plus the priced consultation when the
        # randomized-count model is enabled.
        cost = Fraction(0)
        for i, size_i in enumerate(sizes):
            chunks = [table[i][j] for j in range(len(table)) if table[i][j] > 0]
            at = 0
            for c in chunks[:-1]:
                at += c
                cost += profile.cost("cut", s=size_i, k=at)
        for j in range(len(layout)):
            recv = [table[i][j] for i in range(len(table)) if table[i][j] > 0]
            # The first received chunk lands on the empty destination (no stack
            # cost); every later chunk is stacked on the actual cumulative size
            # of everything already placed, starting from recv[0].
            total = recv[0]
            for c in recv[1:]:
                cost += profile.cost("stack", s=total, t=c)
                total += c
        for _, _, c in nonzero:
            cost += profile.cost("move_chunk", s=c)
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

    def instruction_lines(self) -> List[str]:
        """Human-readable ordered instructions with a seconds breakdown."""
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
        if (model == "ideal" and action.kind == "route"):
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