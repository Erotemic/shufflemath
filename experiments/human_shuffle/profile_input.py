"""Derive planner-profile cost estimates from raw timing-store rows (H6).

The raw observations live in the ``experiments/timing_schema.py`` v1 store
(the 2026 timing study); the planner consumes derived profiles only.  This
module is the declared bridge: it maps store actions to planner operations
and aggregates measured elapsed times into an ``estimate``-provenance
``HumanProfile``.  Nothing here fabricates a measurement — a profile built
here must cite the source store file in its provenance notes.

Declared action mapping (store action -> planner operation):

===========  ==================  ==========================================
store        planner op          rationale
===========  ==================  ==========================================
``local``    ``riffle``          one local riffle/mash on a squared pile,
                                 ending squared — a full pass, comparable
                                 to the planner's single-pass riffle
``cut_resplit`` ``cut``          strictly heavier than a plain split
                                 (concatenate + rotate + split + square
                                 both piles): a conservative upper bound
``block_swap`` ``move_chunk``    strictly heavier than repositioning one
                                 pile (select + exchange + square): a
                                 conservative upper bound
``setup``    ``setup``           identical semantics
``finish``   ``finish``          identical semantics
===========  ==================  ==========================================

``uniform_swap`` is deliberately NOT mapped (it is the uniform-subset
sampling model, not a planner operation), and ``protocol`` rows are whole-
protocol validations — usable to cross-check a complete plan's total, not a
per-operation estimate.

Declared aggregation rules (applied uniformly, documented in the profile
notes):

1. Only rows with ``success`` and ``completed_count >= 1`` count.
2. The first block of each session (``block_order == 1``) is warm-up and
   is excluded.
3. Per-attempt seconds = ``elapsed_s / completed_count`` (store blocks may
   time several repetitions at once; the per-attempt value is a derived
   average, per the experimental plan).
4. The estimate for an operation is the median over eligible attempts
   (odd count: middle value; even count: mean of the two middle values),
   converted to an exact ``Fraction`` and rounded UP to the nearest
   1/60-second tick — measurements are float observations, and rounding up
   keeps derived costs conservative (never cheaper than measured).
5. ``local`` rows at different pile sizes are pooled; the profile note
   records every measured size, because a single constant cannot represent
   a size dependence honestly.
"""
from __future__ import annotations

import os
import sys
from fractions import Fraction
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__)))))

from experiments.human_shuffle.profile import HumanProfile
from experiments.timing_schema import TimingRecord

TICK = Fraction(1, 60)

#: store action -> (planner operation, conservative-upper-bound flag, note)
OPERATION_MAP: Dict[str, Tuple[str, bool, str]] = {
    "local": ("riffle", False,
              "one full local riffle/mash pass on a squared pile"),
    "cut_resplit": ("cut", True,
                    "concatenate+rotate+split+square: upper bound on a plain split"),
    "block_swap": ("move_chunk", True,
                   "select+exchange+square: upper bound on one pile move"),
    "setup": ("setup", False, "identical semantics"),
    "finish": ("finish", False, "identical semantics"),
}


def eligible_attempts(records: Iterable[TimingRecord]) -> List[Tuple[TimingRecord, Fraction]]:
    """Rows passing the declared filters, each with per-attempt seconds."""
    out = []
    for rec in records:
        if not rec.success or rec.completed_count < 1:
            continue
        if rec.block_order <= 1:  # warm-up block excluded
            continue
        out.append((rec, Fraction(rec.elapsed_s).limit_denominator(10**9)
                    / rec.completed_count))
    return out


def _median(values: Sequence[Fraction]) -> Fraction:
    if not values:
        raise ValueError("median of empty sequence")
    s = sorted(values)
    m = len(s)
    if m % 2:
        return s[m // 2]
    return (s[m // 2 - 1] + s[m // 2]) / 2


def _round_up_tick(x: Fraction) -> Fraction:
    return -((-x) // TICK) * TICK


def estimate_from_rows(
    records: Iterable[TimingRecord],
    *,
    name: str,
    source_note: str,
    max_riffle_cards: int,
    max_storage_piles: int,
    techniques: Optional[Sequence[str]] = None,
) -> HumanProfile:
    """Build an ``estimate``-provenance profile from timing-store rows.

    ``techniques`` (optional) restricts the pool to the named physical
    techniques (e.g. ``("natural-table",)``); the experimental plan requires
    keeping techniques separate, so pooling is the caller's explicit choice.
    Operations with no eligible rows are left undeclared (unusable), and
    this function does not invent their cost.  Physical-capability limits
    (``max_riffle_cards``, ``max_storage_piles``) are operator declarations
    — the timing store does not record them, so they are required arguments.
    """
    if not source_note.strip():
        raise ValueError("source_note must cite the timing store (never fabricated)")
    costs: Dict[str, Fraction] = {}
    notes: List[str] = [f"timing source: {source_note}"]
    attempts: Dict[str, List[Tuple[TimingRecord, Fraction]]] = {}
    for rec in records:
        action = rec.action
        if action not in OPERATION_MAP:
            continue
        if techniques is not None and rec.technique not in techniques:
            continue
        if not rec.success or rec.completed_count < 1 or rec.block_order <= 1:
            continue
        attempts.setdefault(action, []).append(
            (rec, Fraction(rec.elapsed_s).limit_denominator(10**9)
             / rec.completed_count))

    for action, (op, _conservative, _why) in OPERATION_MAP.items():
        rows = attempts.get(action)
        if not rows:
            continue
        est = _round_up_tick(_median([sec for _, sec in rows]))
        if op in costs:
            est = max(costs[op], est)  # a pooled op never undercharges
        costs[op] = est
        sizes = sorted({r.N for r, _ in rows})
        notes.append(f"{op} <- {action}: median of {len(rows)} attempts, "
                     f"measured deck sizes {sizes}")

    if not costs:
        raise ValueError("no eligible timing rows map to any planner operation")
    notes.append("estimates: median per-attempt seconds rounded up to 1/60 s; "
                 "first block per session excluded as warm-up; successes only")
    return HumanProfile(
        name=name,
        provenance="estimate",
        provenance_notes="; ".join(notes),
        max_riffle_cards=max_riffle_cards,
        max_storage_piles=max_storage_piles,
        max_stack_cards=None,
        costs_constant=costs,
        objective="fixed_seconds",
    )


def write_profile(profile: HumanProfile, path: str) -> None:
    import json
    with open(path, "w") as fh:
        json.dump(profile.to_json(), fh, indent=1)
        fh.write("\n")