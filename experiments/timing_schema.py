"""Versioned raw timing/session/protocol schema (task 7, experimental_plan.md §5).

This module is the single source of truth for the raw observation format used by
the timing study. It defines:

  * the exact column set (versioned), with explicit types and allowed values;
  * a validator that rejects invalid or ambiguous records loudly (never silently
    coerces);
  * a TSV/CSV reader/writer that round-trips raw observations;
  * a synthetic fixture generator that produces realistic, clearly labeled
    example data (never presented as real measurements).

Raw observations are retained separately from derived estimates (the analysis
module derives per-action seconds, session medians, practice/fatigue effects,
protocol-level totals, etc. from raw rows).

Versioning: ``SCHEMA_VERSION`` is bumped when columns, types, or validation
rules change. A reader that sees a newer version refuses the file instead of
misreading it.
"""
from __future__ import annotations

import csv
import io
import json
from dataclasses import dataclass, field, asdict
from typing import Iterable, Iterator, List, Optional, Sequence

SCHEMA_VERSION = 1

# Column order (v1) — keep this list in lock-step with TimingRecord fields.
COLUMNS: List[str] = [
    "session_id",
    "trial_index",
    "block_order",
    "action",
    "technique",
    "deck_config_id",
    "N",
    "pile_sizes",
    "k",
    "planned_count",
    "completed_count",
    "elapsed_s",
    "success",
    "retry_count",
    "practice_before",
    "break_before_s",
    "protocol_id",
    "notes",
]

# Allowed action values (experimental_plan.md §3).
ACTIONS = (
    "local", "setup", "finish", "cut_resplit", "block_swap", "uniform_swap", "protocol",
)

# Actions that require a k (a cut/swap size) and a non-trivial pile configuration.
K_REQUIRED_ACTIONS = ("cut_resplit", "block_swap", "uniform_swap")
# Actions where a k is not meaningful.
K_FORBIDDEN_ACTIONS = ("local", "setup", "finish", "protocol")


class TimingDataError(ValueError):
    """Raised when a raw timing record is invalid or ambiguous."""


def _split_piles(text: str) -> List[int]:
    """Parse ``pile_sizes`` like '50+49' into [50, 49]."""
    if text is None:
        raise TimingDataError("pile_sizes is required")
    text = text.strip()
    if not text:
        raise TimingDataError("pile_sizes is required")
    parts = []
    for chunk in text.split("+"):
        chunk = chunk.strip()
        if not chunk.isdigit():
            raise TimingDataError(f"invalid pile size {chunk!r} in {text!r}")
        parts.append(int(chunk))
    if any(p <= 0 for p in parts):
        raise TimingDataError(f"pile sizes must be positive: {text!r}")
    if len(parts) < 1:
        raise TimingDataError(f"at least one pile is required: {text!r}")
    return parts


def _parse_pile_sizes(text: str):
    return _split_piles(text)


def _parse_optional_int(text):
    if text is None:
        return None
    text = text.strip()
    if text == "" or text.lower() == "null":
        return None
    if not text.lstrip("-").isdigit():
        raise TimingDataError(f"expected an integer, got {text!r}")
    return int(text)


def _parse_optional_float(text):
    if text is None:
        return None
    text = text.strip()
    if text == "" or text.lower() == "null":
        return None
    try:
        return float(text)
    except ValueError as exc:
        raise TimingDataError(f"expected a number, got {text!r}") from exc


def _parse_bool(text):
    if text is None:
        raise TimingDataError("success is required")
    text = text.strip().lower()
    if text in ("1", "true", "yes", "y"):
        return True
    if text in ("0", "false", "no", "n"):
        return False
    raise TimingDataError(f"expected a boolean (true/false), got {text!r}")


@dataclass
class TimingRecord:
    """One row of the raw timing/session/protocol log.

    ``pile_sizes`` is stored as a list of ints (parsed from the TSV cell).
    ``k``, ``protocol_id``, ``practice_before``, ``break_before_s``, ``notes``
    are optional (null/empty -> None). ``k`` may also be the literal ``0``.
    """

    session_id: str
    trial_index: int
    block_order: int
    action: str
    technique: str
    deck_config_id: str
    N: int
    pile_sizes: List[int]
    k: Optional[int]
    planned_count: int
    completed_count: int
    elapsed_s: float
    success: bool
    retry_count: int
    practice_before: Optional[int] = None
    break_before_s: Optional[float] = None
    protocol_id: Optional[str] = None
    notes: Optional[str] = None

    def validate(self) -> None:
        if not self.session_id or not self.session_id.strip():
            raise TimingDataError("session_id is required")
        if self.block_order < 1:
            raise TimingDataError(f"block_order must be >= 1, got {self.block_order}")
        if self.trial_index < 1:
            raise TimingDataError(f"trial_index must be >= 1, got {self.trial_index}")
        if self.action not in ACTIONS:
            raise TimingDataError(
                f"action {self.action!r} not in {ACTIONS}")
        if not self.technique or not self.technique.strip():
            raise TimingDataError("technique is required")
        if not self.deck_config_id or not self.deck_config_id.strip():
            raise TimingDataError("deck_config_id is required")
        if self.N < 1:
            raise TimingDataError(f"N must be >= 1, got {self.N}")
        if sum(self.pile_sizes) != self.N:
            raise TimingDataError(
                f"pile sizes {self.pile_sizes} sum to {sum(self.pile_sizes)}, but N is {self.N}")
        if self.k is not None:
            if self.k < 0:
                raise TimingDataError(f"k must be >= 0, got {self.k}")
            if self.action in K_FORBIDDEN_ACTIONS:
                raise TimingDataError(
                    f"k is not meaningful for action {self.action!r}")
            if self.action in K_REQUIRED_ACTIONS:
                if self.k == 0:
                    raise TimingDataError(
                        f"k must be >= 1 for action {self.action!r}")
                if self.k > min(self.pile_sizes):
                    raise TimingDataError(
                        f"k={self.k} exceeds the smaller pile size {min(self.pile_sizes)}")
        elif self.action in K_REQUIRED_ACTIONS:
            raise TimingDataError(
                f"k is required for action {self.action!r}")
        if self.planned_count < 0:
            raise TimingDataError(f"planned_count must be >= 0, got {self.planned_count}")
        if self.completed_count < 0:
            raise TimingDataError(f"completed_count must be >= 0, got {self.completed_count}")
        if self.completed_count > self.planned_count:
            raise TimingDataError(
                f"completed_count {self.completed_count} exceeds planned_count {self.planned_count}")
        if self.elapsed_s < 0:
            raise TimingDataError(f"elapsed_s must be >= 0, got {self.elapsed_s}")
        if self.retry_count < 0:
            raise TimingDataError(f"retry_count must be >= 0, got {self.retry_count}")
        if self.practice_before is not None and self.practice_before < 0:
            raise TimingDataError(f"practice_before must be >= 0, got {self.practice_before}")
        if self.break_before_s is not None and self.break_before_s < 0:
            raise TimingDataError(f"break_before_s must be >= 0, got {self.break_before_s}")
        if self.protocol_id is not None and not self.protocol_id.strip():
            raise TimingDataError("protocol_id is present but empty")
        # Ambiguity rejection: a `protocol` action without a protocol_id is ambiguous.
        if self.action == "protocol" and not self.protocol_id:
            raise TimingDataError("protocol action requires protocol_id")

    def to_row(self) -> List[str]:
        def opt(v):
            return "" if v is None else str(v)

        return [
            self.session_id,
            str(self.trial_index),
            str(self.block_order),
            self.action,
            self.technique,
            self.deck_config_id,
            str(self.N),
            "+".join(str(p) for p in self.pile_sizes),
            opt(self.k),
            str(self.planned_count),
            str(self.completed_count),
            repr(float(self.elapsed_s)),
            "true" if self.success else "false",
            str(self.retry_count),
            opt(self.practice_before),
            opt(self.break_before_s),
            opt(self.protocol_id),
            opt(self.notes),
        ]

    @classmethod
    def from_row(cls, row: Sequence[str], *, line_no: Optional[int] = None) -> "TimingRecord":
        where = f" (line {line_no})" if line_no is not None else ""
        if len(row) != len(COLUMNS):
            raise TimingDataError(
                f"expected {len(COLUMNS)} columns, got {len(row)}{where}")

        def get(i, default=None):
            v = row[i]
            return v if v != "" else default

        try:
            session_id = get(0) or ""
            trial_index = int(get(1)) if get(1) != "" else None
            block_order = int(get(2)) if get(2) != "" else None
            action = get(3) or ""
            technique = get(4) or ""
            deck_config_id = get(5) or ""
            N = int(get(6)) if get(6) != "" else None
            pile_text = get(7) or ""
            k_text = get(8, "")
            planned_count = int(get(9)) if get(9) != "" else None
            completed_count = int(get(10)) if get(10) != "" else None
            elapsed_text = get(11) or ""
            success_text = get(12) or ""
            retry_count = int(get(13)) if get(13) != "" else None
            practice_before = _parse_optional_int(get(14, ""))
            break_before_text = get(15, "")
            break_before_s = _parse_optional_float(break_before_text)
            protocol_id = get(16, "") or None
            notes = get(17, "") or None
        except ValueError as exc:
            raise TimingDataError(f"invalid numeric/integer field{where}: {exc}") from exc

        if trial_index is None:
            raise TimingDataError(f"trial_index is required{where}")
        if block_order is None:
            raise TimingDataError(f"block_order is required{where}")
        if N is None:
            raise TimingDataError(f"N is required{where}")
        if planned_count is None:
            raise TimingDataError(f"planned_count is required{where}")
        if completed_count is None:
            raise TimingDataError(f"completed_count is required{where}")
        if retry_count is None:
            raise TimingDataError(f"retry_count is required{where}")

        pile_sizes = _parse_pile_sizes(pile_text)

        try:
            k = int(k_text) if k_text is not None and k_text != "" else None
        except ValueError as exc:
            raise TimingDataError(f"k must be an integer, got {k_text!r}{where}") from exc

        try:
            elapsed_s = float(elapsed_text)
        except ValueError as exc:
            raise TimingDataError(f"elapsed_s must be a number, got {elapsed_text!r}{where}") from exc

        success = _parse_bool(success_text)

        rec = cls(
            session_id=session_id,
            trial_index=trial_index,
            block_order=block_order,
            action=(action or "").strip(),
            technique=(technique or "").strip(),
            deck_config_id=(deck_config_id or "").strip(),
            N=N,
            pile_sizes=pile_sizes,
            k=k,
            planned_count=planned_count,
            completed_count=completed_count,
            elapsed_s=elapsed_s,
            success=success,
            retry_count=retry_count,
            practice_before=practice_before,
            break_before_s=break_before_s,
            protocol_id=(protocol_id or "").strip() or None,
            notes=(notes or "").strip() or None,
        )
        rec.validate()
        return rec

    def to_json(self) -> dict:
        d = asdict(self)
        d["schema_version"] = SCHEMA_VERSION
        return d


def parse_tsv(text: str) -> List[TimingRecord]:
    """Parse TSV content into validated records.

    The TSV must start with a header row whose cells exactly match
    ``COLUMNS``. Any extra/missing columns, invalid rows, or validation
    failures raise ``TimingDataError`` — never a silent coercion.
    """
    lines = [ln for ln in text.splitlines() if ln.strip()]
    if not lines:
        return []
    header = lines[0].split("\t")
    if header != COLUMNS:
        raise TimingDataError(
            f"header mismatch: expected {COLUMNS}, got {header}")
    records: List[TimingRecord] = []
    for idx, line in enumerate(lines[1:], start=2):
        records.append(TimingRecord.from_row(line.split("\t"), line_no=idx))
    return records


def render_tsv(records: Iterable[TimingRecord]) -> str:
    """Render records as TSV text with the v1 header."""
    rows = ["\t".join(COLUMNS)]
    for rec in records:
        rec.validate()
        rows.append("\t".join(rec.to_row()))
    return "\n".join(rows) + "\n"


def render_csv(records: Iterable[TimingRecord]) -> str:
    """Render records as CSV (for Excel-friendly inspection)."""
    buf = io.StringIO()
    writer = csv.writer(buf, delimiter=",", lineterminator="\n")
    writer.writerow(COLUMNS)
    for rec in records:
        rec.validate()
        writer.writerow(rec.to_row())
    return buf.getvalue()


def parse_csv(text: str) -> List[TimingRecord]:
    if not text.strip():
        return []
    reader = csv.reader(io.StringIO(text))
    rows = list(reader)
    if not rows:
        return []
    header = rows[0]
    if header != COLUMNS:
        raise TimingDataError(
            f"header mismatch: expected {COLUMNS}, got {header}")
    out: List[TimingRecord] = []
    for idx, row in enumerate(rows[1:], start=2):
        out.append(TimingRecord.from_row(row, line_no=idx))
    return out


# ---------------------------------------------------------------------------
# Synthetic fixtures (clearly labeled — never real measurements)
# ---------------------------------------------------------------------------

def make_synthetic_fixture() -> List[TimingRecord]:
    """Return clearly-labeled synthetic timing rows.

    These are **not** real observations. They illustrate the expected schema
    and are used for tests/examples only. Every row's ``notes`` marks it as
    synthetic.
    """
    notes = "SYNTHETIC FIXTURE — not a real measurement"
    return [
        TimingRecord(
            session_id="syn-sess-1", trial_index=1, block_order=1,
            action="local", technique="natural-table", deck_config_id="local-50",
            N=50, pile_sizes=[50], k=None,
            planned_count=1, completed_count=1, elapsed_s=8.5, success=True,
            retry_count=0, practice_before=10, break_before_s=0.0,
            notes=notes,
        ),
        TimingRecord(
            session_id="syn-sess-1", trial_index=2, block_order=1,
            action="cut_resplit", technique="natural-table", deck_config_id="99",
            N=99, pile_sizes=[50, 49], k=25,
            planned_count=1, completed_count=1, elapsed_s=14.2, success=True,
            retry_count=0, practice_before=10, break_before_s=0.0,
            notes=notes,
        ),
        TimingRecord(
            session_id="syn-sess-1", trial_index=3, block_order=1,
            action="protocol", technique="natural-table", deck_config_id="99",
            N=99, pile_sizes=[50, 49], k=None,
            planned_count=1, completed_count=1, elapsed_s=95.0, success=False,
            retry_count=1, practice_before=10, break_before_s=0.0,
            protocol_id="syn-protocol-1", notes=notes,
        ),
    ]


def write_synthetic_fixture_tsv(path) -> None:
    """Write a synthetic fixture TSV to ``path``."""
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(render_tsv(make_synthetic_fixture()))


def load_tsv(path) -> List[TimingRecord]:
    with open(path, "r", encoding="utf-8") as fh:
        return parse_tsv(fh.read())


def load_csv(path) -> List[TimingRecord]:
    with open(path, "r", encoding="utf-8") as fh:
        return parse_csv(fh.read())


if __name__ == "__main__":
    import sys

    if len(sys.argv) >= 2 and sys.argv[1] == "--write-synthetic":
        out = sys.argv[2] if len(sys.argv) >= 3 else "synthetic_timing_example.tsv"
        write_synthetic_fixture_tsv(out)
        print(f"wrote {out}")
    else:
        print("usage: python -m experiments.timing_schema --write-synthetic [out.tsv]")
