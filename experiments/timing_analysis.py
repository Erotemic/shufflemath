"""Reproducible timing analysis (task 7.3).

Derives per-action seconds, session/practice effects, failed-trial accounting,
and protocol-level cost predictions from raw timing rows. Everything here is a
function of the raw rows (passed as ``list[timing_schema.TimingRecord]``) — no
state is cached between calls, and no real measurements are fabricated.
"""
from __future__ import annotations

import statistics
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence

from experiments.timing_schema import TimingRecord, TimingDataError


@dataclass
class ActionCost:
    """Aggregate cost for one action (over all matching raw rows)."""

    action: str
    n_rows: int
    n_failures: int
    planned_total: int
    completed_total: int
    elapsed_total: float
    seconds_per_completed: Optional[float]  # None if nothing completed
    median_elapsed_s: float
    mean_elapsed_s: float
    median_seconds_per_completed: Optional[float]
    retry_total: int


@dataclass
class SessionSummary:
    """Per-session roll-up."""

    session_id: str
    action_costs: List[ActionCost]
    total_elapsed_s: float
    failed_rows: int
    retry_total: int
    practice_before_max: Optional[int]


@dataclass
class ProtocolPrediction:
    """Predicted/observed protocol-level accounting for one protocol_id."""

    protocol_id: str
    n_runs: int
    successful: int
    failed: int
    median_elapsed_s: float
    mean_elapsed_s: float
    retry_total: int
    notes: Optional[str]


def _seconds_per_completed(planned: int, completed: int, elapsed: float) -> Optional[float]:
    if completed <= 0:
        return None
    return elapsed / completed


def action_costs(records: Sequence[TimingRecord]) -> List[ActionCost]:
    """Aggregate raw rows by action."""
    by_action: Dict[str, List[TimingRecord]] = {}
    for rec in records:
        rec.validate()
        by_action.setdefault(rec.action, []).append(rec)

    out: List[ActionCost] = []
    for action, rows in sorted(by_action.items()):
        planned = sum(r.planned_count for r in rows)
        completed = sum(r.completed_count for r in rows)
        elapsed = sum(r.elapsed_s for r in rows)
        seconds_per = [r.elapsed_s / r.completed_count for r in rows if r.completed_count > 0]
        out.append(ActionCost(
            action=action,
            n_rows=len(rows),
            n_failures=sum(1 for r in rows if not r.success),
            planned_total=planned,
            completed_total=completed,
            elapsed_total=elapsed,
            seconds_per_completed=(elapsed / completed if completed > 0 else None),
            median_elapsed_s=statistics.median(r.elapsed_s for r in rows),
            mean_elapsed_s=statistics.mean(r.elapsed_s for r in rows),
            median_seconds_per_completed=(statistics.median(seconds_per) if seconds_per else None),
            retry_total=sum(r.retry_count for r in rows),
        ))
    return out


def session_summaries(records: Sequence[TimingRecord]) -> List[SessionSummary]:
    by_session: Dict[str, List[TimingRecord]] = {}
    for rec in records:
        rec.validate()
        by_session.setdefault(rec.session_id, []).append(rec)

    out: List[SessionSummary] = []
    for session_id, rows in sorted(by_session.items()):
        practice_values = [r.practice_before for r in rows if r.practice_before is not None]
        out.append(SessionSummary(
            session_id=session_id,
            action_costs=action_costs(rows),
            total_elapsed_s=sum(r.elapsed_s for r in rows),
            failed_rows=sum(1 for r in rows if not r.success),
            retry_total=sum(r.retry_count for r in rows),
            practice_before_max=max(practice_values) if practice_values else None,
        ))
    return out


def protocol_predictions(records: Sequence[TimingRecord]) -> List[ProtocolPrediction]:
    """Aggregate ``protocol``-action rows by protocol_id."""
    by_protocol: Dict[str, List[TimingRecord]] = {}
    for rec in records:
        rec.validate()
        if rec.action != "protocol":
            continue
        if rec.protocol_id is None:
            raise TimingDataError(
                f"protocol row (session {rec.session_id!r}, trial {rec.trial_index}) is missing protocol_id")
        by_protocol.setdefault(rec.protocol_id, []).append(rec)

    out: List[ProtocolPrediction] = []
    for protocol_id, rows in sorted(by_protocol.items()):
        elapsed = [r.elapsed_s for r in rows]
        out.append(ProtocolPrediction(
            protocol_id=protocol_id,
            n_runs=len(rows),
            successful=sum(1 for r in rows if r.success),
            failed=sum(1 for r in rows if not r.success),
            median_elapsed_s=statistics.median(elapsed),
            mean_elapsed_s=statistics.mean(elapsed),
            retry_total=sum(r.retry_count for r in rows),
            notes=rows[0].notes if rows else None,
        ))
    return out


def feasibility_flags(records: Sequence[TimingRecord]) -> List[Dict]:
    """Per-session feasibility observations.

    A session is **flagged** if any of its rows is a failure, or if any row had
    a retry. Raw rows are never dropped; feasibility flags are a derived,
    non-destructive view.
    """
    out: List[Dict] = []
    for session in session_summaries(records):
        out.append({
            "session_id": session.session_id,
            "failed_rows": session.failed_rows,
            "retry_total": session.retry_total,
            "total_elapsed_s": session.total_elapsed_s,
            "flag": (session.failed_rows > 0 or session.retry_total > 0),
        })
    return out


def uncertainty_bounds(records: Sequence[TimingRecord]) -> Dict:
    """Return per-action elapsed-time stats (median/mean/range) for uncertainty reporting."""
    stats: Dict[str, Dict] = {}
    for rec in records:
        rec.validate()
        stats.setdefault(rec.action, []).append(rec.elapsed_s)
    out = {}
    for action, values in stats.items():
        if not values:
            continue
        out[action] = {
            "n": len(values),
            "median_s": statistics.median(values),
            "mean_s": statistics.mean(values),
            "min_s": min(values),
            "max_s": max(values),
            "range_s": max(values) - min(values),
        }
    return out


def summarize(records: Sequence[TimingRecord]) -> Dict:
    """Full analysis roll-up for a set of raw records."""
    return {
        "schema_version": 1,
        "n_rows": len(records),
        "actions": [a.__dict__ for a in action_costs(records)],
        "sessions": [s.__dict__ for s in session_summaries(records)],
        "protocols": [p.__dict__ for p in protocol_predictions(records)],
        "feasibility": feasibility_flags(records),
        "uncertainty": uncertainty_bounds(records),
    }


def render_markdown_report(records: Sequence[TimingRecord], *, title: str = "Timing analysis") -> str:
    """Render a Markdown report from raw records."""
    lines = [f"# {title}", ""]
    lines.append("> Synthetic/example fixtures are clearly labeled and are **not** real measurements.")
    lines.append("")
    lines.append(f"Raw rows: {len(records)}")
    lines.append("")
    lines.append("## Per-action cost")
    lines.append("")
    lines.append("| action | rows | failures | planned | completed | elapsed_s | s/completed | median_s | mean_s | retries |")
    lines.append("|---|---|---|---|---|---|---|---|---|---|")
    for a in action_costs(records):
        lines.append(
            f"| {a.action} | {a.n_rows} | {a.n_failures} | {a.planned_total} | {a.completed_total} "
            f"| {a.elapsed_total:.2f} | {(f'{a.seconds_per_completed:.2f}' if a.seconds_per_completed is not None else 'n/a')} "
            f"| {a.median_elapsed_s:.2f} | {a.mean_elapsed_s:.2f} | {a.retry_total} |")
    lines.append("")
    lines.append("## Sessions")
    lines.append("")
    lines.append("| session | elapsed_s | failed | retries | practice_before_max |")
    lines.append("|---|---|---|---|---|")
    for s in session_summaries(records):
        lines.append(
            f"| {s.session_id} | {s.total_elapsed_s:.2f} | {s.failed_rows} | {s.retry_total} "
            f"| {(s.practice_before_max if s.practice_before_max is not None else 'n/a')} |")
    lines.append("")
    lines.append("## Protocols")
    lines.append("")
    lines.append("| protocol | runs | successful | failed | median_s | mean_s | retries |")
    lines.append("|---|---|---|---|---|---|---|")
    for p in protocol_predictions(records):
        lines.append(
            f"| {p.protocol_id} | {p.n_runs} | {p.successful} | {p.failed} "
            f"| {p.median_elapsed_s:.2f} | {p.mean_elapsed_s:.2f} | {p.retry_total} |")
    lines.append("")
    lines.append("## Feasibility")
    lines.append("")
    for f in feasibility_flags(records):
        lines.append(f"- session `{f['session_id']}`: {'FLAGGED' if f['flag'] else 'ok'} (failures={f['failed_rows']}, retries={f['retry_total']})")
    lines.append("")
    return "\n".join(lines)


if __name__ == "__main__":
    import argparse
    import json

    from experiments.timing_schema import load_tsv

    parser = argparse.ArgumentParser(description="Reproducible timing analysis")
    parser.add_argument("tsv", help="raw timing TSV (output of the timing study)")
    parser.add_argument("--report", action="store_true", help="print a Markdown report")
    parser.add_argument("--json", action="store_true", help="print the summary as JSON")
    args = parser.parse_args()

    records = load_tsv(args.tsv)
    if args.report:
        print(render_markdown_report(records))
    elif args.json:
        print(json.dumps(summarize(records), indent=2))
    else:
        print(f"rows: {len(records)}")
        for a in action_costs(records):
            print(f"  {a.action}: {a.n_rows} rows, {a.completed_total} completed, elapsed {a.elapsed_total:.2f}s")
