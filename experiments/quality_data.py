"""Optional quality-data interface (contract §5 bullet 3, semantic-acceptance §6).

Observed shuffle-quality data — cut/source words or runs/tails — with validity
and missingness, feeding a normalized fitted source model or a supplied
parameter interval, with uncertainty, missingness diagnostics, and robust
analysis that degrades gracefully to declared intervals when no actual
observations exist (no photographs, no personal measurements).

The fitted model targets the history-conditional clumped Markov source of
``experiments/clumped_sources.py``: ``P(w_1 = 1) = p`` and
``P(w_{i+1} = w_i) = q``, where ``q ∈ [0, 1]`` is the run-continuation
probability.  Under that law a run length is geometric,
``P(L = ℓ) = q^(ℓ-1) (1-q)``, with ``E[L] = 1/(1-q)``.  The exact fit
maximizes the actual observed conditional likelihood: for a word, count the
observed adjacent equal pairs ``C`` and switches ``S`` (no fictitious
termination at the word end, no transition between records); for each
independent complete run of length ``ℓ``, add ``ℓ-1`` to ``C`` and ``1`` to
``S``.  The likelihood conditional on starts is ``q^C (1-q)^S``, so

    q_hat = C / (C + S)   (in [0, 1]; the endpoints q=0 and q=1 are valid).

With no informative transitions the model is explicitly unavailable — never
a fabricated estimate.  A word is a possibly partial observed source prefix:
its length must not exceed a declared deck size, but shorter prefixes are
valid observations.  Word observations have a censored final run (the word
may end mid-run) and contribute only their observed adjacent transitions.
Runs/tails observations are complete run-length draws and can be separate
draws (no total-deck-size bound is imposed on them).  A forced untouched
packet tail is a different observation process: exclude or identify forced
transitions before fitting.  The empirical run-count/mean summary is kept
distinct from the inferred mean ``1/(1-q)`` (None/infinite at ``q=1``).

Uncertainty is DECLARED, never fabricated: the default band is the full
[0, 1] interval; callers may narrow it with an explicitly declared delta.
A declared interval is not a confidence interval.  Synthetic fixtures are
labeled ``synthetic`` and are never presented as human measurements.

TSV record format (header required)::

    record_id<TAB>kind<TAB>deck_size<TAB>payload<TAB>notes

``kind`` ∈ {word, runs, tails}; ``payload`` is a semicolon-separated list of
nonnegative integers (word symbols 0/1; run lengths ≥ 1); ``deck_size`` may be
blank (missingness is reported, not silently defaulted); ``notes`` may be
blank.  A ``synthetic`` column is optional; when present and non-empty the
record is labeled synthetic.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

ROOT = Path(__file__).resolve().parents[1]

KINDS = ("word", "runs", "tails")


class QualityDataError(ValueError):
    """Invalid, ambiguous, or malformed quality-data input."""


# --- records ----------------------------------------------------------------
@dataclass(frozen=True)
class QualityRecord:
    """One validated quality observation."""

    record_id: str
    kind: str
    payload: Tuple[int, ...]
    deck_size: Optional[int] = None  # None = missing (reported, not defaulted)
    notes: str = ""
    synthetic: bool = False
    censored_tail: bool = False  # word observations: final run may be censored

    def to_dict(self) -> Dict[str, object]:
        return {
            "record_id": self.record_id,
            "kind": self.kind,
            "payload": list(self.payload),
            "deck_size": self.deck_size,
            "notes": self.notes,
            "synthetic": self.synthetic,
            "censored_tail": self.censored_tail,
        }


def _parse_int_list(text: str, what: str) -> Tuple[int, ...]:
    text = text.strip()
    if not text:
        raise QualityDataError(f"{what}: empty payload")
    parts = [p.strip() for p in text.split(";")]
    out: List[int] = []
    for p in parts:
        if not p.lstrip("+-").isdigit():
            raise QualityDataError(f"{what}: {p!r} is not an integer")
        out.append(int(p))
    return tuple(out)


def _parse_optional_int(text: str, what: str) -> Optional[int]:
    text = text.strip()
    if not text:
        return None
    if not text.lstrip("+-").isdigit():
        raise QualityDataError(f"{what}: {text!r} is not an integer")
    return int(text)


def parse_record(row: Sequence[str]) -> QualityRecord:
    """Validate one TSV row (5 or 6 columns) into a QualityRecord."""
    if len(row) not in (5, 6):
        raise QualityDataError(
            f"expected 5 or 6 columns, got {len(row)}: {row!r}")
    record_id, kind, deck_text, payload_text, notes = row[:5]
    synthetic = len(row) == 6 and row[5].strip().lower() in ("1", "true", "yes")
    record_id = record_id.strip()
    kind = kind.strip()
    if not record_id:
        raise QualityDataError("record_id is empty")
    if kind not in KINDS:
        raise QualityDataError(
            f"record {record_id}: unknown kind {kind!r} (expected one of {KINDS})")
    deck_size = _parse_optional_int(deck_text, f"record {record_id}: deck_size")
    if deck_size is not None and deck_size < 2:
        raise QualityDataError(
            f"record {record_id}: deck_size must be >= 2 (got {deck_size})")
    payload = _parse_int_list(payload_text, f"record {record_id}: payload")
    censored = False
    if kind == "word":
        if any(b not in (0, 1) for b in payload):
            raise QualityDataError(
                f"record {record_id}: word symbols must be 0 or 1, got {payload}")
        if len(payload) < 2:
            raise QualityDataError(
                f"record {record_id}: word payload must have length >= 2")
        # A word is a possibly PARTIAL observed source prefix: a word longer
        # than the declared deck is inconsistent, but a shorter prefix is a
        # valid observation (do not forbid partial observations).
        if deck_size is not None and len(payload) > deck_size:
            raise QualityDataError(
                f"record {record_id}: word length {len(payload)} exceeds "
                f"declared deck_size {deck_size}")
        # A word observation's final run is censored: the word may end mid-run.
        censored = True
    else:  # runs / tails: complete run-length draws
        if any(r < 1 for r in payload):
            raise QualityDataError(
                f"record {record_id}: run lengths must be >= 1, got {payload}")
    return QualityRecord(
        record_id=record_id, kind=kind, payload=payload,
        deck_size=deck_size, notes=notes.strip(), synthetic=synthetic,
        censored_tail=censored)


def parse_tsv(text: str) -> List[QualityRecord]:
    """Parse a quality-data TSV (header required); reject invalid rows."""
    lines = [ln for ln in text.splitlines() if ln.strip()]
    if not lines:
        raise QualityDataError("empty quality-data file")
    header = [h.strip().lower() for h in lines[0].split("\t")]
    expected = ["record_id", "kind", "deck_size", "payload", "notes"]
    if header[:5] != expected:
        raise QualityDataError(
            f"bad header {lines[0]!r}; expected {expected} (+ optional synthetic)")
    if len(header) == 6 and header[5] != "synthetic":
        raise QualityDataError(f"bad 6th header column {header[5]!r}")
    records = []
    seen: set = set()
    for ln in lines[1:]:
        rec = parse_record(ln.split("\t"))
        if rec.record_id in seen:
            raise QualityDataError(f"duplicate record_id {rec.record_id!r}")
        seen.add(rec.record_id)
        records.append(rec)
    if not records:
        raise QualityDataError("no data rows after the header")
    return records


def render_tsv(records: Iterable[QualityRecord]) -> str:
    out = ["record_id\tkind\tdeck_size\tpayload\tnotes\tsynthetic"]
    for r in records:
        out.append("\t".join([
            r.record_id, r.kind,
            "" if r.deck_size is None else str(r.deck_size),
            ";".join(str(b) for b in r.payload),
            r.notes, "true" if r.synthetic else "false"]))
    return "\n".join(out) + "\n"


# --- runs extraction --------------------------------------------------------
def word_to_runs(word: Sequence[int]) -> Tuple[Tuple[int, ...], bool]:
    """Split a 0/1 word into run lengths; the final run is censored."""
    if not word:
        raise QualityDataError("empty word")
    runs: List[int] = []
    current = 1
    for i in range(1, len(word)):
        if word[i] == word[i - 1]:
            current += 1
        else:
            runs.append(current)
            current = 1
    runs.append(current)
    return tuple(runs), True


def collected_runs(records: Sequence[QualityRecord]) -> Tuple[Tuple[int, ...], int, int]:
    """All run lengths across records: (runs, n_runs, total_length)."""
    runs: List[int] = []
    for r in records:
        if r.kind == "word":
            extracted, _ = word_to_runs(r.payload)
            runs.extend(extracted)
        else:
            runs.extend(r.payload)
    if not runs:
        raise QualityDataError("no run-length observations collected")
    return tuple(runs), len(runs), sum(runs)


# --- fitted / supplied models ----------------------------------------------
@dataclass(frozen=True)
class SuppliedInterval:
    """A caller-supplied clumpiness parameter interval [lo, hi] ⊆ [0, 1]."""

    lo: Fraction
    hi: Fraction

    def __post_init__(self):
        if not (isinstance(self.lo, Fraction) and isinstance(self.hi, Fraction)):
            raise QualityDataError("interval bounds must be Fractions")
        if not (Fraction(0) <= self.lo <= self.hi <= Fraction(1)):
            raise QualityDataError(
                f"interval [{self.lo}, {self.hi}] must satisfy 0 <= lo <= hi <= 1")


@dataclass(frozen=True)
class FittedSourceModel:
    """Normalized fitted clumpiness model from observed transitions."""

    q_hat: Fraction          # exact conditional-MLE estimate, in [0, 1]
    n_runs: int
    total_length: int
    mean_run_length: Fraction
    band: SuppliedInterval   # declared uncertainty band (default: full [0,1])
    censored_tail: bool      # any contributing word observation was censored
    continuations: int = 0   # observed C: equal-pair + within-run continuations
    terminations: int = 0    # observed S: switches + complete-run terminations

    def to_dict(self) -> Dict[str, object]:
        return {
            "q_hat": str(self.q_hat),
            "n_runs": self.n_runs,
            "total_length": self.total_length,
            "mean_run_length": str(self.mean_run_length),
            "band": [str(self.band.lo), str(self.band.hi)],
            "censored_tail": self.censored_tail,
            "continuations": self.continuations,
            "terminations": self.terminations,
        }


def fit_clumpiness(
    records: Sequence[QualityRecord],
    band: Optional[SuppliedInterval] = None,
) -> FittedSourceModel:
    """Exact conditional-MLE fit q_hat = C/(C+S) from observed transitions.

    Maximizes the actual observed conditional likelihood: for a word of
    length l, count the observed adjacent equal pairs ``C`` and switches
    ``S`` — no fictitious termination at the word end and no transition
    between records.  For each independent complete run of length ``l``,
    add ``l-1`` to ``C`` and ``1`` to ``S``.  The likelihood conditional on
    starts is ``q^C (1-q)^S``, so ``q_hat = C/(C+S)`` — including the
    endpoints ``q=0`` and ``q=1``.  With no informative transitions the
    model is explicitly unavailable (QualityDataError), never a fabricated
    estimate.

    The empirical run-count/mean summary (``n_runs``, ``total_length``,
    ``mean_run_length``) is reported separately from the inferred mean
    ``1/(1-q)`` (None/infinite at ``q=1``).  The band is DECLARED
    uncertainty; the default is the full [0, 1] interval (no fabricated
    statistics).
    """
    if not records:
        raise QualityDataError("need at least one run-length observation")
    C = 0
    S = 0
    runs: List[int] = []
    censored = False
    for r in records:
        if r.kind == "word":
            # Observed adjacent transitions only: no fictitious termination
            # at the word end, no transition between records.
            for a, b in zip(r.payload, r.payload[1:]):
                if a == b:
                    C += 1
                else:
                    S += 1
            extracted, _ = word_to_runs(r.payload)
            runs.extend(extracted)
            if r.censored_tail:
                censored = True
        else:  # runs / tails: complete run-length draws (possibly separate)
            for l in r.payload:
                C += l - 1
                S += 1
            runs.extend(r.payload)
    if C + S == 0:
        raise QualityDataError(
            "no informative transitions: the clumpiness model is "
            "unavailable (no fabricated estimate)")
    q_hat = Fraction(C, C + S)
    k = len(runs)
    total = sum(runs)
    if band is None:
        band = SuppliedInterval(Fraction(0), Fraction(1))
    return FittedSourceModel(
        q_hat=q_hat, n_runs=k, total_length=total,
        mean_run_length=Fraction(total, k) if k else Fraction(0),
        band=band, censored_tail=censored,
        continuations=C, terminations=S)


def normalized_fit_check(n: int, p: Fraction, q: Fraction) -> bool:
    """Exact check: the implied clumped Markov word law normalizes to 1."""
    import sys
    sys.path.insert(0, str(ROOT / "experiments"))
    from clumped_sources import markov_word_law  # noqa: PLC0415
    if not (Fraction(0) <= p <= Fraction(1)):
        raise QualityDataError(f"p={p} outside [0,1]")
    if not (Fraction(0) <= q <= Fraction(1)):
        raise QualityDataError(f"q={q} outside [0,1]")
    law = markov_word_law(n, p, q)
    return sum(law.values()) == 1


def implied_mean_run_length(q: Fraction) -> Optional[Fraction]:
    """E[L] = 1/(1-q) for the geometric run law; None at q = 1 — the inferred
    mean is infinite/undefined there, distinct from the empirical mean."""
    if q >= 1:
        return None
    return Fraction(1) / (1 - q)


# --- missingness diagnostics ------------------------------------------------
@dataclass(frozen=True)
class MissingnessReport:
    n_records: int
    missing_deck_size: Tuple[str, ...]
    synthetic_records: Tuple[str, ...]
    censored_word_records: Tuple[str, ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "n_records": self.n_records,
            "missing_deck_size": list(self.missing_deck_size),
            "synthetic_records": list(self.synthetic_records),
            "censored_word_records": list(self.censored_word_records),
        }

    def readiness(self) -> str:
        """Honest readiness assessment; missing fields are reported, not hidden."""
        parts = [f"{self.n_records} record(s)"]
        if self.missing_deck_size:
            parts.append(
                f"deck_size missing for {len(self.missing_deck_size)} "
                f"(fitting proceeds deck-size-agnostically)")
        if self.censored_word_records:
            parts.append(
                f"{len(self.censored_word_records)} word observation(s) have a "
                "censored final run (fit flagged, not silently trusted)")
        if self.synthetic_records:
            parts.append(
                f"{len(self.synthetic_records)} synthetic record(s) — labeled, "
                "never presented as human measurements")
        return "; ".join(parts)


def missingness_report(records: Sequence[QualityRecord]) -> MissingnessReport:
    return MissingnessReport(
        n_records=len(records),
        missing_deck_size=tuple(
            r.record_id for r in records if r.deck_size is None),
        synthetic_records=tuple(r.record_id for r in records if r.synthetic),
        censored_word_records=tuple(
            r.record_id for r in records if r.kind == "word"))


# --- robust analysis (works with NO actual data) ----------------------------
@dataclass(frozen=True)
class RobustQInterval:
    lo: Fraction
    hi: Fraction
    status: str  # "supplied_interval" | "fitted_band" | "declared_default"
    q_hat: Optional[Fraction] = None

    def to_dict(self) -> Dict[str, object]:
        return {
            "lo": str(self.lo), "hi": str(self.hi), "status": self.status,
            "q_hat": None if self.q_hat is None else str(self.q_hat),
        }


def robust_q_interval(
    records: Optional[Sequence[QualityRecord]],
    supplied: Optional[SuppliedInterval] = None,
    band: Optional[SuppliedInterval] = None,
) -> RobustQInterval:
    """Robust clumpiness interval for downstream analysis.

    Priority: an explicit supplied interval dominates; otherwise fitted data
    contribute their declared band (with the exact point estimate); otherwise
    the declared default [0, 1] — useful robust analysis with no actual
    observations, without fabricating any.
    """
    if supplied is not None:
        return RobustQInterval(supplied.lo, supplied.hi, "supplied_interval")
    if records:
        model = fit_clumpiness(records, band=band)
        return RobustQInterval(
            model.band.lo, model.band.hi, "fitted_band", q_hat=model.q_hat)
    return RobustQInterval(Fraction(0), Fraction(1), "declared_default")


def worst_case_discrepancy(
    n: int, p: Fraction, interval: RobustQInterval, grid_points: int = 5,
) -> Fraction:
    """Worst-case exact TV between clumped and IID source laws over the
    interval, on a declared finite grid including both endpoints and the
    fitted point (when present).  Exact rational; small ``n`` only."""
    import sys
    sys.path.insert(0, str(ROOT / "experiments"))
    from clumped_sources import source_discrepancy  # noqa: PLC0415
    if n < 1:
        raise QualityDataError(f"word length must be >= 1 (got {n})")
    if grid_points < 2:
        raise QualityDataError(f"grid_points must be >= 2 (got {grid_points})")
    lo, hi = interval.lo, interval.hi
    qs: List[Fraction] = [lo + (hi - lo) * Fraction(i, grid_points - 1)
                          for i in range(grid_points)]
    if interval.q_hat is not None and lo <= interval.q_hat <= hi:
        qs.append(interval.q_hat)
    worst = Fraction(0)
    for q in qs:
        tv, _, _ = source_discrepancy(n, p, q)
        worst = max(worst, tv)
    return worst


# --- CLI ---------------------------------------------------------------------
def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--records", type=Path, default=None,
                    help="quality-data TSV (omit for a no-data robust analysis)")
    ap.add_argument("--supplied", nargs=2, metavar=("LO", "HI"), default=None,
                    help="supplied clumpiness interval [lo, hi] (Fractions)")
    ap.add_argument("--band", nargs=2, metavar=("LO", "HI"), default=None,
                    help="declared uncertainty band narrowing the fit")
    ap.add_argument("--n", type=int, default=6,
                    help="word length for the discrepancy oracle (default 6)")
    ap.add_argument("--p", default="1/2", help="source bias p (Fraction)")
    ap.add_argument("--report-path", type=Path, default=None,
                    help="write the machine-readable report here")
    args = ap.parse_args(argv)

    records: List[QualityRecord] = []
    if args.records is not None:
        records = parse_tsv(args.records.read_text())
    supplied = None
    if args.supplied is not None:
        supplied = SuppliedInterval(Fraction(args.supplied[0]),
                                    Fraction(args.supplied[1]))
    band = None
    if args.band is not None:
        band = SuppliedInterval(Fraction(args.band[0]), Fraction(args.band[1]))
    p = Fraction(args.p)

    fitted = None
    if records:
        fitted = fit_clumpiness(records, band=band)
    diag = missingness_report(records) if records else MissingnessReport(
        0, (), (), ())
    interval = robust_q_interval(records, supplied=supplied, band=band)
    worst = worst_case_discrepancy(args.n, p, interval)

    report = {
        "fitted_model": None if fitted is None else fitted.to_dict(),
        "missingness": diag.to_dict(),
        "readiness": diag.readiness() if records else
            "no observations; robust analysis uses the declared default interval",
        "robust_interval": interval.to_dict(),
        "worst_case_discrepancy": str(worst),
        "n": args.n,
        "p": str(p),
        "note": ("exact rational oracles; synthetic data labeled; no fabricated "
                 "human measurements"),
    }
    print(json.dumps(report, indent=2))
    if args.report_path is not None:
        args.report_path.write_text(json.dumps(report, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
