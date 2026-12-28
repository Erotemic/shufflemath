"""Have Lean check an answer of the planner: the very steps, prices and numbers that are printed.

:func:`statement` writes a Lean file with those steps and two theorems, ``plan_works`` and
``nothing_faster`` (``Answer.lean``, ``AnswerOnePile.lean``, ``AnswerTwoPiles.lean`` and ``AnswerOverlap.lean`` in ``Shufflemath/HumanTime``); :func:`check` runs Lean on it.  A bug in
the Python that chose, translated or priced the plan makes the file fail.  What is left to trust is
Lean, the definitions in ``Definitions.lean`` and ``Script.lean``, and the wording of the steps.
"""
from __future__ import annotations

import re
import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path
from typing import Optional, Tuple

from .profile import cost_tokens
from .proved import proved_lower, proved_plan

ROOT = Path(__file__).resolve().parents[2]
NAMES = {"riffle": "s", "cut": "s k", "stack": "s t", "move_chunk": "s"}


def _q(x) -> str:
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"({x.numerator} / {x.denominator})"


def _formula(text: str) -> str:
    """Render a validated profile expression, including nested min and max."""
    parts, calls = [], []
    previous = None
    for kind, token in cost_tokens(text):
        if kind == "num":
            token = _q(token)
        elif kind == "var":
            token = f"({token} : ℚ)"
        elif kind == "fn":
            token = "(" + token + " "
        elif token == "(":
            # f(a,b) becomes (f (a) (b)). Ordinary groups close only once.
            calls.append(previous == "fn")
        elif token == ")":
            token = "))" if calls.pop() else ")"
        elif token == ",":
            token = ") ("
        else:
            token = f" {token} "
        parts.append(token)
        previous = kind
    return "".join(parts)


def _prices(profile) -> str:
    constant = [profile.costs_constant.get(x) for x in NAMES]
    if None not in constant:
        return "constant " + " ".join(map(_q, constant))
    # an action without a price is not used in the plan; it gets 0 only because Lean wants four prices
    out = []
    for op, names in NAMES.items():
        formula = profile.costs_formula.get(op)
        body = _formula(formula) if formula else _q(profile.costs_constant.get(op, 0))
        # Mixed profiles can have a fixed price for some operations or
        # a formula using only one of the two sizes. Keep the Lean file quiet.
        args = " ".join(name if re.search(rf"\b{name}\b", body) else "_" for name in names.split())
        out.append(f"fun {args} => {body}")
    return "⟨" + ", ".join(out) + "⟩"


def _schedule_proof(n, parallel, handoff):
    def row(r):
        groups = [list(group) for group in r.assignments]
        return f"⟨{r.first}, {r.last}, {groups}, {_q(r.shuffle)}, {_q(r.handling)}⟩"

    rounds = ",\n  ".join(map(row, parallel.rounds))
    fees = sum(r.handling for r in parallel.rounds)
    return [
        "", "/-- Pile assignments between handling steps. The dealer is first. -/",
        f"def rounds : List Parallel.Round := [\n  {rounds}]",
        "", "/-- The assignments cover the scheduled piles and have the stated elapsed time. -/",
        f"theorem shared_time : Parallel.valid {n} {parallel.players} prices {_q(handoff)} steps rounds",
        f"    {_q(parallel.serial_handling)} {_q(fees)} {_q(parallel.seconds)} = true := by",
        "  decide +kernel",
    ]


def statement(profile, result, *, parallel=None, handoff=F(0)) -> str:
    """The Lean file for a :class:`~.planner.PlannerResult` with ``proved=True``."""
    n, cap, eps = result.n, profile.max_riffle_cards, result.eps
    lines = ["import Shufflemath.HumanTime.PriceFloor", "import Shufflemath.HumanTime.AnswerOnePile", "import Shufflemath.HumanTime.AnswerTwoPiles",
             "import Shufflemath.HumanTime.AnswerOverlap", "", "open Shufflemath Shufflemath.HumanTime", "", "set_option maxRecDepth 1000000", "",
             "/-- Seconds a riffle, a cut, a stack and a carried packet. -/",
             f"def prices : Profile := {_prices(profile)}"]
    if result.incumbent_seconds is not None:
        steps = ", ".join(f".{a.kind} {' '.join(map(str, a.args))}" for a in result.actions)
        lines += ["", "/-- The steps that were printed; piles are numbered from 0 here. -/", f"def steps : Steps := [{steps}]", "",
                  f"/-- They leave {n} cards within {eps} of uniform and take {result.incumbent_seconds} seconds. -/",
                  f"theorem plan_works : steps.Works {cap} {n} {_q(eps)} prices {_q(result.incumbent_seconds)} :=",
                  f"  {proved_plan(profile, n, eps).proof}"]
    if parallel is not None:
        if result.incumbent_seconds is None:
            raise ValueError("need a plan to schedule")
        lines.insert(0, "import Shufflemath.HumanTime.Parallel")
        lines += _schedule_proof(n, parallel, handoff)
    if result.lower_bound_seconds is not None:
        low = result.lower_bound_seconds
        lines += ["", f"/-- No legal way takes less than {low} seconds. -/",
                  f"theorem nothing_faster : AtLeast {cap} {n} {_q(eps)} prices {_q(low)} :=",
                  f"  {proved_lower(profile, n, eps).proof}"]
    return "\n".join(lines) + "\n"


def check(profile, result, keep: Optional[str] = None, timeout: float = 600, *,
          parallel=None, handoff=F(0)) -> Tuple[bool, str]:
    """Whether Lean accepts :func:`statement`, and what it said.  ``keep``: also save the file there."""
    text = statement(profile, result, parallel=parallel, handoff=handoff)
    if keep:
        Path(keep).write_text(text)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Answer.lean"
        path.write_text(text)
        try:
            run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True, timeout=timeout)
        except FileNotFoundError:
            return False, "Lean is not installed here (`lake` was not found)"
        except subprocess.TimeoutExpired:
            return False, f"Lean took more than {timeout:g} seconds"
    said = (run.stdout + run.stderr).strip()
    return run.returncode == 0 and not said, said
