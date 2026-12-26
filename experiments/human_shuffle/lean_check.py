"""Have Lean check an answer of the planner: the very steps, prices and numbers that are printed.

:func:`statement` writes a Lean file with those steps and two theorems, ``plan_works`` and
``nothing_faster`` (``Shufflemath/HumanTime/Answer.lean``); :func:`check` runs Lean on it.  A bug in
the Python that chose, translated or priced the plan makes the file fail.  What is left to trust is
Lean, the definitions in ``Script.lean`` and ``Steps.lean``, and the wording of the steps.
"""
from __future__ import annotations

import re
import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path
from typing import Optional, Tuple

from .proved import bound_entry, plan_entry

ROOT = Path(__file__).resolve().parents[2]
NAMES = {"riffle": "s", "cut": "s k", "stack": "s t", "move_chunk": "s"}


def _q(x) -> str:
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"({x.numerator} / {x.denominator})"


def _formula(text: str) -> str:
    """A price formula of a profile in Lean."""
    text = re.sub(r"\d+/\d+|\d*\.\d+", lambda m: _q(m.group()), text)
    text = re.sub(r"\b([skt])\b", r"(\1 : ℚ)", text)
    while m := re.search(r"\b(min|max)\(((?:[^(),]|\([^()]*\))*),((?:[^(),]|\([^()]*\))*)\)", text):
        text = f"{text[:m.start()]}({m[1]} ({m[2]}) ({m[3]})){text[m.end():]}"
    return text


def _prices(profile) -> str:
    constant = [profile.costs_constant.get(x) for x in NAMES]
    if None not in constant:
        return "constant " + " ".join(map(_q, constant))
    out = [f"fun {v} => " + (_q(profile.costs_constant[x]) if x in profile.costs_constant else _formula(profile.costs_formula[x]))
           for x, v in NAMES.items()]
    return "⟨" + ", ".join(out) + "⟩"


def statement(profile, result) -> str:
    """The Lean file for a :class:`~.planner.PlannerResult` with ``proved=True``."""
    n, cap, eps = result.n, profile.max_riffle_cards, result.eps
    lines = ["import Shufflemath.HumanTime.Answer", "", "open Shufflemath.HumanTime", "", "set_option maxRecDepth 1000000", "",
             "/-- Seconds a riffle, a cut, a stack and a carried packet. -/",
             f"def prices : Profile := {_prices(profile)}"]
    if result.incumbent_seconds is not None:
        at = plan_entry(profile, n, eps)
        steps = ", ".join(f".{a.kind} {' '.join(map(str, a.args))}" for a in result.actions)
        lines += ["", "/-- The steps that were printed; piles are numbered from 0 here. -/", f"def steps : Steps := [{steps}]", "",
                  f"/-- They leave {n} cards within {eps} of uniform and take {result.incumbent_seconds} seconds. -/",
                  f"theorem plan_works : steps.Works {cap} {n} {_q(eps)} prices {_q(result.incumbent_seconds)} :=",
                  f"  (catalogue_good _ (List.getElem_mem (by decide : {at} < catalogue.length))).works (by decide +kernel) (by decide +kernel)",
                  "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)"]
    if result.lower_bound_seconds is not None:
        low = result.lower_bound_seconds
        at = bound_entry(profile, n, eps)
        good = f"(catalogue_good _ (List.getElem_mem (by decide : {at} < catalogue.length)))"
        lines += ["", f"/-- No legal way takes less than {low} seconds. -/",
                  f"theorem nothing_faster : AtLeast {cap} {n} {_q(eps)} prices {_q(low)} :="]
        if all(x in profile.costs_constant for x in NAMES):
            handling = profile.costs_constant["cut"] + profile.costs_constant["stack"]
            lines.append(f"  {good}.fastest {-(-low // handling)} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) "
                         "(by decide +kernel)")
        else:
            lines.append(f"  {good}.fastest_sized (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)")
    return "\n".join(lines) + "\n"


def check(profile, result, keep: Optional[str] = None, timeout: float = 600) -> Tuple[bool, str]:
    """Whether Lean accepts :func:`statement`, and what it said.  ``keep``: also save the file there."""
    text = statement(profile, result)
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
