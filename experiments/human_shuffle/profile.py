"""Versioned human capability/time profile schema (goal 2026-12-15, H0).

A profile is a given input; the planner never estimates or fabricates it.
Costs are exact rationals (``Fraction``); an action the plan uses must have
its cost declared here — missing costs are validation errors, never zero.
Zero-time actions are not represented: a grammar that should not pay for an
operation simply excludes it.

Provenance is explicit: ``synthetic`` (illustrative fixture), ``estimate``
(declared human estimate, labeled), or ``measured`` (backed by rows in the
timing store ``experiments/timing_schema.py``; the profile records the
derivation). The three are never silently conflated.

Size-dependent costs use a restricted exact expression language: variables
``s``, ``k``, ``t`` (pile sizes involved in the action), integer literals,
``+ - * /`` and parentheses, and ``min``/``max`` of two arguments. Division
is exact rational division. Expressions are parsed by a small recursive
descent evaluator (no ``eval``).
"""
from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

PLANNER_SCHEMA_VERSION = 1

#: Action families priced by a profile. ``route`` and ``sample_counts``
#: belong to the separately priced randomized-count model.
COST_OPERATIONS = (
    "riffle",      # one binary GSR pass on a pile of size s:  vars (s,)
    "cut",         # split a pile of size s at k:             vars (s, k)
    "stack",       # concatenate piles s and t:               vars (s, t)
    "move_chunk",  # reposition a whole pile of size s:       vars (s,)
    "setup",       # one-off initial handling (fixed)
    "finish",      # one-off final handling (fixed)
    "sample_counts",  # one consulted random count table (fixed; opt-in model)
)

PROVENANCES = ("synthetic", "estimate", "measured")
OBJECTIVES = ("fixed_seconds", "expected_seconds")
MODELS = ("ideal", "randomized_counts")


class ProfileError(ValueError):
    """Raised when a profile is invalid or ambiguous (never silently coerced)."""


# ---------------------------------------------------------------------------
# Restricted exact expression language
# ---------------------------------------------------------------------------

_TOKEN = re.compile(r"\s*(?:(\d+/\d+|\d*\.\d+|\d+)|([()+*/,-])|(min|max)|([stk]))")


def cost_tokens(text: str) -> List[Tuple[str, str]]:
    """Tokens shared by the exact evaluator and the Lean exporter."""
    pos = 0
    out: List[Tuple[str, str]] = []
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if not m:
            raise ProfileError(f"cannot tokenize cost expression {text!r} at {pos}")
        pos = m.end()
        if m.group(1):
            out.append(("num", m.group(1)))
        elif m.group(2):
            out.append(("op", m.group(2)))
        elif m.group(3):
            out.append(("fn", m.group(3)))
        else:
            out.append(("var", m.group(4)))
    return out


class _Parser:
    """Recursive descent over tokens; evaluates with exact Fractions."""

    def __init__(self, tokens, text: str):
        self.tokens = tokens
        self.text = text
        self.i = 0

    def peek(self):
        return self.tokens[self.i] if self.i < len(self.tokens) else (None, None)

    def take(self, kind=None, value=None):
        tok = self.peek()
        if kind is not None and tok[0] != kind:
            raise ProfileError(f"cost expression {self.text!r}: expected {kind}")
        if value is not None and tok[1] != value:
            raise ProfileError(f"cost expression {self.text!r}: expected {value!r}")
        self.i += 1
        return tok

    def parse(self, vars_: Mapping[str, Fraction]) -> Fraction:
        val = self.expr(vars_)
        if self.i != len(self.tokens):
            raise ProfileError(f"cost expression {self.text!r}: trailing tokens")
        return val

    def expr(self, v: Mapping[str, Fraction]) -> Fraction:
        left = self.term(v)
        while self.peek() == ("op", "+") or self.peek() == ("op", "-"):
            op = self.take("op")[1]
            right = self.term(v)
            left = left + right if op == "+" else left - right
        return left

    def term(self, v: Mapping[str, Fraction]) -> Fraction:
        left = self.factor(v)
        while self.peek() == ("op", "*") or self.peek() == ("op", "/"):
            op = self.take("op")[1]
            right = self.factor(v)
            if op == "*":
                left = left * right
            else:
                if right == 0:
                    raise ProfileError(f"cost expression {self.text!r}: division by zero")
                left = left / right
        return left

    def factor(self, v: Mapping[str, Fraction]) -> Fraction:
        kind, value = self.peek()
        if kind == "op" and value == "-":
            self.take("op", "-")
            return -self.factor(v)
        if kind == "op" and value == "(":
            self.take("op", "(")
            inner = self.expr(v)
            self.take("op", ")")
            return inner
        if kind == "fn":
            self.take("fn")
            self.take("op", "(")
            a = self.expr(v)
            self.take("op", ",")
            b = self.expr(v)
            self.take("op", ")")
            return (min if value == "min" else max)(a, b)
        if kind == "num":
            self.take("num")
            return Fraction(value)
        if kind == "var":
            self.take("var")
            if value not in v:
                raise ProfileError(f"cost expression {self.text!r}: unknown variable {value!r}")
            return v[value]
        raise ProfileError(f"cost expression {self.text!r}: unexpected token {value!r}")


def eval_cost_expression(text: str, variables: Mapping[str, Fraction],
                         *, require_nonnegative: bool = True) -> Fraction:
    """Evaluate a profile cost expression exactly in the given variables.

    ``require_nonnegative`` checks the result at the given values; the
    parse-time check in ``HumanProfile.__post_init__`` passes False because
    a formula like ``9*s-17`` is negative at placeholder values yet positive
    at every legal size.
    """
    p = _Parser(cost_tokens(text), text)
    val = p.parse(variables)
    if require_nonnegative and val < 0:
        raise ProfileError(f"cost expression {text!r} evaluated negative")
    return val


# ---------------------------------------------------------------------------
# Profile object
# ---------------------------------------------------------------------------

def _frac(value, what: str) -> Fraction:
    if isinstance(value, bool):
        raise ProfileError(f"{what} must be a number, got bool")
    try:
        f = Fraction(str(value))
    except (ValueError, ZeroDivisionError) as exc:
        raise ProfileError(f"{what} must be an exact rational, got {value!r}") from exc
    if f < 0:
        raise ProfileError(f"{what} must be nonnegative, got {f}")
    return f


@dataclass(frozen=True)
class HumanProfile:
    """One versioned capability/time profile for one person (or aggregate).

    ``costs_constant``: fixed seconds per operation (variables unused).
    ``costs_formula``: per-operation expression strings in the variables
    named for that operation in :data:`COST_OPERATIONS`. Exactly one of the
    two must cover every operation the plan may use; a profile may mix
    (constant for some, formula for others), but each operation appears in
    at most one map. Operations with no declared cost are simply unusable.
    """

    name: str
    provenance: str
    provenance_notes: str
    max_riffle_cards: int
    max_storage_piles: int
    max_stack_cards: Optional[int]
    costs_constant: Dict[str, Fraction] = field(default_factory=dict)
    costs_formula: Dict[str, str] = field(default_factory=dict)
    objective: str = "fixed_seconds"
    randomized_counts_enabled: bool = False
    notes: str = ""

    def __post_init__(self):
        if not self.name or not self.name.strip():
            raise ProfileError("profile name is required")
        if self.provenance not in PROVENANCES:
            raise ProfileError(f"provenance {self.provenance!r} not in {PROVENANCES}")
        if not self.provenance_notes.strip():
            raise ProfileError("provenance_notes are required (never fabricate a source)")
        if self.objective not in OBJECTIVES:
            raise ProfileError(f"objective {self.objective!r} not in {OBJECTIVES}")
        if self.max_riffle_cards < 1:
            raise ProfileError("max_riffle_cards must be >= 1")
        if self.max_storage_piles < 1:
            raise ProfileError("max_storage_piles must be >= 1")
        if self.max_stack_cards is not None and self.max_stack_cards < 1:
            raise ProfileError("max_stack_cards must be >= 1 or null")
        for op, val in self.costs_constant.items():
            if op not in COST_OPERATIONS:
                raise ProfileError(f"unknown constant-cost operation {op!r}")
            if not isinstance(val, Fraction):
                raise ProfileError(f"constant cost for {op!r} must be a Fraction")
            # Carrying a packet may be free. Riffles, cuts and stacks always take time, so a time limit still bounds their number.
            if val < 0 or (val == 0 and op != "move_chunk"):
                raise ProfileError(f"constant cost for {op!r} must be strictly positive")
        for op, text in self.costs_formula.items():
            if op not in COST_OPERATIONS:
                raise ProfileError(f"unknown formula-cost operation {op!r}")
            if not isinstance(text, str):
                raise ProfileError(f"formula cost for {op!r} must be a string")
            eval_cost_expression(text, {"s": F1, "k": F0, "t": F1},
                                 require_nonnegative=False)  # parse check
        overlap = set(self.costs_constant) & set(self.costs_formula)
        if overlap:
            raise ProfileError(f"operation priced twice: {sorted(overlap)}")

    # -- cost queries ---------------------------------------------------------

    def has_cost(self, op: str) -> bool:
        return op in self.costs_constant or op in self.costs_formula

    def cost(self, op: str, **variables: int) -> Fraction:
        """Exact seconds for one operation instance. Missing cost -> error."""
        if op in self.costs_constant:
            # A constant price ignores size variables (callers pass them
            # generically).
            return self.costs_constant[op]
        if op in self.costs_formula:
            return eval_cost_expression(
                self.costs_formula[op], {k: Fraction(v) for k, v in variables.items()})
        raise ProfileError(
            f"profile {self.name!r} declares no cost for {op!r}; "
            "unsupported costs are never treated as zero")

    # -- serialization ----------------------------------------------------------

    def to_json(self) -> dict:
        return {
            "schema_version": PLANNER_SCHEMA_VERSION,
            "name": self.name,
            "provenance": self.provenance,
            "provenance_notes": self.provenance_notes,
            "max_riffle_cards": self.max_riffle_cards,
            "max_storage_piles": self.max_storage_piles,
            "max_stack_cards": self.max_stack_cards,
            "costs_constant": {k: str(v) for k, v in sorted(self.costs_constant.items())},
            "costs_formula": dict(sorted(self.costs_formula.items())),
            "objective": self.objective,
            "randomized_counts_enabled": self.randomized_counts_enabled,
            "notes": self.notes,
        }

    @classmethod
    def from_json(cls, doc: Mapping) -> "HumanProfile":
        version = doc.get("schema_version")
        if version != PLANNER_SCHEMA_VERSION:
            raise ProfileError(
                f"profile schema_version must be {PLANNER_SCHEMA_VERSION}, got {version!r}")
        costs_constant: Dict[str, Fraction] = {}
        for op, val in (doc.get("costs_constant") or {}).items():
            costs_constant[op] = _frac(val, f"constant cost for {op!r}")
        costs_formula = dict(doc.get("costs_formula") or {})
        max_stack = doc.get("max_stack_cards")
        if max_stack is not None:
            max_stack = int(max_stack)
        return cls(
            name=str(doc.get("name") or ""),
            provenance=str(doc.get("provenance") or ""),
            provenance_notes=str(doc.get("provenance_notes") or ""),
            max_riffle_cards=int(doc.get("max_riffle_cards") or 0),
            max_storage_piles=int(doc.get("max_storage_piles") or 0),
            max_stack_cards=max_stack,
            costs_constant=costs_constant,
            costs_formula=costs_formula,
            objective=str(doc.get("objective") or "fixed_seconds"),
            randomized_counts_enabled=bool(doc.get("randomized_counts_enabled", False)),
            notes=str(doc.get("notes") or ""),
        )


F0 = Fraction(0)
F1 = Fraction(1)


def load_profile(path: str) -> HumanProfile:
    with open(path, "r", encoding="utf-8") as fh:
        return HumanProfile.from_json(json.load(fh))


def synthetic_profile(
    name: str,
    max_riffle_cards: int,
    seconds: Mapping[str, str],
    *,
    max_storage_piles: Optional[int] = None,
    objective: str = "expected_seconds",
    randomized_counts_enabled: bool = False,
) -> HumanProfile:
    """Build a clearly-labeled synthetic profile (fixture/example use only)."""
    constant = {}
    formula = {}
    for op, text in seconds.items():
        if op not in COST_OPERATIONS:
            raise ProfileError(f"unknown operation {op!r} in synthetic profile")
        if re.fullmatch(r"\d+/\d+|\d+", text):
            constant[op] = Fraction(text)
        else:
            formula[op] = text
    return HumanProfile(
        name=name,
        provenance="synthetic",
        provenance_notes="synthetic illustrative profile; NOT a measurement",
        max_riffle_cards=max_riffle_cards,
        max_storage_piles=max_storage_piles if max_storage_piles is not None
        else 10**9,
        max_stack_cards=None,
        costs_constant=constant,
        costs_formula=formula,
        objective=objective,
        randomized_counts_enabled=randomized_counts_enabled,
    )
