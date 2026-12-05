"""User-supplied operation cost tables (task 8, R4, standard §6).

A cost table is a JSON document giving the declared cost of the physical
actions that make up the two-pile protocol, in an explicit unit:

{
  "name": "my-costs",
  "unit": "seconds",                # declared unit of every cost
  "costs": {
    "setup": 1.0,
    "exchange": 2.0,     # per exchange (each k-card swap)
    "left_riffle": 0.5,  # per left-pile binary riffle
    "right_riffle": 0.5, # per right-pile binary riffle
    "finish": 1.0,
    "transition": 0.25   # per ordered step boundary
  },
  "uncertainty": {                     # optional declared interval per action
    "exchange": [0.5, 1.5],
    "setup": [0.0, 0.5]
  }
}

Only keys present in "costs" are required to be valid numbers; every action
listed in "costs" must be a nonnegative number. "uncertainty" entries name
existing cost actions and must be [lo, hi] with 0 <= lo <= hi. Missing
actions fall back to 0 only for the six recognized action names; the unit is
required and NAMED so downstream reports never mix units.

Raw observations (timing_analysis) and model/assumed costs stay separate:
this module never emits measured data; it only converts a declared table
into candidate costs and intervals.
"""
from __future__ import annotations

import json
from fractions import Fraction as F
from typing import Dict, List, Optional, Tuple

RECOGNIZED_ACTIONS = ("setup", "exchange", "left_riffle", "right_riffle", "finish", "transition")


class CostTableError(ValueError):
    """Raised when the cost table is invalid."""


def load_cost_table(path) -> dict:
    """Load and validate a JSON cost table."""
    try:
        with open(path, "r", encoding="utf-8") as fh:
            table = json.load(fh)
    except (OSError, json.JSONDecodeError) as e:
        raise CostTableError(f"cannot read cost table {path!r}: {e}")
    return validate_cost_table(table, path=str(path))


def validate_cost_table(table, path=None) -> dict:
    where = f"cost table {path!r}" if path else "cost table"
    if not isinstance(table, dict):
        raise CostTableError(f"{where}: top-level value must be an object")
    name = table.get("name")
    if not isinstance(name, str) or not name.strip():
        raise CostTableError(f"{where}: 'name' is required and must be a non-empty string")
    unit = table.get("unit")
    if not isinstance(unit, str) or not unit.strip():
        raise CostTableError(f"{where}: 'unit' is required and must be a non-empty string")
    costs = table.get("costs")
    if not isinstance(costs, dict):
        raise CostTableError(f"{where}: 'costs' is required and must be an object")
    unknown = sorted(set(costs) - set(RECOGNIZED_ACTIONS))
    if unknown:
        raise CostTableError(f"{where}: unknown actions {unknown}")
    if not costs:
        raise CostTableError(f"{where}: 'costs' is empty")
    clean_costs: Dict[str, F] = {}
    for action, value in costs.items():
        if isinstance(value, bool) or not isinstance(value, (int, float, str)):
            raise CostTableError(f"{where}: cost for {action!r} must be a number, got {value!r}")
        try:
            v = F(str(value))
        except Exception:
            raise CostTableError(f"{where}: cost for {action!r} must be a number, got {value!r}")
        if v < 0:
            raise CostTableError(f"{where}: cost for {action!r} must be nonnegative, got {value!r}")
        clean_costs[action] = v
    uncertainty = table.get("uncertainty", {})
    if uncertainty is not None:
        if not isinstance(uncertainty, dict):
            raise CostTableError(f"{where}: 'uncertainty' must be an object")
        clean_unc: Dict[str, Tuple[F, F]] = {}
        for action, interval in uncertainty.items():
            if action not in clean_costs:
                raise CostTableError(f"{where}: uncertainty for unknown action {action!r}")
            if not (isinstance(interval, list) and len(interval) == 2):
                raise CostTableError(f"{where}: uncertainty for {action!r} must be [lo, hi]")
            try:
                lo, hi = F(str(interval[0])), F(str(interval[1]))
            except Exception as e:
                raise CostTableError(f"{where}: uncertainty for {action!r} must be [lo, hi]: {e}")
            if lo < 0 or hi < 0:
                raise CostTableError(f"{where}: uncertainty for {action!r} must be nonnegative")
            if lo > hi:
                raise CostTableError(f"{where}: uncertainty for {action!r} must satisfy lo <= hi")
            clean_unc[action] = (lo, hi)
        uncertainty = clean_unc
    return {
        "name": name.strip(),
        "unit": unit.strip(),
        "costs": clean_costs,
        "uncertainty": uncertainty or {},
    }


def candidate_cost(table: dict, n_exchanges, r, s, n_steps) -> F:
    """Total cost of a candidate under the declared table.

    setup + n_exchanges * exchange + r * left_riffle + s * right_riffle +
    finish + (n_steps - 1) * transition. Transitions are per ordered step
    boundary; setup/finish are single occurrences each.
    """
    costs = table["costs"]
    total = costs.get("setup", F(0)) + costs.get("finish", F(0))
    total += n_exchanges * costs.get("exchange", F(0))
    total += r * costs.get("left_riffle", F(0))
    total += s * costs.get("right_riffle", F(0))
    total += max(0, int(n_steps) - 1) * costs.get("transition", F(0))
    return total


def candidate_cost_interval(table: dict, n_exchanges, r, s, n_steps) -> Tuple[F, F]:
    """Cost interval under the declared uncertainty.

    Each declared ``(action -> [lo, hi])`` interval is propagated linearly:
    an action with a declared interval contributes count * lo / count * hi;
    an action without one contributes count * point_cost (the interval is the
    point). Setup and finish occur once each; transitions occur per ordered
    step boundary.
    """
    costs = table["costs"]
    uncertainty = table.get("uncertainty", {})

    def per(action, count):
        base = costs.get(action, F(0))
        if action in uncertainty:
            lo_u, hi_u = uncertainty[action]
            return (count * lo_u, count * hi_u)
        return (count * base, count * base)

    lo = F(0)
    hi = F(0)
    for action in ("setup", "finish"):
        _lo, _hi = per(action, 1)
        lo += _lo
        hi += _hi
    for action, count in (("exchange", n_exchanges), ("left_riffle", r),
                          ("right_riffle", s),
                          ("transition", max(0, int(n_steps) - 1))):
        _lo, _hi = per(action, count)
        lo += _lo
        hi += _hi
    return (lo, hi)


def steps_estimate_seconds(table: dict, n_exchanges, r, s, actions_per_step):
    """Per-step estimated time — a pure function of the declared table.

    ``actions_per_step`` is a list of (action, count) pairs aligned with the
    ordered physical steps (e.g. ("setup",1), ("exchange",1), ("exchange",1),
    ("left_riffle",r), ("right_riffle",s), ("finish",1)). Returns a list of
    (action, seconds).
    """
    costs = table["costs"]
    out = []
    for action, count in actions_per_step:
        out.append((action, costs.get(action, F(0)) * count))
    return out
