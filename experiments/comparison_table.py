#!/usr/bin/env python3
"""Fair comparison of the witness families — all five protocols, one table.

Task 12.5 (COMPARISON-TABLES ledger row). This script is the single
reproducible comparison surface for the five concrete witness families:

  1. 43 (3 exchanges + 22 left + 21 right) — collision sufficient bound
  2. 32 (3 exchanges + 16 left + 16 right) — exact product TV
  3. 66 (random-size cut: 16 + 16 + 17 + 17) — sampled cut certificate
  4. 17 (direct full-deck, no exchanges) — unbudgeted full-deck reference
  5. 187/188 (deterministic fixed-size cut: 3 cuts + 187/188 local riffles)
  6. mixed (99-card production mixed family, unit + weighted scenario)

Each witness is reported with: exact bound, the ops used, and the cost under
three declared regimes (equal-cost / exchange-weighted / cut-weighted). The
break-even analysis answers, per epsilon in {0.01, 0.001, 0.05}:

  * which witnesses are feasible (bound < epsilon),
  * the cheapest feasible witness per regime,
  * which protocol beats which on cost (direct comparison, no physical-minimum
    claim).

Feasibility here is STRICT (`bound < epsilon`): a witness whose bound equals
epsilon exactly is NOT feasible.  This matches the recommendation CLI's
convention and deliberately differs from the non-strict `tv <= eps`
certification used in `robust_bounds.py`; each surface documents its own
comparison and the two are never mixed within one API.

The mixed family is evaluated through the same production engine as the
recommendation CLI (`optimizer_mixed_search`), at the 99-card preset.

EXACT-COMPUTATION (stdlib-only, exact rationals) — NOT a Lean theorem. The
Lean certificates (not this script) are the authoritative theorem layer.

Usage:
  python3 experiments/comparison_table.py           # text table
  python3 experiments/comparison_table.py --json    # machine-readable JSON
"""
from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from literature_model_checks import product_tv, single_tv, fixed_exchange_tv  # noqa: E402
from optimizer_mixed_search import (  # noqa: E402
    SCENARIOS, ordered_sequences, enumerate_domain, certified_budget, evaluate,
)

EPS = F(1, 1000)
N = 99
M = 50

# Pin q3 against the Lean definition (Gate6FiniteGSR.q3) — same constant as
# optimizer_report.py and the certificates.
Q3 = F(
    172379525755689183991816396516567920780192827919620440221147749,
    6691837923759692633601708022649918108038775216019298375918637677488,
)
COLL_LEFT, COLL_RIGHT = F(1225), F(1176)


def witness_bounds():
    """Exact bounds for the four Commander witnesses + the deterministic
    fixed-cut witness (minimal and balanced schedules)."""
    q3 = Q3
    b43 = q3 + COLL_LEFT / F(2 ** 22) + COLL_RIGHT / F(2 ** 21)
    b32 = q3 + product_tv(M, N - M, 16, 16)
    b66 = F(99, 4 * 2 ** 16) + product_tv(M, N - M, 17, 17)
    b17 = single_tv(N, 17)
    # Deterministic fixed-cut: four-phase collision-sum budget = q3 + sum of
    # per-phase phaseCollisionBudget(rL, rR) over the schedule.
    minimal = [(24, 23), (24, 23), (24, 23), (23, 23)]
    balanced = [(24, 23), (24, 23), (24, 23), (24, 23)]

    def phase_budget(rL, rR):
        return F(1225, 2 ** rL) + F(1176, 2 ** rR)

    b187 = q3 + sum(phase_budget(rL, rR) for rL, rR in minimal)
    b188 = q3 + sum(phase_budget(rL, rR) for rL, rR in balanced)
    return {
        "43 (3 exchanges + 22 L + 21 R)": {
            "bound": b43,
            "ops": {"exchange": 3, "riffle_left": 22, "riffle_right": 21},
            "kind": "Commander collision sufficient bound",
            "exact": False,
        },
        "32 (3 exchanges + 16 L + 16 R)": {
            "bound": b32,
            "ops": {"exchange": 3, "riffle_left": 16, "riffle_right": 16},
            "kind": "Commander exact product TV",
            "exact": True,
        },
        "66 (random-size cut: 16+16+17+17)": {
            "bound": b66,
            "ops": {"cut": 1, "riffle_left": 33, "riffle_right": 33},
            "kind": "Random-size-cut certificate",
            "exact": False,
        },
        "17 (direct full-deck, no exchanges)": {
            "bound": b17,
            "ops": {"full_riffle": 17},
            "kind": "Direct full-deck reference",
            "exact": True,
        },
        "187 (deterministic cut, minimal: 3 cuts + 187 riffles)": {
            "bound": b187,
            "ops": {"cut": 3, "riffle_left": sum(p[0] for p in minimal),
                     "riffle_right": sum(p[1] for p in minimal)},
            "kind": "Deterministic fixed-cut collision-sum bound",
            "exact": False,
        },
        "188 (deterministic cut, balanced: 3 cuts + 188 riffles)": {
            "bound": b188,
            "ops": {"cut": 3, "riffle_left": sum(p[0] for p in balanced),
                     "riffle_right": sum(p[1] for p in balanced)},
            "kind": "Deterministic fixed-cut collision-sum bound",
            "exact": False,
        },
    }


# Three declared cost regimes. All operations cost at least 0; each regime is a
# dict over the operation keys: exchange, cut, riffle_left, riffle_right,
# full_riffle.  The mixed family is charged over its own operation mix
# (exchanges + terminal riffles).
REGIMES = {
    "equal": {"exchange": 1, "cut": 1, "riffle_left": 1, "riffle_right": 1,
              "full_riffle": 1},
    "exchange-weighted": {"exchange": 3, "cut": 3, "riffle_left": 1, "riffle_right": 1,
                          "full_riffle": 3},
    "cut-weighted": {"exchange": 1, "cut": 4, "riffle_left": 1, "riffle_right": 1,
                     "full_riffle": 1},
}


def cost_of(ops, regime):
    """Cost of one witness's operation mix under a regime."""
    total = F(0)
    for op, count in ops.items():
        total += F(count) * regime.get(op, F(0))
    return total


def mixed_family_candidates(scenario_name, epsilon):
    """Selected candidate + frontier for the 99-card production mixed family."""
    from optimizer_mixed_search import DEFAULT_N, DEFAULT_M, DEFAULT_SIZES, \
        DEFAULT_MAX_LEN, DEFAULT_RLO, DEFAULT_RHI, DEFAULT_SLO, DEFAULT_SHI
    domain = enumerate_domain(DEFAULT_SIZES, DEFAULT_MAX_LEN, DEFAULT_RLO,
                              DEFAULT_RHI, DEFAULT_SLO, DEFAULT_SHI)
    rows = []
    cost_fn = SCENARIOS[scenario_name]
    for seq, r, s in domain:
        budget = certified_budget(DEFAULT_N, DEFAULT_M, seq, r, s)
        if budget >= epsilon:
            continue
        rows.append({
            "seq": seq, "r": r, "s": s,
            "cost": cost_fn(seq, r, s),
            "budget": budget,
        })
    rows.sort(key=lambda row: (row["cost"], row["budget"]))
    return rows


def mixed_cost(seq, r, s, regime):
    """Cost of a mixed-family candidate under a regime (same operation mix as
    the witness families: one exchange per k, one riffle per terminal count)."""
    return (len(seq) * regime["exchange"]
            + r * regime["riffle_left"]
            + s * regime["riffle_right"])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--json", action="store_true",
                        help="emit machine-readable JSON instead of text")
    args = parser.parse_args()

    witnesses = witness_bounds()
    eps_grid = [F(1, 100), F(1, 1000), F(5, 100)]

    report = {"witnesses": {}, "break_even": {}, "mixed": {}}

    # --- Per-witness bounds, ops, costs per regime ---
    for label, info in witnesses.items():
        entry = {
            "bound": info["bound"],
            "bound_float": float(info["bound"]),
            "ops": info["ops"],
            "kind": info["kind"],
            "exact": info["exact"],
            "costs": {},
        }
        for regime_name, regime in REGIMES.items():
            entry["costs"][regime_name] = cost_of(info["ops"], regime)
        report["witnesses"][label] = entry

    # --- Mixed family per regime (using the CLI's scenario mapping) ---
    for scenario_name in SCENARIOS:
        for epsilon in eps_grid:
            rows = mixed_family_candidates(scenario_name, epsilon)
            report["mixed"][f"{scenario_name}@{float(epsilon)}"] = {
                "feasible_count": len(rows),
                "selected": rows[0] if rows else None,
                "frontier": rows[:5],
            }

    # --- Break-even per epsilon ---
    for epsilon in eps_grid:
        row = {"epsilon": epsilon, "epsilon_float": float(epsilon), "regimes": {}}
        for regime_name, regime in REGIMES.items():
            feasible = {
                label: cost_of(info["ops"], regime)
                for label, info in witnesses.items()
                if info["bound"] < epsilon
            }
            best = min(feasible.items(), key=lambda item: (item[1], item[0])) \
                if feasible else None
            row["regimes"][regime_name] = {
                "feasible_witnesses": sorted(feasible),
                "cheapest_witness": best[0] if best else None,
                "cheapest_cost": best[1] if best else None,
            }
        report["break_even"][f"{float(epsilon)}"] = row

    # --- Emit ---
    if args.json:
        def jsonify(value):
            if isinstance(value, F):
                return {"num": value.numerator, "den": value.denominator,
                        "float": float(value)}
            if isinstance(value, dict):
                return {k: jsonify(v) for k, v in value.items()}
            if isinstance(value, list):
                return [jsonify(v) for v in value]
            if isinstance(value, tuple):
                return [jsonify(v) for v in value]
            return value
        print(json.dumps(jsonify(report), indent=2, sort_keys=True))
        return

    print("=" * 78)
    print("Witness comparison — four Commander witnesses + deterministic fixed-cut")
    print("+ the mixed family; exact bounds, three declared cost regimes")
    print("=" * 78)
    print()
    print("## Bounds (all < 1/1000 unless noted)")
    print()
    print(f"{'witness':58} {'bound':>12}  {'exact?':>7}")
    print("-" * 82)
    for label, info in witnesses.items():
        flag = "yes" if info["exact"] else " sufficient-only"
        print(f"{label:58} {float(info['bound']):12.3e}  {flag:>7}")
    print()
    print("## Cost per regime (equal / exchange-weighted / cut-weighted)")
    print()
    header = f"{'witness':58} {'equal':>8} {'ex-wgt':>8} {'cut-wgt':>8}"
    print(header)
    print("-" * 82)
    for label, entry in report["witnesses"].items():
        costs = entry["costs"]
        print(f"{label:58} {float(costs['equal']):8.1f} {float(costs['exchange-weighted']):8.1f}"
              f" {float(costs['cut-weighted']):8.1f}")
    print()
    print("## Break-even by epsilon (cheapest feasible witness per regime)")
    print()
    for epsilon in eps_grid:
        row = report["break_even"][f"{float(epsilon)}"]
        print(f"### epsilon = {float(epsilon):.6g}")
        for regime_name in REGIMES:
            regime_row = row["regimes"][regime_name]
            print(f"  {regime_name:>18}: cheapest = {regime_row['cheapest_witness']}"
                  f"  cost = {float(regime_row['cheapest_cost'])}"
                  + (f"  (feasible: {len(regime_row['feasible_witnesses'])})"
                     if regime_row["feasible_witnesses"] else "  (none)"))
        print()

    print("## Mixed family (99-card production domain, unit + weighted)")
    print()
    for scenario_name in SCENARIOS:
        key = f"{scenario_name}@0.001"
        entry = report["mixed"][key]
        sel = entry["selected"]
        if sel:
            print(f"- {scenario_name}: selected seq={sel['seq']} r={sel['r']} s={sel['s']}"
                  f" cost={sel['cost']} bound={float(sel['budget']):.3e}"
                  f" (feasible candidates: {entry['feasible_count']})")
    print()
    print("=" * 78)
    print("Caveats: certificate comparisons across DIFFERENT protocols/models,")
    print("not a physical-minimum claim. The collision bounds are sufficient-")
    print("not-exact; the exact product TV is model-specific (two-pile law);")
    print("the direct baseline is the unbudgeted full-deck GSR reference; the")
    print("mixed family is the reduced-chain state-carrying exact TV plus")
    print("product TV (same engine as the recommendation CLI).")
    print("The Lean certificates (not this script) are the authoritative layer.")


if __name__ == "__main__":
    main()
