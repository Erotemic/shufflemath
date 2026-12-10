#!/usr/bin/env python3
"""The shufflemath recommendation CLI (task 8).

A single, reproducible entry point that ties together the certified
computation layer with an explicit physical protocol plan. All reported
numbers are derived from the audited exact-arithmetic engine — this is
EXACT-COMPUTATION (stdlib-only), NOT a Lean theorem, and NOT a real
human-measurement claim.

The CLI does NOT fabricate measurements. The ``--synthetic`` flag (and the
``empirical_status`` field) make the hypothetical-input nature of a run
explicit: the certified budget/cost fields are **model-level**, never
measured.

Usage:
  python -m experiments.recommend_cli --example 99
  python -m experiments.recommend_cli --N 52 --m 26 --sizes 20,21,22 --output json
"""
from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from bernoulli_laplace import protocol_distance  # noqa: E402
from literature_model_checks import product_tv  # noqa: E402
from optimizer_mixed_search import (  # noqa: E402
    SCENARIOS, ordered_sequences, enumerate_domain, certified_budget,
)
from cost_table import (  # noqa: E402
    CostTableError, load_cost_table, candidate_cost, candidate_cost_interval,
)
import timing_analysis  # noqa: E402
from timing_schema import load_tsv, load_csv, TimingDataError  # noqa: E402

EPS = F(1, 1000)

# Each preset declares its own epsilon target, matching the sensitivity-case
# convention (epsilon = 0.01 and 0.001 initially, 0.05 as sensitivity). The 52/60
# examples are reported at 0.05 — the honest "feasible candidate" region for
# those smaller deck sizes; the 99-card example uses the certified 0.001.
EXAMPLES = {
    # (N, m, sizes, max_len, rlo, rhi, slo, shi, epsilon)
    40: (40, 20, (15, 16), 6, 14, 24, 14, 24, 0.05),
    52: (52, 26, (20, 21, 22), 6, 14, 24, 14, 24, 0.10),
    60: (60, 30, (20, 21, 22), 6, 14, 24, 14, 24, 0.05),
    99: (99, 50, (24, 25, 26), 4, 16, 23, 16, 23, 0.001),
}


def _parse_epsilon(text):
    """Parse the --epsilon value exactly from its original string.

    Rejects unparseable, NaN, or infinite literals and anything outside
    (0, 1]; returns an exact Fraction.  The CLI must not silently coerce
    or replace an explicitly supplied epsilon.
    """
    try:
        eps = F(text)
    except (ValueError, ZeroDivisionError):
        raise argparse.ArgumentTypeError(
            "must be an exact decimal or fraction in (0, 1] "
            f"(got {text!r})")
    if not (0 < eps <= 1):
        raise argparse.ArgumentTypeError(
            f"must be in (0, 1] (got {text!r})")
    return eps



def _load_timing(path):
    from timing_schema import load_tsv, load_csv
    try:
        return load_tsv(path)
    except (TimingDataError, OSError, ValueError):
        return load_csv(path)


def _timing_step_estimates(timing_meta, seq, r, s):
    """Per-candidate estimated seconds breakdown from timing-derived costs.

    Maps timing-schema actions onto the two-pile protocol actions:
      * exchange  <- cut_resplit / block_swap / uniform_swap rows
      * local     <- left/right riffle rows (one "local" action)
      * setup     <- setup rows
      * finish    <- finish rows

    Estimated seconds are the MEDIAN per-completed seconds per action,
    multiplied by the step counts. Returns None when timing data is absent.
    """
    if not timing_meta:
        return None
    costs = timing_meta["timing"]["action_costs"]

    def per_completed(action, count):
        info = costs.get(action)
        if not info:
            return None
        per = info.get("median_seconds_per_completed") or info.get("seconds_per_completed")
        if per is None or per <= 0:
            return None
        return per * count

    parts = []
    exchange_per = None
    for action in ("cut_resplit", "block_swap", "uniform_swap"):
        info = costs.get(action)
        if not info:
            continue
        per = info.get("median_seconds_per_completed") or info.get("seconds_per_completed")
        if per is not None and per > 0:
            exchange_per = per
            break
    if exchange_per is not None:
        parts.append({"action": "exchange", "count": len(seq),
                      "seconds": exchange_per * len(seq)})
    local_per = None
    info = costs.get("local")
    if info:
        per = info.get("median_seconds_per_completed") or info.get("seconds_per_completed")
        if per is not None and per > 0:
            local_per = per
    if local_per is not None:
        parts.append({"action": "left_riffle", "count": r, "seconds": local_per * r})
        parts.append({"action": "right_riffle", "count": s, "seconds": local_per * s})
    setup = costs.get("setup")
    if setup:
        per = setup.get("median_elapsed_s")
        if per is not None and per > 0:
            parts.append({"action": "setup", "count": 1, "seconds": per})
    finish = costs.get("finish")
    if finish:
        per = finish.get("median_elapsed_s")
        if per is not None and per > 0:
            parts.append({"action": "finish", "count": 1, "seconds": per})
    total = sum(p["seconds"] for p in parts)
    return {"parts": parts, "total_seconds": total}


def _cost_fn_for(cost_table_path, timing_records, timing_path):
    """Build the (seq, r, s) -> Fraction cost callable plus provenance meta.

    Returns (cost_fn, provenance_meta) — either may be None (the default
    scenario cost is used).

    Cost-table mode: exact rational arithmetic over the declared per-action
    costs (setup/finish single-occurrence, transitions per step boundary,
    exchanges per sequence entry, riffles per pile count).

    Timing mode: timing-derived per-action costs (median seconds per
    completed) over the same structure, with the same normalization so the
    two modes stay comparable. Raw observations are never re-emitted; the
    meta is a derived-costs digest with provenance.
    """
    if cost_table_path is not None:
        table = load_cost_table(cost_table_path)

        def cost_fn(seq, r, s):
            return candidate_cost(table, len(seq), r, s, len(seq) + 4)

        return cost_fn, {
            "table": {
                "path": str(cost_table_path),
                "name": table["name"],
                "unit": table["unit"],
                "costs": {a: float(v) for a, v in table["costs"].items()},
                "uncertainty": {a: [float(lo), float(hi)]
                                for a, (lo, hi) in table["uncertainty"].items()},
            }
        }
    if timing_records is not None:
        costs = timing_analysis.action_costs(timing_records)
        by_action = {c.action: c for c in costs}

        def per_completed(action):
            info = by_action.get(action)
            if not info:
                return None
            per = info.median_seconds_per_completed or info.seconds_per_completed
            return per

        def cost_fn(seq, r, s):
            total = F(0)
            ex = per_completed("cut_resplit")
            if ex is None:
                for action in ("block_swap", "uniform_swap"):
                    ex = per_completed(action)
                    if ex is not None:
                        break
            if ex is not None:
                total += F(ex) * len(seq)
            loc = per_completed("local")
            if loc is not None:
                total += F(loc) * (r + s)
            setup = by_action.get("setup")
            if setup and setup.median_elapsed_s:
                total += F(setup.median_elapsed_s)
            finish = by_action.get("finish")
            if finish and finish.median_elapsed_s:
                total += F(finish.median_elapsed_s)
            return total

        def _action_dispersion(action):
            # observed seconds_per_completed across rows with completed > 0
            vals = [r.elapsed_s / r.completed_count
                    for r in timing_records
                    if r.action == action and r.completed_count > 0]
            if not vals:
                return None
            return {"min": min(vals), "max": max(vals)}

        return cost_fn, {
            "timing": {
                "path": str(timing_path),
                "schema_version": 1,
                "n_records": len(timing_records),
                "source": "raw timing observations (validated by timing_schema)",
                "action_costs": {c.action: {
                    "seconds_per_completed": c.seconds_per_completed,
                    "median_seconds_per_completed": c.median_seconds_per_completed,
                    "median_elapsed_s": c.median_elapsed_s,
                    "n_rows": c.n_rows,
                    "n_failures": c.n_failures,
                    "retry_total": c.retry_total,
                    "planned_total": c.planned_total,
                    "completed_total": c.completed_total,
                    "observed_interval": _action_dispersion(c.action),
                } for c in costs},
                "units": {"seconds_per_completed": "seconds",
                          "median_elapsed_s": "seconds"},
            }
        }
    return None, None


def build_protocol_steps(N, m, seq, r, s):
    """Ordered physical steps for one candidate. Pure plan, not a measurement."""
    total = N
    right = N - m
    steps = [
        {"order": 1, "action": "setup", "description": f"Set up two piles of {m} and {right} cards (total N={total})."},
    ]
    order = 2
    for i, k in enumerate(seq):
        steps.append({
            "order": order,
            "action": "exchange",
            "exchange_index": i + 1,
            "k": k,
            "description": f"Exchange k={k} cards between the two piles (exchange #{i + 1} of {len(seq)}).",
        })
        order += 1
    steps.append({
        "order": order,
        "action": "local_riffle",
        "pile": "left",
        "count": r,
        "description": f"{r} left-pile binary riffles (perfect-local reset phase).",
    })
    order += 1
    steps.append({
        "order": order,
        "action": "local_riffle",
        "pile": "right",
        "count": s,
        "description": f"{s} right-pile binary riffles (perfect-local reset phase).",
    })
    order += 1
    steps.append({
        "order": order,
        "action": "finish",
        "description": "Final recombination: re-square the two piles into one squared, playable stack.",
    })
    return steps


def build_caveats(model, empirical_status, epsilon, cost_meta=None, timing_mode="table"):
    caveats = []
    if model.startswith("reduced-chain"):
        caveats.append("Model-level certified budget (reduced-chain exact state TV + product TV); not a real-measurement claim.")
    caveats.append("Exact model-specific bound for the stated model, not a universal actual-TV optimum.")
    caveats.append(f"Target ε={float(epsilon):.6g} (default 1/1000).")
    if empirical_status == "unavailable":
        caveats.append("No human-timing data is available in this run — no measured protocol time is reported.")
    if cost_meta and "timing" in cost_meta:
        caveats.append("Per-step timing estimates are derived from observed raw timing rows (median per-completed seconds), labeled as derived estimates, not raw observations.")
    elif cost_meta and "table" in cost_meta:
        caveats.append("Per-action costs come from a declared cost table (model parameters), not from measurements.")
    caveats.append("Physical feasibility (working-set size, handling) is an external input; not verified here.")
    if empirical_status == "unavailable" and not cost_meta:
        caveats.append("Exchange costs and riffle costs are model parameters; actual seconds are not published.")
    return caveats


def evaluate_candidate(N, m, seq, r, s, scenario_name, epsilon,
                       working_size=None, rng_policy="fixed",
                       cost_fn=None, steps_count=None):
    """Evaluate one candidate, enforcing the declared constraints.

    ``working_size`` is the maximum size of a working pile during the
    randomizing operations (here the two-pile protocol's max pile, not the
    final recombined deck). A candidate whose working-pile requirement is
    not met is infeasible regardless of its numeric budget.

    ``rng_policy="no-randomness"`` forbids random subset choices and
    random shuffles (not merely external RNG): any exchange (a random
    subset choice) or any riffle (a random shuffle) is then disallowed, so
    every candidate in this domain is infeasible. Other policy values record
    the external randomness/selection policy for the run; the inherent
    random shuffle model of the certification itself is always active.

    Epsilon semantics (strict): feasibility is ``budget < epsilon``.  A
    candidate whose certified budget equals epsilon exactly is INFEASIBLE
    here.  This is the CLI's convention throughout (candidate evaluation,
    Pareto selection, and the comparison tables); it deliberately differs
    from the non-strict ``tv <= eps`` certification convention in
    ``robust_bounds.py``.  The two are never mixed inside one API — each
    public surface documents its own comparison.
    """
    budget = certified_budget(N, m, seq, r, s)
    if cost_fn is not None:
        cost = cost_fn(seq, r, s)
    else:
        cost = SCENARIOS[scenario_name](seq, r, s)
    # constraints
    max_pile = max(m, N - m)
    working_ok = working_size is None or working_size >= max_pile
    rng_ok = not (rng_policy == "no-randomness" and (len(seq) > 0 or r > 0 or s > 0))
    constraints_ok = working_ok and rng_ok
    feasible = constraints_ok and budget < epsilon
    return {
        "seq": tuple(seq),
        "r": r,
        "s": s,
        "budget": budget,
        "cost": cost,
        "feasible": feasible,
        "constraints_ok": constraints_ok,
        "scenario": scenario_name,
        "status": "exact-model",
    }


def pareto_frontier(rows):
    """Nondominated (cost, budget) candidates sorted by cost."""
    out = []
    best_bound = None
    for row in sorted(rows, key=lambda row: (row["cost"], row["budget"])):
        if best_bound is None or row["budget"] < best_bound:
            out.append(row)
            best_bound = row["budget"]
    return out


def recommend(N, m, sizes, max_len, rlo, rhi, slo, shi, epsilon, scenario_name,
              search_limit=None, working_size=None, rng_policy="fixed",
              cost_fn=None, cost_meta=None, caveats=None):
    """Run the certified search and return the full recommendation.

    ``search_limit`` is an optional declared candidate budget: the search
    stops after that many candidates have been evaluated. ``search_complete``
    is ``True`` only when the whole domain was evaluated.

    ``cost_fn`` is an optional callable (seq, r, s) -> Fraction replacing the
    scenario-based cost for every candidate (used by the cost-table/timing
    wiring); the scenario name is still recorded for provenance.
    """
    rows = []
    evaluated = 0
    domain = enumerate_domain(sizes, max_len, rlo, rhi, slo, shi)
    total = len(domain)
    for seq, r, s in domain:
        evaluated += 1
        cand = evaluate_candidate(N, m, seq, r, s, scenario_name, epsilon,
                                  working_size=working_size, rng_policy=rng_policy,
                                  cost_fn=cost_fn)
        if cand["feasible"]:
            rows.append(cand)
        if search_limit is not None and evaluated >= search_limit:
            break

    search_complete = evaluated >= total
    # A complete search that found nothing certified is 'no_certificate' —
    # distinct from physical impossibility (the domain may be large but
    # globally infeasible for this epsilon); a limited search is
    # 'incomplete_search', never global infeasibility.
    if not search_complete:
        status = "incomplete_search"
    elif not rows:
        status = "no_certificate"
    else:
        status = "certified"

    if not rows:
        return {"feasible": False, "candidates_evaluated": evaluated,
                "feasible_count": 0, "frontier": [], "selected": None,
                "search_complete": search_complete,
                "domain_size": total,
                "status": status,
                "cost_meta": cost_meta,
                "caveats": caveats or build_caveats("reduced-chain", "unavailable", epsilon)}

    # A partial search may report a certified candidate, but it cannot
    # assert a global minimum or a complete frontier.
    if not search_complete:
        best = min(rows, key=lambda row: (row["cost"], row["budget"]))
        return {"feasible": True, "candidates_evaluated": evaluated,
                "feasible_count": len(rows),
                # frontier/global minimum are NOT asserted on a partial search
                "frontier": [],
                "selected": best,
                "search_complete": search_complete,
                "domain_size": total,
                "status": status,
                "cost_meta": cost_meta,
                "caveats": caveats or build_caveats("reduced-chain", "unavailable", epsilon)}

    best = min(rows, key=lambda row: (row["cost"], row["budget"]))
    frontier = pareto_frontier(rows)
    return {
        "feasible": True,
        "candidates_evaluated": evaluated,
        "feasible_count": len(rows),
        "frontier": frontier,
        "selected": best,
        "search_complete": search_complete,
        "domain_size": total,
        "status": status,
        "cost_meta": cost_meta,
        "caveats": caveats or build_caveats("reduced-chain", "unavailable", epsilon),
    }


def render_report(rec, N, m, sizes, epsilon, scenario_name, example_name, synthetic,
                  rng_policy, working_size, cost_meta=None,
                  timing_estimates=None, cost_interval=None,
                  empirical_status="unavailable"):
    lines = []
    lines.append(f"# Recommendation report — {example_name}")
    lines.append("")
    if synthetic:
        lines.append("> **Hypothetical / model-level run — no real measurements.** ")
        lines.append("> Costs and budgets are analytical, not observed.")
        lines.append("")
    lines.append(f"- N: {N} | m (left pile): {m} | right pile: {N - m} | k sizes: {sizes}")
    lines.append(f"- epsilon target: {float(epsilon):.6g} (default 1/1000)")
    lines.append(f"- cost scenario: {scenario_name}")
    lines.append(f"- RNG policy: {rng_policy}")
    lines.append(f"- feasible candidates: {rec['feasible_count']} (evaluated {rec['candidates_evaluated']})")
    if working_size is not None:
        lines.append(f"- working-size constraint: {working_size}")
    if cost_meta and "table" in cost_meta:
        lines.append(f"- cost source: table `{cost_meta['table']['name']}` ({cost_meta['table']['unit']})")
    elif cost_meta and "timing" in cost_meta:
        lines.append("- cost source: timing-derived (median per-completed seconds from raw observations)")
    if cost_interval is not None:
        lines.append(f"- cost interval: [{float(cost_interval[0]):.6g}, {float(cost_interval[1]):.6g}] (declared/observed)")
    lines.append("")

    if not rec["feasible"]:
        if rec.get("status") == "incomplete_search":
            # Truncated search: never claim global infeasibility — only that
            # no feasible candidate was found among the evaluated ones.
            lines.append("## Result: INCOMPLETE SEARCH")
            lines.append("")
            lines.append(
                f"The search was truncated by the declared search limit: "
                f"{rec['candidates_evaluated']} of "
                f"{rec.get('domain_size', rec['candidates_evaluated'])} "
                f"declared-domain candidates were evaluated.")
            lines.append("No feasible candidate was found among the evaluated candidates; "
                         "this is not a global infeasibility claim for the declared domain "
                         "and the remaining candidates were not evaluated.")
            lines.append("Re-run without --search-limit (or with a larger limit) for a "
                         "complete search, or with a larger terminal-riffle range or epsilon.")
        else:
            lines.append("## Result: NOT FEASIBLE")
            lines.append("")
            lines.append("No candidate in the declared domain satisfies the epsilon target "
                         "(complete search).")
            lines.append("Re-run with a larger terminal-riffle range or a larger epsilon.")
        lines.append("")
        lines.append("## Caveats")
        for c in rec["caveats"]:
            lines.append(f"- {c}")
        return lines

    sel = rec["selected"]
    lines.append("## Selected candidate")
    lines.append("")
    if not rec.get("search_complete", True):
        lines.append("- best found within an incomplete search (declared search limit); "
                     "not a proven global optimum; no complete frontier is asserted")
    lines.append(f"- sequence: {tuple(sel['seq'])} ({len(sel['seq'])} exchanges)")
    lines.append(f"- left riffles: {sel['r']} | right riffles: {sel['s']}")
    lines.append(f"- certified budget: {float(sel['budget']):.10g} ({sel['status']})")
    sel_cost = sel['cost']
    sel_cost_s = f"{float(sel_cost):.6g}" if isinstance(sel_cost, F) else str(sel_cost)
    lines.append(f"- cost: {sel_cost_s} ({scenario_name} units)")
    lines.append("")

    lines.append("## Ordered physical steps")
    lines.append("")
    for step in build_protocol_steps(N, m, sel["seq"], sel["r"], sel["s"]):
        lines.append(f"{step['order']}. **{step['action']}** — {step['description']}")
    lines.append("")

    if timing_estimates is not None:
        lines.append("## Estimated timing breakdown")
        lines.append("")
        for part in timing_estimates["parts"]:
            lines.append(f"- {part['action']}: {part['count']} step(s) — {part['seconds']:.6g} s")
        lines.append(f"- total estimated seconds: {timing_estimates['total_seconds']:.6g} s")
        lines.append("")
        lines.append("## Final recombination")
        lines.append("")
        lines.append("- After the last local-riffle phase, re-square the left and right piles")
        lines.append("  into a single squared stack (fixed concatenation order).")
        lines.append("")
    else:
        lines.append("## Final recombination")
        lines.append("")
        lines.append("- After the last local-riffle phase, re-square the left and right piles")
        lines.append("  into a single squared stack (fixed concatenation order).")
        lines.append("")

    lines.append("## Comparison + Pareto choices")
    lines.append("")
    frontier = rec["frontier"]
    for i, row in enumerate(frontier[:5]):
        row_cost = row['cost']
        row_cost_s = f"{float(row_cost):.6g}" if isinstance(row_cost, F) else str(row_cost)
        lines.append(
            f"- #{i + 1}: seq={tuple(row['seq'])} r={row['r']} s={row['s']} "
            f"cost={row_cost_s} budget={float(row['budget']):.6g}")
    if len(frontier) > 5:
        lines.append(f"- … and {len(frontier) - 5} more nondominated candidates")
    lines.append("")

    lines.append("## Model / status")
    lines.append("")
    lines.append("- **exact**: reduced-chain protocol distance (exact TV) + product TV")
    lines.append("  (model: two-pile exact product law, k=exact state-carrying chain)")
    lines.append("- **upper-bound**: collision sufficient bound (tighter than exact contraction")
    lines.append("  is not claimed; reported as model-specific)")
    if timing_estimates is not None:
        lines.append("- **empirical**: estimated from raw timing rows (derived, not raw)")
    else:
        lines.append("- **empirical**: not available — no real-measurement data in this run")
    lines.append("")

    lines.append("## Caveats")
    lines.append("")
    for c in rec["caveats"]:
        lines.append(f"- {c}")
    lines.append("")
    return lines


def render_json(rec, N, m, sizes, epsilon, scenario_name, example_name, synthetic,
                rng_policy, working_size, steps, cost_meta=None,
                timing_estimates=None, cost_interval=None, empirical_status="unavailable"):
    sel = rec.get("selected")
    out = {
        "example": example_name,
        "N": N,
        "m": m,
        "sizes": list(sizes),
        "epsilon": float(epsilon),
        # Exact rational epsilon as a string — the numeric `epsilon` field is
        # presentation rounding; this field is lossless for certificate consumers.
        "epsilon_exact": str(F(epsilon)),
        "scenario": scenario_name,
        "synthetic": synthetic,
        "rng_policy": rng_policy,
        "working_size": working_size,
        "feasible": rec["feasible"],
        "candidates_evaluated": rec["candidates_evaluated"],
        "feasible_count": rec["feasible_count"],
        "search_complete": rec.get("search_complete", False),
        "status": rec.get("status", "unknown"),
        "empirical_status": empirical_status,
        "caveats": rec["caveats"],
    }
    if cost_meta:
        if "table" in cost_meta:
            out["cost_source"] = f"table:{cost_meta['table']['name']}"
            out["cost_table"] = cost_meta["table"]
        if "timing" in cost_meta:
            out["cost_source"] = "timing-derived"
            out["timing"] = cost_meta["timing"]
    if cost_interval is not None:
        out["cost_interval"] = {"lo": float(cost_interval[0]), "hi": float(cost_interval[1])}
    if timing_estimates is not None:
        out["timing_estimates"] = {
            "parts": [{"action": p["action"], "count": p["count"],
                       "seconds": float(p["seconds"])} for p in timing_estimates["parts"]],
            "total_seconds": float(timing_estimates["total_seconds"]),
        }
    if sel is not None:
        out["selected"] = {
            "seq": list(sel["seq"]),
            "r": sel["r"],
            "s": sel["s"],
            "budget_float": float(sel["budget"]),
            "budget_exact": str(F(sel["budget"])) if isinstance(sel["budget"], F) else None,
            "cost": float(sel["cost"]) if isinstance(sel["cost"], F) else sel["cost"],
            "cost_exact": str(F(sel["cost"])) if isinstance(sel["cost"], F) else None,
            "status": sel["status"],
        }
        out["steps"] = steps
        out["frontier"] = [
            {"seq": list(row["seq"]), "r": row["r"], "s": row["s"],
             "cost": float(row["cost"]) if isinstance(row["cost"], F) else row["cost"],
             "cost_exact": str(F(row["cost"])) if isinstance(row["cost"], F) else None,
             "budget_float": float(row["budget"])}
            for row in rec["frontier"][:10]
        ]
    return out


def main():
    parser = argparse.ArgumentParser(description="Shufflemath recommendation CLI")
    parser.add_argument("--example", type=int, choices=sorted(EXAMPLES), default=None,
                        help="quick preset: 40, 52, 60, or 99")
    parser.add_argument("--N", type=int, default=None)
    parser.add_argument("--m", type=int, default=None)
    parser.add_argument("--sizes", type=str, default=None)
    parser.add_argument("--max-len", type=int, default=None)
    parser.add_argument("--rlo", type=int, default=None)
    parser.add_argument("--rhi", type=int, default=None)
    parser.add_argument("--slo", type=int, default=None)
    parser.add_argument("--shi", type=int, default=None)
    parser.add_argument("--epsilon", type=_parse_epsilon, default=None,
                        help="target tolerance epsilon: an exact decimal or "
                             "fraction in (0, 1]; an explicit value overrides "
                             "the example preset (default: the preset's "
                             "epsilon, else 1/1000). Feasibility is strict: "
                             "budget < epsilon, so an exact tie is infeasible")
    parser.add_argument("--cost-scenario", choices=sorted(SCENARIOS), default="unit")
    parser.add_argument("--cost-table", type=str, default=None,
                        help="path to a JSON cost table (declared per-action costs + optional uncertainty)")
    parser.add_argument("--timing-tsv", type=str, default=None,
                        help="path to a v1 TSV timing file (raw observations)")
    parser.add_argument("--timing-csv", type=str, default=None,
                        help="path to a v1 CSV timing file (raw observations)")
    parser.add_argument("--search-limit", type=int, default=None,
                        help="finite declared search limit (candidates evaluated)")
    parser.add_argument("--working-size", type=int, default=None,
                        help="practical working-set constraint (recorded, not verified)")
    parser.add_argument("--rng-policy", default="fixed",
                        help="recorded RNG/selection policy label for this run")
    parser.add_argument("--synthetic", action="store_true",
                        help="label this run as hypothetical/synthetic (no real measurements)")
    parser.add_argument("--output", choices=("text", "json"), default="text")
    parser.add_argument("--report-path", type=str, default=None,
                        help="also write the machine-readable JSON report to this path")
    args = parser.parse_args()

    if args.cost_table and (args.timing_tsv or args.timing_csv):
        parser.error("--cost-table and --timing-tsv/--timing-csv are mutually exclusive")

    timing_path = args.timing_tsv or args.timing_csv
    timing_records = None
    if timing_path is not None:
        try:
            timing_records = _load_timing(timing_path)
        except Exception as e:
            parser.error(f"cannot load timing data from {timing_path!r}: {e}")
        if not timing_records:
            parser.error(f"timing file {timing_path!r} contains no validated records")
        if len(timing_records) and not any(r.action == "protocol" for r in timing_records):
            # Not fatal — protocol rows are needed only for the timing-derived
            # protocol-level estimates; per-action costs still apply.
            pass

    cost_fn, cost_meta = None, None
    if args.cost_table is not None:
        try:
            cost_fn, cost_meta = _cost_fn_for(args.cost_table, None, None)
        except CostTableError as e:
            parser.error(str(e))
    elif timing_records is not None:
        cost_fn, cost_meta = _cost_fn_for(None, timing_records, timing_path)

    # Declared cost tables are model parameters (like the synthetic cost
    # regimes), not measurements — empirical stays "unavailable". Timing-derived
    # costs come from observed raw rows, so they are labeled "estimated".
    empirical_status = "unavailable"
    if cost_meta and "timing" in cost_meta:
        empirical_status = "estimated"

    if args.example is not None:
        # A preset declares the deck shape AND its own epsilon target;
        # explicit deck-shape arguments are incompatible with it — reject
        # rather than silently ignore.  (Epsilon/search/cost/label overrides
        # remain compatible.)
        incompatible = [name for name, value in (
            ("--N", args.N), ("--m", args.m), ("--sizes", args.sizes),
            ("--max-len", args.max_len), ("--rlo", args.rlo),
            ("--rhi", args.rhi), ("--slo", args.slo), ("--shi", args.shi),
        ) if value is not None]
        if incompatible:
            parser.error("--example is incompatible with "
                         + ", ".join(incompatible)
                         + " (the preset declares the deck shape)")
        N, m, sizes, max_len, rlo, rhi, slo, shi, example_epsilon = EXAMPLES[args.example]
        example_name = f"example-{args.example}"
    else:
        N = args.N if args.N is not None else 99
        m = args.m if args.m is not None else 50
        if m < 1 or m >= N:
            parser.error("--m must be in [1, N-1]")
        sizes = tuple(int(x) for x in args.sizes.split(",")) if args.sizes else (24, 25, 26)
        max_len = args.max_len if args.max_len is not None else 4
        rlo = args.rlo if args.rlo is not None else 16
        rhi = args.rhi if args.rhi is not None else 23
        slo = args.slo if args.slo is not None else 16
        shi = args.shi if args.shi is not None else 23
        example_name = "custom"
        example_epsilon = None

    if max_len < 0:
        parser.error("--max-len must be >= 0")
    if rlo > rhi or slo > shi:
        parser.error("rlo/slo must be <= rhi/shi")
    if any(k < 1 for k in sizes):
        parser.error("--sizes must be >= 1")

    # ONE effective epsilon for the evaluator, output, caveats, and cost-table
    # reports: an explicit argument wins over the preset, the preset wins over
    # the declared fallback.  An explicitly supplied value (even one equal to a
    # former default) is never confused with an omitted flag; it was parsed
    # exactly from its original string and lies in (0, 1].
    if args.epsilon is not None:
        epsilon = args.epsilon
    elif example_epsilon is not None:
        epsilon = F(example_epsilon).limit_denominator(10 ** 12)
    else:
        epsilon = EPS
    synthetic = args.synthetic

    cost_interval = None
    timing_estimates = None
    caveats = None
    if args.cost_table is not None:
        load_cost_table(args.cost_table)  # validate the declared table
        caveats = build_caveats("reduced-chain", empirical_status, epsilon,
                                cost_meta, timing_mode="table")
    elif timing_records is not None:
        caveats = build_caveats("reduced-chain", empirical_status, epsilon,
                                cost_meta, timing_mode="timing")

    rec = recommend(N, m, sizes, max_len, rlo, rhi, slo, shi, epsilon,
                    args.cost_scenario, args.search_limit,
                    working_size=args.working_size, rng_policy=args.rng_policy,
                    cost_fn=cost_fn, cost_meta=cost_meta, caveats=caveats)
    sel = rec.get("selected")
    steps = build_protocol_steps(N, m, sel["seq"], sel["r"], sel["s"]) if sel else []

    cost_interval = None
    timing_estimates = None
    if sel is not None and cost_meta:
        if "table" in cost_meta:
            table = load_cost_table(args.cost_table)
            cost_interval = candidate_cost_interval(
                table, len(sel["seq"]), sel["r"], sel["s"], len(sel["seq"]) + 4)
        elif "timing" in cost_meta:
            timing_estimates = _timing_step_estimates(cost_meta, sel["seq"], sel["r"], sel["s"])

    scenario_label = "cost-table:" + cost_meta["table"]["name"] if (cost_meta and "table" in cost_meta) else (
        "timing-derived" if (cost_meta and "timing" in cost_meta) else args.cost_scenario)

    if args.output == "json":
        payload = render_json(rec, N, m, sizes, epsilon, scenario_label,
                             example_name, synthetic, args.rng_policy,
                             args.working_size, steps, cost_meta=cost_meta,
                             timing_estimates=timing_estimates,
                             cost_interval=cost_interval,
                             empirical_status=empirical_status)
        print(json.dumps(payload, indent=2))
    else:
        for line in render_report(rec, N, m, sizes, epsilon, scenario_label,
                                 example_name, synthetic, args.rng_policy,
                                 args.working_size, cost_meta=cost_meta,
                                 timing_estimates=timing_estimates,
                                 cost_interval=cost_interval,
                                 empirical_status=empirical_status):
            print(line)

    if args.report_path:
        payload = render_json(rec, N, m, sizes, epsilon, scenario_label,
                             example_name, synthetic, args.rng_policy,
                             args.working_size, steps, cost_meta=cost_meta,
                             timing_estimates=timing_estimates,
                             cost_interval=cost_interval,
                             empirical_status=empirical_status)
        with open(args.report_path, "w", encoding="utf-8") as fh:
            fh.write(json.dumps(payload, indent=2))
        if args.output == "text":
            print(f"\nJSON report written to {args.report_path}")


if __name__ == "__main__":
    main()
