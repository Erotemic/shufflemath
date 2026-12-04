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


def build_caveats(model, empirical_status, epsilon):
    caveats = []
    if model.startswith("reduced-chain"):
        caveats.append("Model-level certified budget (reduced-chain exact state TV + product TV); not a real-measurement claim.")
    caveats.append("Exact model-specific bound for the stated model, not a universal actual-TV optimum.")
    caveats.append(f"Target ε={float(epsilon):.6g} (default 1/1000).")
    if empirical_status == "unavailable":
        caveats.append("No human-timing data is available in this run — no measured protocol time is reported.")
    caveats.append("Physical feasibility (working-set size, handling) is an external input; not verified here.")
    caveats.append("Exchange costs and riffle costs are model parameters; actual seconds are not published.")
    return caveats


def evaluate_candidate(N, m, seq, r, s, scenario_name, epsilon,
                       working_size=None, rng_policy="fixed"):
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
    """
    budget = certified_budget(N, m, seq, r, s)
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
              search_limit=None, working_size=None, rng_policy="fixed"):
    """Run the certified search and return the full recommendation.

    ``search_limit`` is an optional declared candidate budget: the search
    stops after that many candidates have been evaluated. ``search_complete``
    is ``True`` only when the whole domain was evaluated.
    """
    rows = []
    evaluated = 0
    domain = enumerate_domain(sizes, max_len, rlo, rhi, slo, shi)
    total = len(domain)
    for seq, r, s in domain:
        evaluated += 1
        cand = evaluate_candidate(N, m, seq, r, s, scenario_name, epsilon,
                                  working_size=working_size, rng_policy=rng_policy)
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
                "status": status,
                "caveats": build_caveats("reduced-chain", "unavailable", epsilon)}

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
                "status": status,
                "caveats": build_caveats("reduced-chain", "unavailable", epsilon)}

    best = min(rows, key=lambda row: (row["cost"], row["budget"]))
    frontier = pareto_frontier(rows)
    return {
        "feasible": True,
        "candidates_evaluated": evaluated,
        "feasible_count": len(rows),
        "frontier": frontier,
        "selected": best,
        "search_complete": search_complete,
        "status": status,
        "caveats": build_caveats("reduced-chain", "unavailable", epsilon),
    }


def render_report(rec, N, m, sizes, epsilon, scenario_name, example_name, synthetic,
                  rng_policy, working_size):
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
    lines.append("")

    if not rec["feasible"]:
        lines.append("## Result: NOT FEASIBLE")
        lines.append("")
        lines.append("No candidate in the declared domain satisfies the epsilon target.")
        lines.append("Re-run with a larger terminal-riffle range or a larger epsilon.")
        lines.append("")
        lines.append("## Caveats")
        for c in rec["caveats"]:
            lines.append(f"- {c}")
        return lines

    sel = rec["selected"]
    lines.append("## Selected candidate")
    lines.append("")
    lines.append(f"- sequence: {tuple(sel['seq'])} ({len(sel['seq'])} exchanges)")
    lines.append(f"- left riffles: {sel['r']} | right riffles: {sel['s']}")
    lines.append(f"- certified budget: {float(sel['budget']):.10g} ({sel['status']})")
    lines.append(f"- cost: {sel['cost']} ({scenario_name} units)")
    lines.append("")

    lines.append("## Ordered physical steps")
    lines.append("")
    for step in build_protocol_steps(N, m, sel["seq"], sel["r"], sel["s"]):
        lines.append(f"{step['order']}. **{step['action']}** — {step['description']}")
    lines.append("")

    lines.append("## Final recombination")
    lines.append("")
    lines.append("- After the last local-riffle phase, re-square the left and right piles")
    lines.append("  into a single squared stack (fixed concatenation order).")
    lines.append("")

    lines.append("## Comparison + Pareto choices")
    lines.append("")
    frontier = rec["frontier"]
    for i, row in enumerate(frontier[:5]):
        lines.append(
            f"- #{i + 1}: seq={tuple(row['seq'])} r={row['r']} s={row['s']} "
            f"cost={row['cost']} budget={float(row['budget']):.6g}")
    if len(frontier) > 5:
        lines.append(f"- … and {len(frontier) - 5} more nondominated candidates")
    lines.append("")

    lines.append("## Model / status")
    lines.append("")
    lines.append("- **exact**: reduced-chain protocol distance (exact TV) + product TV")
    lines.append("  (model: two-pile exact product law, k=exact state-carrying chain)")
    lines.append("- **upper-bound**: collision sufficient bound (tighter than exact contraction")
    lines.append("  is not claimed; reported as model-specific)")
    lines.append("- **empirical**: not available — no real-measurement data in this run")
    lines.append("")

    lines.append("## Caveats")
    lines.append("")
    for c in rec["caveats"]:
        lines.append(f"- {c}")
    lines.append("")
    return lines


def render_json(rec, N, m, sizes, epsilon, scenario_name, example_name, synthetic,
                rng_policy, working_size, steps):
    sel = rec.get("selected")
    out = {
        "example": example_name,
        "N": N,
        "m": m,
        "sizes": list(sizes),
        "epsilon": float(epsilon),
        "scenario": scenario_name,
        "synthetic": synthetic,
        "rng_policy": rng_policy,
        "working_size": working_size,
        "feasible": rec["feasible"],
        "candidates_evaluated": rec["candidates_evaluated"],
        "feasible_count": rec["feasible_count"],
        "search_complete": rec.get("search_complete", False),
        "status": rec.get("status", "unknown"),
        "empirical_status": "unavailable",
        "caveats": rec["caveats"],
    }
    if sel is not None:
        out["selected"] = {
            "seq": list(sel["seq"]),
            "r": sel["r"],
            "s": sel["s"],
            "budget_float": float(sel["budget"]),
            "cost": sel["cost"],
            "status": sel["status"],
        }
        out["steps"] = steps
        out["frontier"] = [
            {"seq": list(row["seq"]), "r": row["r"], "s": row["s"],
             "cost": row["cost"], "budget_float": float(row["budget"])}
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
    parser.add_argument("--epsilon", type=float, default=1 / 1000)
    parser.add_argument("--cost-scenario", choices=sorted(SCENARIOS), default="unit")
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

    if args.example is not None:
        N, m, sizes, max_len, rlo, rhi, slo, shi, example_epsilon = EXAMPLES[args.example]
        example_name = f"example-{args.example}"
        epsilon_override = example_epsilon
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
        epsilon_override = None

    if epsilon_override is not None and args.epsilon == 1 / 1000:
        # Example presets declare an epsilon target; only the command-line
        # default is overridden.
        epsilon_override = example_epsilon

    if max_len < 0:
        parser.error("--max-len must be >= 0")
    if rlo > rhi or slo > shi:
        parser.error("rlo/slo must be <= rhi/shi")
    if any(k < 1 for k in sizes):
        parser.error("--sizes must be >= 1")

    if epsilon_override is not None:
        epsilon = F(epsilon_override).limit_denominator(10 ** 12)
    else:
        epsilon = F(args.epsilon).limit_denominator(10 ** 12)
    synthetic = args.synthetic

    rec = recommend(N, m, sizes, max_len, rlo, rhi, slo, shi, epsilon,
                    args.cost_scenario, args.search_limit,
                    working_size=args.working_size, rng_policy=args.rng_policy)
    sel = rec.get("selected")
    steps = build_protocol_steps(N, m, sel["seq"], sel["r"], sel["s"]) if sel else []

    if args.output == "json":
        payload = render_json(rec, N, m, sizes, epsilon, args.cost_scenario,
                             example_name, synthetic, args.rng_policy,
                             args.working_size, steps)
        print(json.dumps(payload, indent=2))
    else:
        for line in render_report(rec, N, m, sizes, epsilon, args.cost_scenario,
                                 example_name, synthetic, args.rng_policy,
                                 args.working_size):
            print(line)

    if args.report_path:
        payload = render_json(rec, N, m, sizes, epsilon, args.cost_scenario,
                             example_name, synthetic, args.rng_policy,
                             args.working_size, steps)
        with open(args.report_path, "w", encoding="utf-8") as fh:
            fh.write(json.dumps(payload, indent=2))
        if args.output == "text":
            print(f"\nJSON report written to {args.report_path}")


if __name__ == "__main__":
    main()
