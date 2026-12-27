#!/usr/bin/env python3
"""Run the planner on every headline instance and write the [L, U] tables into
the ledger, between their markers: ideal riffles, riffles that fail 1 time in 20, and
ideal riffles with nothing but what Lean has proved.

    python3 dev/human_shuffle_planner/headline_table.py [--jobs 8]
    python3 dev/human_shuffle_planner/headline_table.py --clumpy-only [--jobs 8]
"""
import argparse
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from math import ceil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT)]

from experiments.human_shuffle.bounds import charged_cuts_time_lower_bound  # noqa: E402
from experiments.human_shuffle.planner import plan  # noqa: E402
from experiments.human_shuffle.profile import load_profile  # noqa: E402

LEDGER = ROOT / "docs/planning/human-time-planner-ledger.md"
SIZES = (6, 52, 99, 100, 200, 500, 1000)
INSTANCES = [(n, eps, "reference_constant_time") for n in SIZES for eps in (3, 10, 100, 1000)]
INSTANCES += [(503, eps, "size_dependent_example") for eps in (3, 10, 100, 1000)]
TABLES = {"headline-table": {}, "faulty-table": {"fault": F(1, 20)}, "proved-table": {"proved": True}}


def row(instance, options):
    n, inv_eps, name = instance
    prof = load_profile(str(ROOT / f"examples/profiles/{name}.json"))
    r = plan(prof, n, F(1, inv_eps), exact_max_n=6, **options)
    low, up = r.lower_bound_seconds, r.incumbent_seconds
    how = next((x for x in r.notes if "certificate" in x or "exact" in x or "Lean" in x), "")
    if r.status == "OPTIMAL":
        how = f"{len(r.actions)} actions: " + ", ".join(sorted({a.kind for a in r.actions}))
    how = (how.split("; paper proof")[0].split("; chain")[0].split("; TV<=")[0]
           .replace("two-sided residual certificate", "two-sided")
           .replace("resting cards certificate, ", "")
           .replace("full piles certificate, ", "")
           .replace(" (catalogue_good, Shufflemath/HumanTime/Catalogue.lean)", "")
           .replace("whole-deck forward-GSR passes; EXACT TV certificate "
                    "(no relaxation)", "passes, exact TV"))
    return (f"| N={n}, 1/{inv_eps}{' (size-dep., cap 47)' if n == 503 else ''} "
            f"| {float(low):.6g} | {float(up):.6g} | {float(up / low):.1f}x "
            f"| {r.status} | {how} | {r.lower_bound_source} |")


def clumpy_floors(n):
    name = "size_dependent_example" if n == 503 else "reference_constant_time"
    profile = load_profile(ROOT / f"examples/profiles/{name}.json")
    cells = [f"N={n}, cap 47" if n == 503 else f"N={n}"]
    for stay in (None, F(3, 5), F(7, 10), F(4, 5)):
        bounds = (charged_cuts_time_lower_bound(profile, n, F(1, e), stay=stay)[0] for e in (100, 1000))
        cells.append(" / ".join(f"{float(t):.8g}" for t in bounds))
    return "| " + " | ".join(cells) + " |"


def clumpy_cell(instance):
    n, stay, e = instance
    profile = load_profile(ROOT / "examples/profiles/reference_constant_time.json")
    result = plan(profile, n, F(1, e), stay=stay)
    low, up = result.lower_bound_seconds, result.incumbent_seconds
    return f"{low} to {up}, {ceil(10 * up / low) / 10:.1f}x"


def clumpy_tables(pool):
    floors = ["| Deck | perfect | stay 0.6 | stay 0.7 | stay 0.8 |", "|---|---|---|---|---|"]
    plans = ["| Deck | stay 0.55, 1/100 | stay 0.55, 1/1000 | stay 0.6, 1/100 | stay 0.6, 1/1000 |",
             "|---|---|---|---|---|"]
    sizes = (50, *SIZES[1:])
    cells = pool.map(clumpy_cell, ((n, s, e) for n in sizes for s in (F(11, 20), F(3, 5)) for e in (100, 1000)))
    floors.extend(pool.map(clumpy_floors, (*SIZES[1:], 503)))
    for n in sizes:
        plans.append(f"| N={n} | " + " | ".join(next(cells) for _ in range(4)) + " |")
    return {"clumpy-floors": "\n".join(floors), "clumpy-plans": "\n".join(plans)}


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--clumpy-only", action="store_true", help="regenerate just the two clumpy riffle tables")
    args = ap.parse_args()
    top = ("| Instance | L | U | U/L | Status | Plan behind U | Bound behind L |\n"
           "|---|---|---|---|---|---|---|")
    with ProcessPoolExecutor(args.jobs) as pool:
        if args.clumpy_only:
            tables = clumpy_tables(pool)
        else:
            rows = {name: pool.map(row, *zip(*((x, options) for x in INSTANCES if x[0] > 6 or name != "proved-table")))
                    for name, options in TABLES.items()}
            tables = {name: "\n".join([top, *lines]) for name, lines in rows.items()}
    text = LEDGER.read_text()
    for name, table in tables.items():
        begin, end = f"<!-- {name} -->", f"<!-- /{name} -->"
        head, rest = text.split(begin)
        text = f"{head}{begin}\n{table}\n{end}{rest.split(end)[1]}"
        print(table)
    LEDGER.write_text(text)


if __name__ == "__main__":
    main()
