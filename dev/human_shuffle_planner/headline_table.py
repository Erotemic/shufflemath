#!/usr/bin/env python3
"""Run the planner on every headline instance and write the [L, U] tables into
the ledger, between their markers: ideal riffles, riffles that fail 1 time in 20, and
ideal riffles with nothing but what Lean has proved.

    python3 dev/human_shuffle_planner/headline_table.py [--jobs 8]
"""
import argparse
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT)]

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


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--jobs", type=int, default=8)
    jobs = ap.parse_args().jobs
    top = ("| Instance | L | U | U/L | Status | Plan behind U | Bound behind L |\n"
           "|---|---|---|---|---|---|---|")
    with ProcessPoolExecutor(jobs) as pool:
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
