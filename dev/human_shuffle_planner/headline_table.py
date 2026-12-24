#!/usr/bin/env python3
"""Run the planner on every headline instance and print the [L, U] table.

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

SIZES = (6, 52, 99, 100, 200, 500, 1000)
INSTANCES = [(n, eps, "reference_constant_time") for n in SIZES for eps in (100, 1000)]
INSTANCES += [(503, eps, "size_dependent_example") for eps in (100, 1000)]


def row(instance):
    n, inv_eps, name = instance
    prof = load_profile(str(ROOT / f"examples/profiles/{name}.json"))
    r = plan(prof, n, F(1, inv_eps))
    low, up = r.lower_bound_seconds, r.incumbent_seconds
    how = next((x for x in r.notes if "certificate" in x or "exact" in x), "")
    how = how.split("; paper proof")[0].split("; chain")[0]
    return (f"| N={n}, 1/{inv_eps}{' (size-dep., cap 47)' if n == 503 else ''} "
            f"| {float(low):.6g} | {float(up):.6g} | {float(up / low):.1f}x "
            f"| {r.status} | {how}; L: {r.lower_bound_source} |")


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--jobs", type=int, default=8)
    jobs = ap.parse_args().jobs
    print("| Instance | L (s) | U (s) | U/L | Status | Certificates |")
    print("|---|---|---|---|---|---|")
    with ProcessPoolExecutor(jobs) as pool:
        for line in pool.map(row, INSTANCES):
            print(line, flush=True)


if __name__ == "__main__":
    main()
