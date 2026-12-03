#!/usr/bin/env python3
"""Exact descent-based TV tables (task 5.1).

Computes the exact GSR total-variation table at representative deck sizes —
N=52, 49, 50, 99 — from the exact Eulerian-inversion arithmetic shared with
the Lean certificates (`EulerianBridge`/`LabelFiberCount`/`ExactTV`). The
table is cross-checked against the visualization model's `gsr_tv`.

EXACT-COMPUTATION (stdlib-only, exact rationals) — NOT a Lean theorem.

Usage:
  python3 experiments/exact_tables.py
  python3 experiments/exact_tables.py --sizes 52,49,50,99 --max-riffles 20
"""
from __future__ import annotations

import argparse
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))
sys.path.insert(0, str(ROOT / "visualizations"))

from literature_model_checks import single_tv  # noqa: E402

import importlib.util  # noqa: E402

_viz_spec = importlib.util.spec_from_file_location(
    "shuffleviz_model_check", str(ROOT / "visualizations" / "shuffleviz" / "model.py"))
_viz_model = importlib.util.module_from_spec(_viz_spec)
_viz_spec.loader.exec_module(_viz_model)
gsr_tv = _viz_model.gsr_tv  # noqa: E402

# Reference 43-vs-32 comparison values pinned in docs/experimental_plan.md §6
# and used by optimizer_report.py. Kept here as an internal consistency check.
EPS = F(1, 1000)


def table(sizes, max_riffles):
    """Exact TV per (N, r) over the declared grid.

    Returns a flat list of dicts so a JSON dump stays schema-stable.
    """
    rows = []
    for N in sizes:
        for r in range(0, max_riffles + 1):
            exact = single_tv(N, r)
            viz = gsr_tv(N, r)
            assert exact == viz, (N, r, exact, viz)
            rows.append({
                "N": N,
                "riffles": r,
                "tv": exact,
                "tv_float": float(exact),
                "le_target": exact < EPS,
            })
    return rows


def first_feasible(rows, N, epsilon):
    """Smallest r with TV < epsilon for deck size N."""
    for row in rows:
        if row["N"] == N and row["tv"] < epsilon:
            return row["riffles"], row["tv"]
    return None, None


def commander_certificate_comparison():
    """The 43-vs-32-riffle certificate comparison (N=99, 50/49, k=25)."""
    from literature_model_checks import fixed_exchange_tv, product_tv

    q3 = fixed_exchange_tv(99, 50, 25, 3)
    b43 = q3 + F(1225, 2 ** 22) + F(1176, 2 ** 21)
    b32 = q3 + product_tv(50, 49, 16, 16)
    return {
        "N": 99,
        "m": 50,
        "k": 25,
        "q3": q3,
        "certificates": [
            {
                "name": "43-riffle (collision sufficient bound)",
                "exchanges": 3,
                "left": 22,
                "right": 21,
                "total_riffles": 43,
                "budget": b43,
                "feasible": b43 < EPS,
            },
            {
                "name": "32-riffle (exact product TV)",
                "exchanges": 3,
                "left": 16,
                "right": 16,
                "total_riffles": 32,
                "budget": b32,
                "feasible": b32 < EPS,
            },
        ],
    }


def main():
    parser = argparse.ArgumentParser(description="Exact descent-based TV tables")
    parser.add_argument("--sizes", type=str, default="52,49,50,99")
    parser.add_argument("--max-riffles", type=int, default=20)
    args = parser.parse_args()

    sizes = [int(x) for x in args.sizes.split(",")]
    rows = table(sizes, args.max_riffles)

    print(f"Exact descent-based TV tables (N={sizes})")
    print("=" * 78)
    for N in sizes:
        best_r, best_tv = first_feasible(rows, N, EPS)
        print(f"\nN={N}:")
        print(f"  exact table cross-checked against visualization model (gsr_tv) for r=0..{args.max_riffles}")
        print(f"  first r with TV < 1/1000: {best_r}  (TV = {float(best_tv):.6f})")
        for r in range(0, args.max_riffles + 1):
            tv = next(row["tv"] for row in rows if row["N"] == N and row["riffles"] == r)
            print(f"    r={r:2d}  TV={float(tv):.6f}")

    print()
    print("=" * 78)
    print("43-vs-32-riffle certificate comparison (N=99, 50/49, k=25, 3 exchanges)")
    print("=" * 78)
    comp = commander_certificate_comparison()
    print(f"q3 (three-exchange ideal TV constant) = {comp['q3']} ~= {float(comp['q3']):.10g}")
    for cert in comp["certificates"]:
        print(f"  {cert['name']}:")
        print(f"    3 exchanges + {cert['left']} left + {cert['right']} right = {cert['total_riffles']} total riffles")
        print(f"    budget = {float(cert['budget']):.10g}  (< 1/1000: {cert['feasible']})")


if __name__ == "__main__":
    main()
