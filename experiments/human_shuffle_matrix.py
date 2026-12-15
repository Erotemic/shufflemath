#!/usr/bin/env python3
"""Run the goal §4 instance matrix and write JSON + Markdown evidence.

Rows cover: epsilon = 1/100 and 1/1000; N = 1, 2, 3, 4, 6 (exact oracle),
52, 99, 100, 200, 500, 1000; the uneven-capacity case N=503 with cap=47;
N <= cap and cap=1 controls; the reference, slow-riffle, slow-handling,
and size-dependent synthetic profiles; and both operation models with
separate certificates (the randomized-count rows enable the opt-in model
explicitly on a copy of the profile).

Outputs:
  <out>/matrix.json          full per-row evidence (exact rationals)
  <out>/matrix.md            human-readable summary table

Statuses and gaps are reported as produced; a BOUNDED row is not closure.
"""
from __future__ import annotations

import argparse
import dataclasses
import json
import os
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle.planner import plan
from experiments.human_shuffle.profile import load_profile, synthetic_profile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROFILES = os.path.join(REPO, "examples", "profiles")


def build_profiles():
    ref = load_profile(os.path.join(PROFILES, "reference_constant_time.json"))
    slow_riffle = load_profile(os.path.join(PROFILES, "slow_riffles.json"))
    slow_handling = load_profile(os.path.join(PROFILES, "slow_handling.json"))
    size_dep = load_profile(os.path.join(PROFILES, "size_dependent_example.json"))
    rng_ref = dataclasses.replace(ref, randomized_counts_enabled=True)
    rng_size = dataclasses.replace(size_dep, randomized_counts_enabled=True)
    cap1 = synthetic_profile("cap1_control", 1,
                             {"riffle": "3", "cut": "2", "stack": "2"})
    return {
        "reference": ref,
        "slow_riffles": slow_riffle,
        "slow_handling": slow_handling,
        "size_dependent": size_dep,
        "reference_rng": rng_ref,
        "size_dependent_rng": rng_size,
        "cap1": cap1,
    }


def specs(quick: bool):
    """(label, profile_key, n, eps, model) rows of the §4 matrix."""
    out = []
    epsilons = [F(1, 100), F(1, 1000)]
    core_ns = [1, 2, 3, 4, 6, 52, 99, 100, 200, 500, 1000]
    for eps in epsilons:
        for n in core_ns:
            out.append((f"reference N={n} eps={eps}", "reference", n, eps,
                        "ideal"))
    # Uneven capacity: N=503 with cap=47 (size-dependent profile).
    for eps in epsilons:
        out.append((f"size_dependent N=503 cap=47 eps={eps}",
                    "size_dependent", 503, eps, "ideal"))
        out.append((f"size_dependent_rng N=503 cap=47 eps={eps}",
                    "size_dependent_rng", 503, eps, "randomized_counts"))
    # N <= cap control (reference cap=50, N=6 already in core; add N=50).
    out.append(("reference N=50 (=cap) eps=1/100", "reference", 50,
                F(1, 100), "ideal"))
    # cap=1 control: no riffle possible -> no ideal-model plan.
    out.append(("cap1_control N=6 eps=1/100", "cap1", 6, F(1, 100), "ideal"))
    # Materially different synthetic profiles.
    for eps in epsilons:
        out.append((f"slow_riffles N=52 eps={eps}", "slow_riffles", 52, eps,
                    "ideal"))
        out.append((f"slow_handling N=52 eps={eps}", "slow_handling", 52,
                    eps, "ideal"))
    # Randomized-count model rows (separate certificates, opt-in).
    for eps in epsilons:
        for n in (100, 200, 500, 1000):
            out.append((f"reference_rng N={n} eps={eps}", "reference_rng",
                        n, eps, "randomized_counts"))
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out", default=os.path.join(
        REPO, "docs", "planning", "matrix-results", "2026-12-15"))
    ap.add_argument("--quick", action="store_true",
                    help="shrink family searches (faster, weaker incumbents)")
    ap.add_argument("--only", default=None,
                    help="substring filter on row labels")
    ap.add_argument("--r-max", type=int, default=None)
    ap.add_argument("--p-max", type=int, default=None)
    ap.add_argument("--exact-max-n", type=int, default=None,
                    help="override the exact-oracle deck-size cutoff "
                         "(default: planner's; e.g. 3 keeps eps=1/1000 "
                         "rows on the scalable family search)")
    ap.add_argument("--resume", action="store_true",
                    help="keep rows already present in <out>/matrix.json "
                         "and only compute the missing ones")
    args = ap.parse_args(argv)

    profiles = build_profiles()
    all_rows = specs(args.quick)
    rows = all_rows
    if args.only:
        rows = [r for r in rows if args.only in r[0]]
    os.makedirs(args.out, exist_ok=True)

    json_path = os.path.join(args.out, "matrix.json")
    results = []
    if args.resume and os.path.exists(json_path):
        with open(json_path) as fh:
            results = json.load(fh)
        have = {d["label"] for d in results}
        rows = [r for r in rows if r[0] not in have]
        print(f"resume: {len(results)} rows kept, {len(rows)} to compute",
              flush=True)
    elif args.only and os.path.exists(json_path):
        # A filtered recompute must not clobber the other rows: start from
        # the existing matrix and replace labels in place.
        with open(json_path) as fh:
            results = json.load(fh)
        keep = {r[0] for r in rows}
        results = [d for d in results if d.get("label") not in keep]
        print(f"only: {len(results)} existing rows kept, "
              f"{len(rows)} to recompute (replaced by label)", flush=True)

    # Quick mode shrinks family searches; note that at N=500 the reference
    # witness needs r=16, so quick rows there legitimately report
    # NO_PLAN_WITHIN_BUDGET (the shrunken domain contains no feasible plan)
    # rather than a weak incumbent.
    r_max = args.r_max or (8 if args.quick else 24)
    p_max = args.p_max or (14 if args.quick else None)
    exact_kwargs = {}
    if args.exact_max_n is not None:
        exact_kwargs["exact_max_n"] = args.exact_max_n

    def dump():
        # Incremental evidence: the JSON is complete-so-far after every row,
        # so an interrupted run still leaves honest partial results.
        with open(json_path, "w") as fh:
            json.dump(results, fh, indent=1)

    for label, key, n, eps, model in rows:
        t0 = time.time()
        try:
            res = plan(profiles[key], n, eps, model=model,
                       r_max=r_max, p_max=p_max, **exact_kwargs)
            doc = res.to_json()
            doc.pop("actions", None)  # keep the JSON compact; reruns replay
            doc["label"] = label
            doc["elapsed_s"] = round(time.time() - t0, 1)
            results.append(doc)
            print(f"[{doc['elapsed_s']:>7.1f}s] {label}: {doc['status']}"
                  + (f"  U={doc['incumbent_seconds_float']:.3f}s"
                     if doc["incumbent_seconds_float"] else "")
                  + (f"  L={doc['lower_bound_seconds']}"
                     if doc["lower_bound_seconds"] is not None else ""),
                  flush=True)
        except Exception as exc:  # keep the matrix going; record honestly
            results.append({"label": label, "status": "ERROR",
                            "error": f"{type(exc).__name__}: {exc}"})
            print(f"[error] {label}: {type(exc).__name__}: {exc}", flush=True)
        dump()

    lines = ["# Human-time planner matrix — 2026-12-15", "",
             "| row | status | model | U (s) | TV upper | L (s) | gap |",
             "|---|---|---|---|---|---|---|"]
    for d in results:
        u = d.get("incumbent_seconds_float")
        lines.append(
            f"| {d['label']} | {d['status']} | {d.get('model', '?')} | "
            f"{f'{u:.3f}' if u is not None else '—'} | "
            f"{d.get('tv_upper') or '—'} | {d.get('lower_bound_seconds') or '—'} | "
            f"{d.get('gap') or '—'} |")
    with open(os.path.join(args.out, "matrix.md"), "w") as fh:
        fh.write("\n".join(lines) + "\n")
    print(f"\nwrote {args.out}/matrix.json and matrix.md")
    return 0


if __name__ == "__main__":
    sys.exit(main())