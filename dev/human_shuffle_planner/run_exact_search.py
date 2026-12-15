#!/usr/bin/env python3
"""Driver for prolonged exact-oracle searches with progress reporting.

Runs :func:`experiments.human_shuffle.oracle.exact_min_time` for one
(profile, n, eps, limit) instance and appends the outcome as one JSON line
to a results file.  ``None`` results mean "no feasible plan within the
horizon" — NOT global infeasibility — unless the caller's horizon argument
makes the search exhaustive by construction (e.g. the horizon equals a
certified feasible incumbent cost, so any answer decides optimality).

Usage:
    python3 dev/human_shuffle_planner/run_exact_search.py \
        --n 6 --epsilon 1/100 --limit 24 \
        [--profile PATH] [--allow-swap] [--riffle-max K] \
        [--progress 60] [--out PATH] [--tag TEXT]

The default profile is the operator scaffold fixture
``examples/profiles/reference_constant_time.json``.  All times in that
profile are synthetic; results are evidence about the declared model only.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from fractions import Fraction

REPO = os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__))))
sys.path.insert(0, REPO)

from experiments.human_shuffle.oracle import exact_min_time  # noqa: E402
from experiments.human_shuffle.profile import load_profile  # noqa: E402

DEFAULT_PROFILE = os.path.join(
    REPO, "examples", "profiles", "reference_constant_time.json")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--epsilon", type=str, required=True,
                    help="exact rational, e.g. 1/100")
    ap.add_argument("--limit", type=str, required=True,
                    help="exact rational search horizon, e.g. 24")
    ap.add_argument("--profile", default=DEFAULT_PROFILE)
    ap.add_argument("--allow-swap", action="store_true")
    ap.add_argument("--riffle-max", type=int, default=None)
    ap.add_argument("--no-prune", action="store_true",
                    help="disable the admissible horizon prunes")
    ap.add_argument("--progress", type=float, default=60.0,
                    help="stderr progress cadence in seconds (0 = silent)")
    ap.add_argument("--out", default=os.path.join(
        REPO, "docs", "planning", "matrix-results", "2026-12-15",
        "exact-search-log.jsonl"))
    ap.add_argument("--tag", default=None)
    args = ap.parse_args()

    eps = Fraction(args.epsilon)
    limit = Fraction(args.limit)
    prof = load_profile(args.profile)
    t0 = time.monotonic()
    print(f"[driver] start n={args.n} eps={eps} limit={limit} "
          f"profile={prof.name} prune={not args.no_prune}",
          file=sys.stderr, flush=True)
    res = exact_min_time(prof, args.n, eps, allow_swap=args.allow_swap,
                         limit=limit, riffle_max=args.riffle_max,
                         prune=not args.no_prune,
                         progress=args.progress or None)
    elapsed = time.monotonic() - t0
    row = {
        "tag": args.tag or f"n={args.n}-eps={eps}-limit={limit}",
        "n": args.n,
        "epsilon": str(eps),
        "limit": str(limit),
        "profile": prof.name,
        "allow_swap": args.allow_swap,
        "prune": not args.no_prune,
        "found": res is not None,
        "cost": str(res[0]) if res else None,
        "tv": str(res[2]) if res else None,
        "path_ops": len(res[1]) if res else None,
        "elapsed_seconds": round(elapsed, 1),
        "note": ("no feasible plan within the horizon; NOT a proof of "
                 "global infeasibility" if res is None else
                 "first feasible pop within the horizon; optimal if the "
                 "horizon equals a certified feasible incumbent cost"),
    }
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    with open(args.out, "a") as fh:
        fh.write(json.dumps(row) + "\n")
    print(f"[driver] done in {elapsed:.1f}s: {json.dumps(row)}",
          file=sys.stderr, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())