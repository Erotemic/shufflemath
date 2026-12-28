#!/usr/bin/env python3
"""Human-time shuffle planner CLI (H4).

Usage examples::

    python3 experiments/human_shuffle_plan.py --n 52 --epsilon 1/100 \
        --profile examples/profiles/reference_constant_time.json --output instructions
    python3 experiments/human_shuffle_plan.py --n 500 --epsilon 1/1000 \
        --profile examples/profiles/reference_constant_time.json --lean-file plan500.lean

**Lean checks every answer.**  The steps, prices and numbers about to be printed are written to a
Lean file that proves them (``experiments/human_shuffle/lean_check.py``), and Lean is run on it; if
it does not accept the file, no plan is printed.  It takes 7 seconds to a minute.
So far Lean has plans for every deck that fits in the hands, and for 52, 99, 100, 200, 500, 503 and
1000 cards.

``--unproved`` searches for faster plans, for any deck and for imperfect riffles, with bounds that
rest on Python and on paper proofs.  Do not rely on those.

The JSON output carries the status vocabulary (OPTIMAL / BOUNDED /
NO_PLAN_WITHIN_BUDGET), the exact rational costs and TV bounds, the
lower bound with its source, X = U/L, what backs each, the time by kind of
handling, and the steps, both replayable and in words.
Exit code is 0 for OPTIMAL, 1 for BOUNDED, 2 for no plan found, 3 if Lean did not accept the answer.
"""
from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from math import ceil

sys.path.insert(0, __file__.rsplit("/", 2)[0])

from experiments.human_shuffle.actions import interpret  # noqa: E402
from experiments.human_shuffle.lean_check import check  # noqa: E402
from experiments.human_shuffle.planner import plan  # noqa: E402
from experiments.human_shuffle.profile import load_profile  # noqa: E402
from experiments.human_shuffle.schedule import schedule, scheduling_options  # noqa: E402


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--n", type=int, required=True, help="deck size")
    ap.add_argument("--epsilon", type=str, required=True,
                    help="TV threshold, exact rational string like 1/1000")
    ap.add_argument("--profile", type=str, required=True,
                    help="path to a versioned profile JSON")
    ap.add_argument("--model", choices=("ideal", "randomized_counts"),
                    default="ideal")
    ap.add_argument("--output", choices=("json", "instructions"),
                    default="json")
    ap.add_argument("--r-max", type=int, default=24,
                    help="max GSR passes per pile per route in family search")
    ap.add_argument("--p-max", type=int, default=None,
                    help="cap on the pile-count search (default: adaptive)")
    ap.add_argument("--exact-max-n", type=int, default=5,
                    help="search every script up to this deck size (at most 7; 6 takes "
                         "seconds at 1/100 and minutes at 1/1000)")
    ap.add_argument("--all-pairs", action="store_true",
                    help="certify the routing family with the chain-free "
                         "(1-q)^t bound (empirical/DP support at calibration "
                         "scale; see routing.macro_tv_bound)")
    ap.add_argument("--riffle-fault", type=Fraction, default=Fraction(0),
                    help="probability that a riffle does nothing, like 1/20; it still "
                         "takes its time and is not noticed")
    ap.add_argument("--riffle-stay", type=Fraction, default=None,
                    help="clumpy riffles: probability that the next card comes from the same "
                         "packet as the last one (1/2 is a perfect riffle)")
    ap.add_argument("--unproved", action="store_true",
                    help="search for faster plans, whose bounds rest on Python and paper proofs instead "
                         "of Lean; needed for the options about the search and imperfect riffles")
    ap.add_argument("--lean-file", type=str, default=None,
                    help="also save the Lean file that proves the answer")
    scheduling_options(ap)
    args = ap.parse_args(argv)
    if args.players < 1 or args.handoff < 0:
        ap.error("need positive players and nonnegative handoff time")
    if args.players > 1 and args.output != "instructions":
        ap.error("use --output instructions for parallel timing")

    eps = Fraction(args.epsilon)
    if not (0 < eps <= 1):
        ap.error("--epsilon must be in (0, 1]")
    if args.unproved and args.lean_file:
        ap.error("--lean-file: there is no Lean proof with --unproved")
    if not args.unproved and (args.model != "ideal" or args.riffle_fault or args.riffle_stay is not None or args.all_pairs):
        ap.error("Lean has plans for perfect riffles without chance in the packets only; add --unproved for the rest")
    profile = load_profile(args.profile)
    result = plan(profile, args.n, eps, model=args.model,
                  r_max=args.r_max, p_max=args.p_max,
                  exact_max_n=args.exact_max_n, all_pairs=args.all_pairs,
                  fault=args.riffle_fault, stay=args.riffle_stay, proved=not args.unproved)
    known = result.incumbent_seconds is not None or result.lower_bound_seconds is not None
    execution = parallel = None
    if result.incumbent_seconds is not None:
        execution = interpret(profile, result.actions, args.n, model=args.model)
        if args.players > 1:
            parallel = schedule(execution, args.players, args.handoff)
    if known and not args.unproved:
        accepted, said = check(profile, result, keep=args.lean_file,
                               parallel=parallel, handoff=args.handoff)
        if not accepted:
            print(f"Lean did not accept this answer, so it is not printed.\n{said}", file=sys.stderr)
            return 3

    if args.output == "json":
        doc = result.to_json()
        doc["checked_by_lean"] = known and not args.unproved
        doc["instructions"] = execution and execution.plain_lines()
        doc["breakdown"] = execution and {k: str(v) for k, v in execution.breakdown(profile).items()}
        print(json.dumps(doc, indent=2))
    else:
        if args.players > 1:
            print("The bounds and factor below apply to one player. Shared timing follows the steps."
                  if parallel is not None else "The bounds below apply to one player.")
        if args.unproved:
            print("NOT PROVED IN LEAN: this answer rests on Python and paper proofs. Leave out --unproved for one that is.")
        elif known:
            print("Checked by Lean: " + ("the steps, the time, the distance from uniform and the lower bound below."
                                         if result.incumbent_seconds is not None else "the lower bound below. Lean has no plan for this."))
        else:
            print("Lean has neither a plan nor a lower bound for this. --unproved searches for a plan without proof.")
        print(f"status: {result.status}  (model={result.model}, "
              f"n={result.n}, eps={result.eps})")
        print(f"profile: {result.profile_name} [{result.provenance}]")
        if result.incumbent_seconds is None:
            print("no feasible plan found in the searched domain")
            if result.lower_bound_seconds is not None:
                print(f"lower bound: {result.lower_bound_seconds} s ({result.lower_bound_source})")
        else:
            print(f"cost: {result.incumbent_seconds} s "
                  f"(~{result.incumbent_seconds_float:.3f}s)")
            print("time by kind: " + ", ".join(f"{k} {float(v):g} s ({float(v / (execution.total_seconds or 1)):.0%})"
                                               for k, v in execution.breakdown(profile).items() if v))
            print(f"TV upper bound: {float(result.tv_upper):.9g} "
                  f"(exact rational, {len(str(result.tv_upper.denominator))}-digit "
                  f"denominator); threshold {eps}")
            if result.lower_bound_seconds is not None:
                print(f"lower bound: {result.lower_bound_seconds} s "
                      f"({result.lower_bound_source}); gap {result.gap}")
            if result.ratio is not None:
                whole, part = divmod(ceil(100 * result.ratio), 100)
                sign = "=" if (100 * result.ratio).denominator == 1 else "<"
                print(f"X {sign} {whole}.{part:02d} (U/L = {result.ratio}). No legal shuffle is more than X times faster.")
            print(f"the plan rests on: {result.backing['plan']}")
            print(f"the lower bound rests on: {result.backing['lower_bound']}")
            if result.model == "randomized_counts" and \
                    not profile.randomized_counts_enabled:
                print("WARNING: profile disables the randomized-count model")
            print("instructions:")
            for line in execution.plain_lines():
                print("  " + line)
            if parallel is not None:
                print(*parallel.instructions(checked=not args.unproved), sep="\n")
        for note in result.notes:
            if note:
                print(f"note: {note}")

    return {"OPTIMAL": 0, "BOUNDED": 1}.get(result.status, 2)


if __name__ == "__main__":
    sys.exit(main())
