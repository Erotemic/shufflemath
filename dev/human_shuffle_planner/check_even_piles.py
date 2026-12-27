#!/usr/bin/env python3
"""Check and physically replay both printed no-filler rules for every size from 101 to 1000."""
import argparse
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from math import ceil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT)]

from experiments.human_shuffle.even_piles import simple_rule  # noqa: E402
from experiments.human_shuffle.profile import load_profile  # noqa: E402

PROFILE = load_profile(ROOT / "examples/profiles/reference_constant_time.json")


def check(n):
    results = []
    for denom in (3, 10):
        plan = simple_rule(n, F(1, denom))
        run = plan.play(PROFILE)
        peak = max(len(s.layout_after) for s in run.steps)
        if (run.n != n or peak > 2 * len(plan.sizes)
                or len(run.stochastic_indices) != len(plan.sizes) * (plan.deals + 1)):
            raise ArithmeticError(f"incorrect physical script at {n} cards")
        results.append((plan.deals, denom, plan.tv_upper, n))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    worst = {}
    count = 0
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for results in pool.map(check, range(1000, 100, -1)):
            for deals, denom, tv, n in results:
                key = deals, denom
                worst[key] = max(worst.get(key, (F(0), 0)), (tv, n))
                count += 1
    print(f"Paper proof and exact Python. Checked {count} full-deck scripts, cap 50.")
    for (deals, denom), (tv, n) in sorted(worst.items()):
        print(f"{deals} deals, 1/{denom}, largest bound at {n} cards, TV <= {ceil(10**6 * tv) / 10**6:.6f}")


if __name__ == "__main__":
    main()
