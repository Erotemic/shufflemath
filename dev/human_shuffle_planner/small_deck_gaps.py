"""How loose are L and U?  The true least time of small decks that do not fit in a hand.

    python small_deck_gaps.py 5,3,100 5,4,100       # N, cap, 1/eps; needs a C compiler

Prints the proven L, the true optimum over all scripts (small_decks.c), the time of the planner's
scalable plans, and the best script: r pile x passes, c pile cards, s(tack) pile, m(ove) pile.  Task E1 of the ledger.
"""
import sys
import time
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from experiments.human_shuffle import bounds as B  # noqa: E402
from experiments.human_shuffle.profile import load_profile  # noqa: E402
from experiments.human_shuffle.small_decks import search  # noqa: E402
from experiments.human_shuffle.two_sided import plan_two_sided  # noqa: E402


def least(profile, n, eps, start, most):
    """The optimum, raising the budget step by step; (None, last budget) if above ``most``."""
    below = start
    while below <= most:
        found = search(profile, n, eps, F(below), log2_table=26)
        if found is None:
            raise SystemExit("not supported: no compiler, or prices out of range")
        if found.cost is not None:
            return found, below
        below += 4
    return None, below - 4


def show(path):
    out = []
    for op, args in path:
        if op == "riffle" and out and out[-1][0] == ("riffle", args[0]):
            out[-1][1] += args[1]
        else:
            out.append([(op, *args) if op != "riffle" else (op, args[0]), args[1] if op == "riffle" else 0])
    return " ".join(f"r{k[1]}x{c}" if k[0] == "riffle" else {"swap": "m"}.get(k[0], k[0][0]) + "".join(map(str, k[1:])) for k, c in out)


def main(argv):
    base = load_profile(str(ROOT / "examples/profiles/reference_constant_time.json"))
    for case in argv:
        n, cap, inv = map(int, case.split(","))
        prof, eps, t = replace(base, max_riffle_cards=cap), F(1, inv), time.time()
        low = B.charged_cuts_time_lower_bound(prof, n, eps)[0]
        two = plan_two_sided(prof, n, eps, R_max=6)
        found, below = least(prof, n, eps, int(low) + 4, 120)
        what = f"{float(found.cost):g} | {show(found.path)}" if found else f">= {below} |"
        print(f"| {n} | {cap} | 1/{inv} | {float(low):g} | {float(two[0]) if two else '-'} | {what} | {time.time() - t:.0f} s",
              flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
