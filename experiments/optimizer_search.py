#!/usr/bin/env python3
"""F.3 executable search/evaluator for the bounded cost-optimization layer.

EXACT-COMPUTATION (stdlib-only, exact rationals) — NOT a Lean theorem.  This
script enumerates the bounded two-phase candidate family

    protocol: 3 fixed k=25 exchanges (source 50/49 split of N=99), then
              `r` left + `s` right binary riffles

and evaluates the model-specific certified budget for EVERY split (r, s) in
the bounded domain.  It is the "executable evaluator" half of the optimizer
layer (the Lean module `Optimizer.lean` certifies the same bound, family
feasibility and bounded family-optimality over the exact-TV sufficient
criterion — this script is the auditable enumeration, not the theorem).

Every candidate is labeled with the Lean certificate backing its bound:

  * exact product TV:  `TerminalReset.terminal_16_16_anyDeck` and
    `Optimizer.exactCertifiedBudget_16_16_lt` (+ `_feasible_ge_32`,
    `_at_32`, `_16_16_lt`) — the 32-riffle 16+16 certificate;
  * collision sufficient bound: `TerminalReset.terminal_22_21_anyDeck` /
    `CostCertificate.terminalBudget_feasible_ge_43` — the original 43-riffle
    certificate (sufficient, not exact).

Search/pruning/frontier per F.3 (points 5-6):

  * safe pruning for sufficient-bound feasibility — infeasible candidates
    are dropped before frontier merging (never used to claim actual-TV
    infeasibility; the prune uses the same exact budget that the Lean
    certificate certifies);
  * Pareto frontier over (cost, bound) with cost = 3 exchanges + (r + s) riffles;
  * selected candidate = minimum total cost, tie-break by tighter bound,
    with explicit proof tags.

No physical-minimum claim is made.  The Lean module, not this script, is the
authoritative theorem layer.  Constants are pinned against Gate6FiniteGSR.q3.
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from literature_model_checks import (  # noqa: E402
    fixed_exchange_tv, product_tv, single_tv,
)

EPS = F(1, 1000)
N = 99
M = 50
K = 25          # fixed k=25 exchanges (three exchanges)
EXCHANGES = 3
Q3_LEAN = F(172379525755689183991816396516567920780192827919620440221147749,
            6691837923759692633601708022649918108038775216019298375918637677488)
COLL_LEFT, COLL_RIGHT = F(1225), F(1176)
DEFAULT_TMAX = 45


_Q3 = None


def q3() -> F:
    """Exact three-exchange ideal TV constant (fixed k=25 exchanges)."""
    global _Q3
    if _Q3 is None:
        _Q3 = fixed_exchange_tv(N, M, K, EXCHANGES)
    return _Q3


def exact_budget(r: int, s: int) -> F:
    """q3 + exact product TV — the improved certificate's bound."""
    return q3() + product_tv(M, N - M, r, s)


def collision_budget(r: int, s: int) -> F:
    """q3 + 1225/2^r + 1176/2^s — the original certificate's sufficient bound."""
    return q3() + COLL_LEFT / F(2 ** r) + COLL_RIGHT / F(2 ** s)


def cost(r: int, s: int) -> int:
    """Equal-cost unit cost: 3 exchanges + (r + s) riffles."""
    return EXCHANGES + r + s


def exact_feasible(r: int, s: int) -> bool:
    return exact_budget(r, s) < EPS


def collision_feasible(r: int, s: int) -> bool:
    return collision_budget(r, s) < EPS


def direct_baseline(target: F = EPS):
    """Direct (no-exchange) full-deck baseline: smallest r with local_tv(99) < target."""
    r = 0
    while single_tv(N, r) >= target:
        r += 1
    return r, single_tv(N, r)


def evaluate_family(budget, tmax: int = DEFAULT_TMAX):
    """Enumerate the bounded candidate family and evaluate each exactly.

    Returns (feasible, total) — `total` is every evaluated split (r, s, bound,
    cost, feasible); `feasible` is `total` filtered to candidates whose bound
    beats the target.  Pure computation; no pruning of *feasible* candidates.
    """
    total = []
    for r in range(tmax + 1):
        for s in range(tmax + 1):
            if r + s > tmax:
                continue
            bound = budget(r, s)
            total.append((r, s, bound, cost(r, s), bound < EPS))
    feasible = [t for t in total if t[4]]
    return feasible, total


def pareto_frontier(points):
    """Nondominated (cost, bound) pairs — strictly improving bound per cost."""
    best = None
    out = []
    for c, b in sorted(set(points)):
        if best is None or b < best:
            out.append((c, b))
            best = b
    return out


def select_candidate(feasible):
    """Minimum total cost; tie-break by tighter bound (deterministic)."""
    if not feasible:
        return None
    min_cost = min(t[3] for t in feasible)
    best = None
    for r, s, b, c, ok in feasible:
        if c == min_cost and (best is None or b < best[2]):
            best = (r, s, b, c)
    return best


def fmt(p: F) -> str:
    return f"{float(p):.10g}"


def main() -> None:
    print("=" * 78)
    print("F.3 executable search/evaluator — bounded cost-optimization family")
    print("=" * 78)
    print(f"Target TV: 1/1000   N=99, 50/49 split, {EXCHANGES} fixed k={K} exchanges")
    print("Model labels:")
    print("  exact product TV        — model-specific certified bound (Pilawski/")
    print("                            two-pile product law); Lean: TerminalReset")
    print("                            terminal_16_16_anyDeck + Optimizer")
    print("                            exactCertifiedBudget_{16_16_lt,feasible_ge_32,")
    print("                            feasible_at_32}")
    print("  collision sufficient    — sufficient-not-exact bound; Lean: TerminalReset")
    print("  bound                     terminal_22_21_anyDeck + CostCertificate")
    print("                            terminalBudget_feasible_ge_43")
    print("  direct baseline         — unbudgeted full-deck GSR reference; exact-computation only")
    print("EXACT-COMPUTATION (stdlib-only, exact rationals) — NOT a Lean theorem.")
    print()

    # --- q3 pin ---
    q = q3()
    assert q == Q3_LEAN, "q3 drifted from Gate6FiniteGSR.q3"
    print("q3 (three-exchange ideal TV constant)")
    print(f"  exact: {q}")
    print(f"  ~ {fmt(q)}")
    print("  == Gate6FiniteGSR.q3 (verified)")
    print()

    # --- bounded family, evaluated exactly ---
    tmax = int(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_TMAX
    print(f"Searching the bounded family r+s <= {tmax}")
    for label, budget in (("exact-TV budget", exact_budget),
                          ("collision budget", collision_budget)):
        feas, total = evaluate_family(budget, tmax)
        print()
        print(f"-- {label} --")
        print(f"  evaluated:       {len(total)} candidates (r, s) with r+s <= {tmax}")
        print(f"  feasible:        {len(feas)} candidates (bound < 1/1000)")
        if feas:
            min_cost = min(t[3] for t in feas)
            min_splits = sorted((t[0], t[1]) for t in feas if t[3] == min_cost)
            print(f"  min total cost:  {min_cost} units (3 exchanges + {min_cost - EXCHANGES} riffles)")
            print(f"  attained at:     {min_splits}")
            sel = select_candidate(feas)
            print(f"  selected:        (r={sel[0]}, s={sel[1]}), cost {sel[3]} units,"
                  f" bound {fmt(sel[2])}")
            frontier = pareto_frontier([(t[3], t[2]) for t in feas])
            print(f"  Pareto frontier: {len(frontier)} nondominated points")
            for c, b in frontier:
                splits = sorted((t[0], t[1]) for t in feas if t[3] == c and t[2] == b)
                print(f"    cost {c} units, bound {fmt(b)}, splits {splits}")
        else:
            print("  (no feasible candidates in the bounded domain)")
    print()

    # --- direct baseline reference ---
    r_direct, v_direct = direct_baseline()
    print("Direct 99-card full-deck baseline (no exchanges)")
    print(f"  bound: local_tv(99, 2^{r_direct}) ~ {fmt(v_direct)} (< 1/1000: {v_direct < EPS})")
    print(f"  cost:  {r_direct} * c_riffle")
    print("  reference only; exact-computation (check_new_math.py::test_optimizer)")
    print()

    print("=" * 78)
    print("Caveats: certificate comparison across DIFFERENT protocols/models, not a")
    print("physical-minimum claim. Infeasible candidates are pruned by the same exact")
    print("budget the Lean certificates certify (sufficient-bound feasibility), never")
    print("as un-certified actual-TV claims. Lean certificates (not this script) are")
    print("the authoritative theorem layer. q3 is pinned to Gate6FiniteGSR.q3 above.")
    print("=" * 78)


if __name__ == "__main__":
    main()
