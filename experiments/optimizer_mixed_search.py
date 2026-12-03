#!/usr/bin/env python3
"""Production mixed-k search/evaluator for the certified mixed-exchange family.

EXACT-COMPUTATION (stdlib-only, exact rationals) — NOT a Lean theorem.  This
script enumerates the production mixed-k domain

    protocol: an ORDERED sequence of exchange sizes (each k in --sizes, length
              0..--max-len) followed by `r` left and `s` right binary riffles,

and evaluates the model-specific certified budget for EVERY candidate in the
declared domain (default: k in {24, 25, 26}, 0..4 exchanges, terminal counts
16..23, giving the 7,744-candidate domain certified in Lean by
`MixedOptimizer.card_mixedDomain`).

The certified budget of a candidate is

    protocol_distance(N, m, seq)  +  product_tv(m, N - m, r, s)

i.e. the state-carrying exact reduced-chain TV against the hypergeometric
stationary law (the same quantity the Lean `MixedChain` kernel certifies)
plus the exact two-phase product-TV terminal certificate.  No reset between
exchanges: the chain state is carried through the ordered sizes.

EXACT-COMPUTATION (stdlib-only, exact rationals) — NOT a Lean theorem.  The
Lean modules `Shufflemath/FiniteDeck/MixedOptimizer.lean` (selection logic),
`Shufflemath/FiniteDeck/MixedChain.lean` (reduced-chain kernel),
`Shufflemath/FiniteDeck/Optimizer.lean` and `Shufflemath/FiniteDeck/TerminalReset.lean`
are the authoritative theorem layer; this script is the auditable enumeration.

Cost scenarios (at least two, chosen so they change the preferred candidate):

  unit    — cost = exchanges + riffles                    (equal-cost units)
  weighted — cost = 2*exchanges + sum(seq) + riffles      (exchanges + per-card
                                                          operations and riffles)

Each scenario is reported with its selected candidate, cost, bound and the
total feasible count.  The production pairing of scenarios report whether the
preferred candidate differs.

The `--small-example` mode (N=12, m=6, sizes 2..3, 0..2 exchanges, terminal
counts 2..3) is the non-Commander smoke example.
"""
from __future__ import annotations

import argparse
import sys
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from bernoulli_laplace import protocol_distance  # noqa: E402
from literature_model_checks import product_tv  # noqa: E402

EPS = F(1, 1000)

# Default production configuration (7,744-candidate domain).
DEFAULT_N = 99
DEFAULT_M = 50
DEFAULT_SIZES = (24, 25, 26)
DEFAULT_MAX_LEN = 4
DEFAULT_RLO = 16
DEFAULT_RHI = 23
DEFAULT_SLO = 16
DEFAULT_SHI = 23

# Non-Commander smoke example (small N, small terminal counts).
# With maxLen=4 and rectangle [12,17] this is genuinely feasible and
# changes the preferred candidate across cost scenarios.
SAMPLE_N = 12
SAMPLE_M = 6
SAMPLE_SIZES = (2, 3)
SAMPLE_MAX_LEN = 4
SAMPLE_RLO = 12
SAMPLE_RHI = 17
SAMPLE_SLO = 12
SAMPLE_SHI = 17


def ordered_sequences(sizes, max_len):
    """All ordered sequences of length 0..max_len over `sizes` (newest first)."""
    seqs = []
    for length in range(max_len + 1):
        for tup in product(sizes, repeat=length):
            seqs.append(tup)
    return seqs


def enumerate_domain(sizes, max_len, rlo, rhi, slo, shi):
    """Every (seq, r, s) candidate in the declared rectangle."""
    seqs = ordered_sequences(sizes, max_len)
    domain = []
    for seq in seqs:
        for r in range(rlo, rhi + 1):
            for s in range(slo, shi + 1):
                domain.append((seq, r, s))
    return domain


@lru_cache(maxsize=None)
def _chain_distance(N, m, seq):
    """The state-carrying reduced-chain TV for one ORDERED sequence."""
    return protocol_distance(N, m, list(seq))


def certified_budget(N, m, seq, r, s):
    """State-carrying reduced-chain TV + exact two-phase product TV."""
    return _chain_distance(N, m, tuple(seq)) + product_tv(m, N - m, r, s)


def cost_unit(seq, r, s):
    """Equal-cost unit: one for an exchange, one for a binary riffle."""
    return len(seq) + r + s


def cost_weighted(seq, r, s):
    """Weighted: exchanges cost 2, each exchanged card costs 1, riffles cost 1."""
    return 2 * len(seq) + sum(seq) + r + s


SCENARIOS = {
    "unit": cost_unit,
    "weighted": cost_weighted,
}


def evaluate(N, m, sizes, max_len, rlo, rhi, slo, shi, scenario_name="unit"):
    domain = enumerate_domain(sizes, max_len, rlo, rhi, slo, shi)
    cost_fn = SCENARIOS[scenario_name]
    rows = []
    for seq, r, s in domain:
        budget = certified_budget(N, m, seq, r, s)
        if budget >= EPS:
            continue
        rows.append({
            "seq": seq,
            "r": r,
            "s": s,
            "budget": budget,
            "cost": cost_fn(seq, r, s),
        })
    best = None
    for row in rows:
        key = (row["cost"], row["budget"])
        if best is None or key < (best["cost"], best["budget"]):
            best = row
    return rows, best


def fmt(p: F) -> str:
    return f"{float(p):.10g}"


def print_rows(rows, tag=""):
    feas = sorted(rows, key=lambda x: (x["cost"], x["budget"], x["seq"], x["r"], x["s"]))
    for row in feas[:5]:
        print(f"    seq={str(row['seq'])} r={row['r']} s={row['s']} "
              f"cost={row['cost']} budget={fmt(row['budget'])}")
    return feas


def run_example(name, N, m, sizes, max_len, rlo, rhi, slo, shi):
    print("=" * 78)
    print(f"{name}  —  N={N}, m={m}, sizes={sizes}, 0..{max_len} exchanges, "
          f"rectangle r,s in [{rlo},{rhi}]×[{slo},{shi}]")
    print("=" * 78)
    domain = enumerate_domain(sizes, max_len, rlo, rhi, slo, shi)
    seqs = ordered_sequences(sizes, max_len)
    rectangle = (rhi - rlo + 1) * (shi - slo + 1)
    print(f"enumerated candidates: {len(domain)}  (sequences {len(seqs)} × rectangle {rectangle})")
    for scenario_name in SCENARIOS:
        rows, best = evaluate(N, m, sizes, max_len, rlo, rhi, slo, shi, scenario_name)
        print()
        print(f"-- scenario: {scenario_name} --")
        print(f"  feasible: {len(rows)} candidates (budget < 1/1000)")
        if best is not None:
            print(f"  selected: seq={str(best['seq'])} r={best['r']} s={best['s']} "
                  f"cost={best['cost']} budget={fmt(best['budget'])}")
            print(f"  top candidates by (cost, budget):")
            print_rows(rows)
        else:
            print("  (no feasible candidates in the declared domain)")
    # Scenario-preference comparison
    print()
    print("-- scenario-preference comparison --")
    selected = {}
    for scenario_name in SCENARIOS:
        rows, best = evaluate(N, m, sizes, max_len, rlo, rhi, slo, shi, scenario_name)
        if best is not None:
            selected[scenario_name] = (best["seq"], best["r"], best["s"])
    if len(selected) >= 2:
        names = list(selected)
        a, b = names[0], names[1]
        same = selected[a] == selected[b]
        print(f"  unit-cost selection:     {selected.get('unit')}")
        print(f"  weighted-cost selection: {selected.get('weighted')}")
        print(f"  preferred candidate changes across scenarios: {not same}")
    else:
        print("  (fewer than two feasible scenarios)")


def main() -> None:
    parser = argparse.ArgumentParser(description="Production mixed-k search/evaluator")
    parser.add_argument("--small-example", action="store_true",
                        help="non-Commander smoke example (N=12, m=6)")
    parser.add_argument("--N", type=int, default=None)
    parser.add_argument("--m", type=int, default=None)
    parser.add_argument("--sizes", type=str, default=None,
                        help="comma-separated exchange sizes (default: 24,25,26)")
    parser.add_argument("--max-len", type=int, default=None)
    parser.add_argument("--rlo", type=int, default=None)
    parser.add_argument("--rhi", type=int, default=None)
    parser.add_argument("--slo", type=int, default=None)
    parser.add_argument("--shi", type=int, default=None)
    args = parser.parse_args()

    if args.small_example:
        run_example("NON-COMMANDER EXAMPLE (N=12, m=6)",
                    SAMPLE_N, SAMPLE_M, SAMPLE_SIZES, SAMPLE_MAX_LEN,
                    SAMPLE_RLO, SAMPLE_RHI, SAMPLE_SLO, SAMPLE_SHI)
        return

    N = args.N if args.N is not None else DEFAULT_N
    m = args.m if args.m is not None else DEFAULT_M
    sizes = tuple(int(x) for x in args.sizes.split(",")) if args.sizes else DEFAULT_SIZES
    max_len = args.max_len if args.max_len is not None else DEFAULT_MAX_LEN
    rlo = args.rlo if args.rlo is not None else DEFAULT_RLO
    rhi = args.rhi if args.rhi is not None else DEFAULT_RHI
    slo = args.slo if args.slo is not None else DEFAULT_SLO
    shi = args.shi if args.shi is not None else DEFAULT_SHI

    run_example("PRODUCTION DOMAIN", N, m, sizes, max_len, rlo, rhi, slo, shi)


if __name__ == "__main__":
    main()
