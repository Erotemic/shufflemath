#!/usr/bin/env python3
"""Reproducible 99-card cost-optimization report (exact arithmetic).

Compares the certificates for the three-exchange + binary-riffle family over
the 50/49 split (N=99), plus the direct full-deck baseline:

  1. the original **43-riffle** certificate (collision sufficient bound):
     ``q3 + 1225/2^22 + 1176/2^21 < 1/1000`` (``terminalBudget 22 21``,
     `TerminalReset.terminal_22_21_anyDeck`, 3 exchanges + 43 riffles);
  2. the improved **32-riffle** certificate (exact product TV):
     ``q3 + product_tv(50,49,2^16,2^16) < 1/1000`` (``exactCertifiedBudget
     16 16``, `TerminalReset.terminal_16_16_anyDeck`, 3 exchanges + 32 riffles);
  3. the **direct 99-card baseline** (no exchanges, full-deck GSR): smallest
     ``r`` with ``local_tv(99, 2^r) < 1/1000`` (17 riffles).

The report also summarizes the feasible (r, s) splits under each budget and the
Pareto frontier (cost = 3 exchanges + (r + s) binary riffles).  This is
EXACT-COMPUTATION (stdlib-only, exact rationals) — NOT a Lean theorem.  The
TV scalars share the Eulerian-inversion arithmetic with the Lean certificates
and the q3 constant is pinned against ``Gate6FiniteGSR.q3`` with an equality
check below.

These are certificate comparisons across DIFFERENT protocols/models — the
collision bound is sufficient-not-exact, the exact product TV is the
model-specific certified bound for the two-pile product law, and the direct
baseline is the unbudgeted full-deck GSR reference.  No physical-minimum
claim is made.
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from literature_model_checks import fixed_exchange_tv, product_tv, single_tv  # noqa: E402

EPS = F(1, 1000)
N = 99
M = 50

# Lean-pinned constants, shared with the certificates.
Q3_LEAN = F(172379525755689183991816396516567920780192827919620440221147749,
            6691837923759692633601708022649918108038775216019298375918637677488)
COLL_LEFT, COLL_RIGHT = F(1225), F(1176)


_Q3_CACHE = None


def q3() -> F:
    """Exact three-exchange ideal TV constant (fixed k=25 exchanges)."""
    global _Q3_CACHE
    if _Q3_CACHE is None:
        _Q3_CACHE = fixed_exchange_tv(N, M, 25, 3)
    return _Q3_CACHE


def exact_budget(r: int, s: int) -> F:
    """q3 + exact product TV — the improved certificate's budget."""
    return q3() + product_tv(M, N - M, r, s)


def collision_budget(r: int, s: int) -> F:
    """q3 + 1225/2^r + 1176/2^s — the original certificate's budget."""
    return q3() + COLL_LEFT / F(2 ** r) + COLL_RIGHT / F(2 ** s)


def six_six_budget() -> F:
    """The 66-riffle random-cut certificate's budget: m/(4*2^16) + product_tv(50,49,2^17,2^17).

    Exact expression pinned against the Lean certificate
    (`CommanderBridge.randomCutSchedule_tv_lt_one_thousandth_unconditional`),
    matching the independent Python check in
    dev/inkling-hints/2026-12-01-recovery/check_recovery.py::check_scalar.
    """
    return F(99, 4 * 2 ** 16) + product_tv(M, N - M, 17, 17)


def direct_baseline(n: int = N, target: F = EPS):
    """Smallest r with local_tv(n, 2^r) < target."""
    r = 0
    while True:
        v = single_tv(n, r)
        if v < target:
            return r, v
        r += 1


def feasible(budget, rmax: int = 30, smax: int = 30):
    out = []
    for r in range(rmax + 1):
        for s in range(smax + 1):
            v = budget(r, s)
            if v < EPS:
                out.append((r, s, v))
    return out


def pareto(points):
    """Nondominated (cost, bound) points, sorted by cost, strictly decreasing bound."""
    out = []
    best = None
    for cost, bound in sorted(set(points)):
        if best is None or bound < best:
            out.append((cost, bound))
            best = bound
    return out


def fmt(p: F) -> str:
    return f"{float(p):.10g}"


def main() -> None:
    print("=" * 78)
    print("99-card cost-optimization report (exact arithmetic, no sampling)")
    print("=" * 78)
    print(f"Target TV: 1/1000   N=99, 50/49 split, k=25 exchanges")
    print("Exact-computation context: stdlib-only arithmetic; NOT a Lean theorem.")
    print("Orientation: forward stable-sort (inverse-rank) for the two-pile certificates;")
    print("single-pile full-deck GSR for the direct baseline.")
    print()

    # --- q3 constant, pinned against the Lean definition ---
    q3_value = q3()
    print("q3 (three-exchange ideal TV constant)")
    print(f"  exact:  {q3_value}")
    print(f"  ~ {fmt(q3_value)}")
    assert q3_value == Q3_LEAN, "q3 drifted from the Lean definition (Gate6FiniteGSR.q3)"
    print("  == Gate6FiniteGSR.q3 (verified)")
    print()

    # --- Certificate 1: original 43-riffle (collision sufficient bound) ---
    b43 = collision_budget(22, 21)
    print("Certificate 1 — original 43-riffle certificate (collision sufficient bound)")
    print(f"  bound:  q3 + 1225/2^22 + 1176/2^21 = {b43}")
    print(f"        = {fmt(b43)}  (< 1/1000: {b43 < EPS})")
    print("  protocol: 3 exchanges (k=25) + 22 left + 21 right binary riffles")
    print("  cost:     3 * c_exchange + (22 * c_left + 21 * c_right)")
    print("             (equal costs: 3 * c_exchange + 43 * c_riffle)")
    print("  Lean:     TerminalReset.terminal_22_21_anyDeck")
    print("           CostCertificate.terminalBudget_feasible_ge_43")
    print()

    # --- Certificate 2: improved 32-riffle (exact product TV) ---
    b32 = exact_budget(16, 16)
    print("Certificate 2 — improved 32-riffle certificate (exact product TV)")
    print(f"  bound:  q3 + product_tv(50,49,2^16,2^16)")
    print(f"        = {fmt(b32)}  (< 1/1000: {b32 < EPS})"
          f"   [exact scalar: productTVNum 50 49 (2^16) (2^16) / productTVDen 50 49 (2^16) (2^16)]")
    print("  protocol: 3 exchanges (k=25) + 16 left + 16 right binary riffles")
    print("  cost:     3 * c_exchange + (16 * c_left + 16 * c_right)")
    print("             (equal costs: 3 * c_exchange + 32 * c_riffle)")
    print("  Lean:     TerminalReset.terminal_16_16_anyDeck")
    print("           Optimizer.exactCertifiedBudget_16_16_lt"
          " + _feasible_ge_32/_at_32")
    print()

    # --- Certificate 3: direct baseline ---
    r_direct, v_direct = direct_baseline()
    print("Certificate 3 — direct 99-card baseline (no exchanges, full-deck GSR)")
    print(f"  bound:  local_tv(99, 2^{r_direct}) ~ {fmt(v_direct)}")
    print(f"  feasible at {r_direct} riffles: {v_direct < EPS}")
    print("  protocol: no exchanges; full-deck binary riffles only")
    print(f"  cost:     {r_direct} * c_riffle")
    print("  Lean:     DirectBaseline.directBaseline_99_17_certified +")
    print("           directBaseline_99_16_fails + directBaseline_execution_tv")
    print("           (any deterministic start) — plus the exact-TV evidence in")
    print("           check_new_math.py::test_optimizer")
    print()

    # --- feasible splits summary ---
    exact_feas = feasible(exact_budget)
    col_feas = feasible(collision_budget)
    min_exact = min(r + s for r, s, _ in exact_feas)
    min_exact_splits = [(r, s) for r, s, _ in exact_feas if r + s == min_exact]
    min_col = min(r + s for r, s, _ in col_feas)
    min_col_splits = [(r, s) for r, s, _ in col_feas if r + s == min_col]
    print("Feasible-set summary (r,s <= 30)")
    print(f"  exact-TV budget:      {len(exact_feas)} feasible splits;")
    print(f"    min total {min_exact} riffles at {min_exact_splits};"
          f" bound {fmt(exact_budget(*min_exact_splits[0]))}")
    print(f"  collision budget:     {len(col_feas)} feasible splits;")
    print(f"    min total {min_col} riffles at {min_col_splits};"
          f" bound {fmt(collision_budget(*min_col_splits[0]))}")
    print("  (the exact-TV bound saturates as the right alphabet grows past ~2^22:"
          " the exact-TV budget approaches q3, the ideal-reference constant)")
    print()

    # --- Certificate 4: 66-riffle random-size cut (the actual 66 witness) ---
    b66 = six_six_budget()
    print("Certificate 4 — 66-riffle random-size-cut certificate (actual 66 witness)")
    print("  bound:  99/(4*2^16) + product_tv(50,49,2^17,2^17)")
    print(f"        ~ {fmt(b66)}  (< 1/1000: {b66 < EPS})")
    print("  protocol: 16 left + 16 right + one sampled random-size cut"
          " + 17 left + 17 right binary riffles")
    print("  cost:     c_cut + 33 * (c_left + c_right)")
    print("  Lean:     CommanderBridge.randomCutSchedule_cost_and_tv"
          " (unconditional 66 witness)")
    print()

    # --- The four witnesses, five declared costs, scoped comparison ---
    print("Four witnesses — five declared operation costs")
    print("  c_ex:  one fixed-k exchange")
    print("  c_L / c_R:  one local binary riffle (left / right)")
    print("  c_cut: one sampled random-size block cut (incl. its sampler)")
    print("  c_full: one full-deck riffle")
    print()
    b43 = collision_budget(22, 21)
    b32 = exact_budget(16, 16)
    b17 = direct_baseline()[1]
    witnesses = [
        ("43 (3 exchanges + 22 left + 21 right)", "3*c_ex + 22*c_L + 21*c_R",
         "q3 + 1225/2^22 + 1176/2^21", b43),
        ("32 (3 exchanges + 16 left + 16 right)", "3*c_ex + 16*(c_L + c_R)",
         "q3 + product_tv(50,49,2^16,2^16)", b32),
        ("66 (random-cut: 16 + 16 + 17 + 17)", "c_cut + 33*(c_L + c_R)",
         "99/(4*2^16) + product_tv(50,49,2^17,2^17)", b66),
        ("17 (direct full-deck, no exchanges)", "17*c_full",
         "local_tv(99, 2^17)", b17),
    ]
    for label, cost, expr, bound in witnesses:
        print(f"  {label}")
        print(f"    cost:   {cost}")
        print(f"    bound:  {expr}  ~ {fmt(bound)}  (< 1/1000: {bound < EPS})")
    print()
    print("  Scoped comparison notes (no global optimality claim):")
    print("    - 43 has a smaller stated budget than 32 but cannot be dominated")
    print("      on BOTH cost and bound (they share the 3-exchange skeleton; the")
    print("      collision bound is sufficient-not-exact, the exact-TV bound is")
    print("      model-specific).")
    print("    - 66 is strictly cheaper than 32 iff 3*c_ex > c_cut + 17*(c_L+c_R)")
    print("      (elementary algebra over the declared costs).")
    print("    - 17 is the unbudgeted full-deck reference; it is NOT exchange-")
    print("      free of the same family: it has no cut and no exchanges.")
    print()

    # --- Pareto frontier ---
    print("Pareto frontier (equal costs; cost = 3 exchanges + (r + s) riffles)")
    for label, feas in (("exact-TV budget", exact_feas), ("collision budget", col_feas)):
        fe = pareto([(3 + r + s, v) for r, s, v in feas])
        print(f"  {label}:")
        shown = fe[:12]
        for cost, bound in shown:
            print(f"    cost {cost} units (3 exchanges + {cost - 3} riffles),"
                  f" bound {fmt(bound)}")
        if len(fe) > len(shown):
            print(f"    ... {len(fe) - len(shown)} further nondominated points,"
                  f" asymptoting to q3 + 0 = {fmt(q3())}")
    print()

    print("=" * 78)
    print("Caveats: certificate comparison across DIFFERENT protocols/models, not")
    print("a physical-minimum claim. The collision budget is a sufficient-not-exact")
    print("bound; the exact product TV is the model-specific certificate for the")
    print("two-pile product law; the direct baseline is the unbudgeted full-deck GSR")
    print("reference. Lean certificates (not this script) are the authoritative")
    print("theorem layer. q3 is pinned to Gate6FiniteGSR.q3 above.")
    print("=" * 78)


if __name__ == "__main__":
    main()
