#!/usr/bin/env python3
"""Rigorous certification of the shape-chain ladder rates rho_k.

For each k, R_k = Q_k / Q_{k-1} is the exact quotient polynomial persisted in
data/ (ascending (num, den) pairs; see shape_chain_int_ladder.py for how Q_k
are built: integer fraction-free Faddeev-LeVerrier on the shape matrix M_k,
then exact division by the universal factors (x-1)(x+9/490)(x-3/4900)).

rho_k is defined as the top-modulus root of R_k.  This driver certifies it
with EXACT RATIONAL ARITHMETIC only (no floats in any decision):

  1. rational root test + deflation (exact),
  2. lower bounds: trace bound |a_{d-1}|/d, Newton power-sum bound
     (|p_m|/d)^{1/m};  upper bound: dominant bound r (Rouche: r^d >
     sum_{j<d} |a_j| r^j  =>  all roots |x| < r),
  3. Sturm: exact real-root count in [-r, r] + bisection isolation of every
     real root to relative width 1e-12.  Per isolation interval (lo, hi],
     the contained root r satisfies |r| >= lb (lb = |hi| if hi <= 0, lo if
     lo >= 0, else 0) and |r| <= max(|lo|, |hi|).  Hence
        rho >= max over intervals of lb        (always valid),
        rho <= max over intervals of max(|lo|,|hi|)   (valid ONLY when the
              Sturm count equals the degree, i.e. ALL roots are real and
              isolated; otherwise keep the dominant bound),
  4. optional Rouche disk cross-check (--disk): float Durand-Kerner seeds
     snapped to complex rationals, each verified by an exact Taylor-shift
     dominance test.  This is non-vacuous: it CONFIRMS true roots and
     REFUTES bogus seeds (it rejected the float DK values of R_10/R_11,
     which rigorous Sturm isolation refutes by factors 2.3x and 357x).

It also re-verifies the ladder divisibility Q_{k-1} | Q_k from the persisted
data (exact division, zero remainder).

Evidence status (2026-12-21, headline 10x50 table): R_5..R_11 all have ALL
roots real; rho_5..rho_11 and c_k = sqrt(s) rho_k^{1/k} certified to 12+
significant digits.  Float Durand-Kerner is REFUTED at k=10 (float 2.58e-8
vs certified 1.107e-8) and k=11 (float 3.25e-7 vs certified 9.096e-10).

Usage:
    python3 dev/human_shuffle_planner/certify_r_ladder.py            # all k
    python3 dev/human_shuffle_planner/certify_r_ladder.py --kmax 8   # fast subset
    python3 dev/human_shuffle_planner/certify_r_ladder.py --disk     # + Rouche cross-check
"""
from __future__ import annotations

import argparse
import math
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rigorous_roots as rr  # noqa: E402

S = 50  # pile size at the headline table
LAM2 = F(-9, 490)
R3 = F(3, 4900)
DATA_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")


def load_poly_file(name):
    ns = {}
    with open(os.path.join(DATA_DIR, name)) as f:
        exec(f.read(), ns)
    out = {}
    for key in ns:
        if key[0] in "QR" and key[1:].isdigit():
            out[key] = [F(n, d) for n, d in ns[key]]
    return out


def exact_divide(a, b):
    """Ascending exact division; returns (q, rem)."""
    q, rem = rr.poly_divmod(a, b)
    return q, rem


def rational_roots_test(poly):
    """Exact rational root test for a monic polynomial.  Returns a list of
    (root, multiplicity); for a zero constant term, (0, first-nonzero-index)."""
    d = len(poly) - 1
    if poly[d] != 1:
        return []
    a0 = poly[0]
    if a0 == 0:
        m = 0
        while poly[m] == 0:
            m += 1
        return [(F(0), m)]
    num, den = abs(a0.numerator), a0.denominator
    divs = set()
    i = 1
    while i * i <= num:
        if num % i == 0:
            divs.add(F(i))
            divs.add(F(num // i))
        i += 1
    found = []
    work = poly[:]
    for r in sorted(divs):
        for sgn in (1, -1):
            cand = sgn * r
            q, rem = exact_divide(work, [F(-cand), F(1)])
            if not any(rem):
                found.append(cand)
                work = q
    return found


def certify_k(k, R, do_disk=False):
    print(f"\n===== R_{k} (deg {len(R) - 1}) =====")
    d = len(R) - 1
    assert R[d] == 1, f"R_{k} not monic"
    rats = rational_roots_test(R)
    print(f"  rational roots: {[(str(r), m) for r, m in rats] or 'none'}")
    tb = rr.trace_bound(R)
    psb = rr.powersum_bound(R)
    rb = rr.dominant_bound(R)
    print(f"  trace bound:    rho >= {float(tb):.6e}")
    print(f"  powersum bound: rho >= {float(psb):.6e}")
    print(f"  dominant bound:  rho <  {float(rb):.6e}")
    chain = rr.sturm_chain(R)
    n_real = rr.sturm_count(chain, -rb, rb)
    print(f"  Sturm: {n_real} real roots in [-r_hi, r_hi] (deg {d})")
    real_iv = rr.isolate_real_roots(R, rb)
    lo_real = F(0)
    hi_real = F(0)
    for lo, hi in real_iv:
        if hi <= 0:
            lb = -hi
        elif lo >= 0:
            lb = lo
        else:
            lb = F(0)
        ub = max(abs(lo), abs(hi))
        # lb <= rho for every interval (its root has |r| >= lb and |r| <= rho);
        # hi_real = max ub is a valid upper bound on rho iff ALL roots real.
        hi_real = max(hi_real, ub)
        if lb > lo_real:
            lo_real = lb
    if real_iv:
        print(f"  isolated {len(real_iv)} intervals; modulus-based "
              f"rho >= {float(lo_real):.10e}, rho <= {float(hi_real):.10e}")
    lo_rho = max(tb, psb, lo_real)
    hi_rho = rb
    if real_iv and n_real == d:
        hi_rho = min(rb, hi_real)
    if do_disk:
        from l2_overlap_chain import _durand_kerner
        seeds = sorted(_durand_kerner(list(reversed(R))), key=lambda z: -abs(z))
        print(f"  DK top-3 moduli (float seeds): {[f'{abs(z):.6e}' for z in seeds[:3]]}")
        scale = max(abs(z) for z in seeds) if seeds else F(1)
        n_conf = 0
        for frac in (F(1, 1000), F(1, 100), F(1, 10)):
            delta = scale * frac
            for z in seeds:
                ok, _info = rr.rouche_disk(R, rr.snap(z), delta)
                n_conf += ok
            print(f"  delta={float(delta):.2e}: {n_conf} disks confirmed")
            if n_conf >= d:
                break
    # Closed convention: lo_rho <= rho <= hi_rho is ALWAYS valid.  The
    # half-open refinement [lo, hi) holds when the max-modulus root's
    # isolation interval lies on the NEGATIVE side (then |r| in [|hi|,|lo|),
    # right-open); for a POSITIVE-side interval the truth is (lo, hi],
    # right-CLOSED.  Closed endpoints are chosen so the printed enclosure is
    # rigorous unconditionally (the rational-root test above shows the
    # max-modulus roots certified here are irrational, so half-open also
    # holds, but that is an extra argument the printout should not rely on).
    print(f"  CERTIFIED: rho_{k} in [{float(lo_rho):.14e}, {float(hi_rho):.14e}]")
    c_lo = math.sqrt(S) * float(lo_rho) ** (1.0 / k)
    c_hi = math.sqrt(S) * float(hi_rho) ** (1.0 / k)
    print(f"  c_{k} = sqrt(s) rho^(1/k) in [{c_lo:.6f}, {c_hi:.6f}]")
    return lo_rho, hi_rho


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--kmax", type=int, default=11)
    ap.add_argument("--disk", action="store_true",
                    help="add float-seed Rouche disk cross-check")
    args = ap.parse_args()

    # Auto-discover every persisted ladder polynomial file, so extending the
    # certified ladder to new k is a data-only change (drop in
    # data/ladder_polys_k*.py; no driver edit).  Keys (Q_k / R_k) are
    # distinct across files, so merge order does not matter.
    polys = {}
    for name in sorted(os.listdir(DATA_DIR)):
        if name.startswith("ladder_polys_") and name.endswith(".py"):
            polys.update(load_poly_file(name))

    # ladder consistency: Q_{k-1} | Q_k from persisted data
    for k in range(6, args.kmax + 1):
        if f"Q{k}" in polys and f"Q{k-1}" in polys:
            _, rem = exact_divide(polys[f"Q{k}"], polys[f"Q{k-1}"])
            status = "EXACT" if not any(rem) else "FAILS"
            print(f"ladder check: Q_{k-1} | Q_{k}: {status}")

    results = {}
    for k in sorted(kk for kk in polys if kk.startswith("R")
                    and kk[1:].isdigit() and int(kk[1:]) <= args.kmax):
        kk = int(k[1:])
        results[kk] = certify_k(kk, polys[k], do_disk=args.disk)

    print("\n===== SUMMARY (headline 10x50 table, s=50) =====")
    for k, (lo, hi) in sorted(results.items()):
        print(f"  rho_{k:<2d} in [{float(lo):.10e}, {float(hi):.10e}]   "
              f"c_{k:<2d} in [{math.sqrt(S)*float(lo)**(1.0/k):.6f}, "
              f"{math.sqrt(S)*float(hi)**(1.0/k):.6f}]")


if __name__ == "__main__":
    main()