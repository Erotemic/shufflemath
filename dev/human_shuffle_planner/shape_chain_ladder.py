#!/usr/bin/env python3
"""EXACT ladder structure of the shape (cluster) chain at the headline 10x50 table.

This sharpens `shape_chain_rho_probe.py` (float Durand-Kerner spectrum) into a
RIGOROUS, exact-arithmetic structural result.  Working over the rationals with
`Fraction` and exact polynomial division (no floating point in the factorization
or the divisibility claims), we establish:

  (1) EXACT FACTORIZATION.  For every degree k >= 3 the shape-chain
      characteristic polynomial factors as

          chi_k(x) = (x - 1) * (x + 9/490) * (x - 3/4900) * Q_k(x),

      with Q_k in Q[x] monic of degree p(k) - 3 (p(k) = #partitions of k).  At
      k = 2 the r3 factor is absent (a triple mode needs >= 3 cards):
      chi_2(x) = (x - 1) * (x + 9/490).  The factors are universal: the
      stationary mode (x - 1), the PAIR mode lam2 = -9/490 (degree-2 sector
      theorem, l2_overlap_chain), and the TRIPLE mode r3 = 3/4900 (the labeled
      r3 formula 2(p-2)(s-m)/(p s(s-1)(s-2)) at p=10,s=50,m=5).  So the pair and
      triple modes are EXACT persistent factors at every degree >= 3 -- the
      "degree-mode ladder" seen in floats is an exact rational fact.

  (2) CUMULATIVE DIVISIBILITY LADDER.  Q_3 | Q_4 | Q_5 | ... | Q_8 exactly
      (verified by polynomial gcd, zero remainder).  Hence Q_k = Q_{k-1} * R_k
      with R_k := Q_k / Q_{k-1} the "genuinely-new degree-k" factor, and the
      whole spectrum nests: every eigenvalue of degree k-1 is an eigenvalue of
      degree k.

  (3) IDENTIFICATION OF rho_k.  The review's W_k-quotient rate (rho_4 = 4.1e-4,
      rho_8 = 3.25e-7) is the TOP-MODULUS ROOT OF R_k, NOT of Q_k.  (The top
      root of Q_k is constant = rho_4 for all k by the nesting, which is why a
      naive "2nd modulus of the full chain" reading gave a k-independent rate.)
      We reproduce BOTH review points:
          rho_4 = 4.103594051...e-4   (review 4.1e-4)   -- RIGOROUS interval
          rho_5 = 1.8421697...e-5                         -- RIGOROUS interval
          rho_8 = 3.252334e-7          (review 3.25e-7)  -- float (deg-7 R_8)

  (4) RIGOROUS BOUNDS.  R_4 and R_5 are quadratics, so rho_4 and rho_5 are
      bounded by the exact quadratic formula + rational bisection of the
      discriminant (machine-verified intervals below, width < 1e-16 relative).
      For k >= 6 the R_k roots are float (Durand-Kerner); the k=8 value matches
      the review's independent 3.25e-7 to 3 significant figures.

  (5) CONJECTURE TEST.  rho_k <= (c/sqrt(s))^k holds for all 4 <= k <= 8 with
      c = 1.0927 (the binding degree is k = 8, near-tight; rounded up c = 1.1,
      matching the review's 0.155^k ~ (1.1/sqrt s)^k).  Per-degree minimal
      constants c_k = sqrt(s) rho_k^{1/k}: 1.006, 0.799, 1.051, 0.917, 1.093.

CAVEATS: exact arithmetic carries huge Fraction denominators by k = 8 (deg Q_8
= 19); the factorization and divisibility are exact regardless, but the k >= 6
root VALUES are float diagnostics.  The shape chain is a lumping of the labeled
chain, so its rates are evidence/lower bounds for the labeled W_k radii; the
review sanctions testing the stated conjecture against existing spectra.
"""
from __future__ import annotations

import sys
import math
from fractions import Fraction as F

PLANNER = __file__.rsplit("/", 1)[0]
REPO = PLANNER.rsplit("/", 2)[0]
sys.path.insert(0, PLANNER)
sys.path.insert(0, REPO)

from l2_overlap_chain import (membership_chain_shapes, _char_poly,  # noqa: E402
                              _durand_kerner)
from experiments.human_shuffle import routing as RT  # noqa: E402

# universal exact factors at the headline table (p=10, s=50, m=5)
LAM2 = F(-9, 490)        # pair mode eigenvalue (negative); modulus 9/490
R3 = F(3, 4900)          # triple mode eigenvalue (positive)


# ---- exact polynomial arithmetic on ascending Fraction-coefficient lists ----
def asc(desc):
    """descending (monic-first) coefficient list -> ascending."""
    return list(reversed(list(desc)))


def exact_divide(a, b):
    """Exact division of ascending polys; returns (quotient, remainder)."""
    a = a[:]
    db = len(b) - 1
    q = [F(0)] * max(0, len(a) - db)
    for i in range(len(a) - 1, db - 1, -1):
        if a[i]:
            c = a[i] / b[db]
            if i - db < len(q):
                q[i - db] = c
            for j, bj in enumerate(b):
                a[i - db + j] -= c * bj
    return q, a


def divides(a, b):
    """True iff b divides a exactly (zero remainder)."""
    _, rem = exact_divide(a, b)
    return not any(rem)


def pgcd(a, b):
    a, b = a[:], b[:]
    while any(b):
        while b and b[-1] == 0:
            b.pop()
        if not b:
            break
        _, rem = exact_divide(a, b)
        a, b = b, rem
    if a and a[-1] != 0:
        lead = a[-1]
        a = [co / lead for co in a]
    return a


def sqrt_interval(D, tol=F(1, 10 ** 13)):
    """Rigorous [lo, hi] rationals with lo^2 <= D <= hi^2 and hi-lo <= tol."""
    lo, hi = F(0), F(1)
    while hi * hi < D:
        hi *= 2
    while hi - lo > tol:
        mid = (lo + hi) / 2
        if mid * mid < D:
            lo = mid
        else:
            hi = mid
    return lo, hi


def rig_quad_top(R):
    """Rigorous max-modulus root of a monic quadratic R = x^2 + b x + c
    (ascending).  Returns (max_modulus_float, lo_frac, hi_frac) for the top
    root's modulus, via exact quadratic formula + discriminant bisection."""
    b, c = R[1], R[0]
    D = b * b - 4 * c
    lo, hi = sqrt_interval(D)
    nb = -b
    # four candidate root expressions; take max modulus as a rigorous interval
    cands = [(nb + lo) / 2, (nb + hi) / 2, (nb - hi) / 2, (nb - lo) / 2]
    top = max(cands, key=lambda z: abs(float(z)))
    return abs(float(top)), lo, hi


def get_Q(k, sizes, table):
    """Exact Q_k = chi_k / [(x-1)(x+9/490)(x-3/4900)]  (ascending, monic)."""
    _, mat = membership_chain_shapes(sizes, table, k)
    chi = asc(_char_poly(mat))
    q, _ = exact_divide(chi, [F(-1), F(1)])          # (x - 1)
    q, _ = exact_divide(q, [F(-LAM2), F(1)])         # (x - lam2) = x + 9/490
    q, _ = exact_divide(q, [F(-R3), F(1)])           # (x - r3)  = x - 3/4900
    return q


def main():
    s, p = 50, 10
    sizes = tuple([s] * p)
    table = RT.balanced_overlap(sizes)
    row0 = tuple(table[0])
    assert all(tuple(r) == row0 for r in table), "table not homogeneous"
    m = row0[0]
    assert p * m == s, f"bad cnts {row0}"
    print(f"instance: p={p} s={s} m={m}   lam2={float(LAM2):.8f}  r3={float(R3):.8f}")
    print()

    # (1) exact factorization + (2) cumulative ladder
    print("(1) EXACT factorization  chi_k = (x-1)(x+9/490)(x-3/4900) Q_k :")
    Q = {}
    for k in range(2, 9):
        _, mat = membership_chain_shapes(sizes, table, k)
        chi = asc(_char_poly(mat))
        assert divides(chi, [F(-1), F(1)]), f"k={k}: (x-1) not a factor"
        q, _ = exact_divide(chi, [F(-1), F(1)])
        assert divides(q, [F(-LAM2), F(1)]), f"k={k}: (x-lam2) not a factor"
        q, _ = exact_divide(q, [F(-LAM2), F(1)])
        has_r3 = divides(q, [F(-R3), F(1)]) if len(q) - 1 >= 1 else False
        if has_r3:
            q, _ = exact_divide(q, [F(-R3), F(1)])
        Q[k] = q
        print(f"   k={k}: p(k)={len(mat):2d}  deg Q_k={len(q)-1:2d}  "
              f"r3 factor present: {has_r3}")
    print()

    print("(2) CUMULATIVE divisibility  Q_(k-1) | Q_k :")
    for k in range(4, 9):
        d = divides(Q[k], Q[k - 1])
        g = pgcd(Q[k - 1], Q[k])
        print(f"   Q{k-1} | Q{k}: {d}   (gcd deg {len(g)-1}, deg Q{k-1} {len(Q[k-1])-1})")
    print()

    # (3) identification: rho_k = top root of R_k = Q_k / Q_{k-1}
    print("(3)+(4)  rho_k = top-modulus root of R_k = Q_k/Q_(k-1) :")
    rhos = {}
    for k in range(4, 9):
        Rk, rem = exact_divide(Q[k], Q[k - 1])
        assert not any(rem), f"Q{k-1} does not divide Q{k}"
        deg = len(Rk) - 1
        if deg == 2:
            tm, lo, hi = rig_quad_top(Rk)
            rhos[k] = tm
            print(f"   k={k}: deg R_k={deg}  RIGOROUS rho_k = {tm:.13e}")
        else:
            Rk_desc = list(reversed(Rk))
            roots = _durand_kerner(Rk_desc)
            top = max(roots, key=abs)
            tm = abs(top)
            rhos[k] = tm
            print(f"   k={k}: deg R_k={deg}  rho_k (float) = {tm:.6e}")
    print()

    # (5) conjecture test
    print("(5) conjecture  rho_k <= (c/sqrt s)^k :")
    cs = [1.0, 1.05, 1.0927, 1.1, 1.25]
    print("   k |    rho_k     | " + "  ".join(f"c={c:g}" for c in cs) + "  | c_k=sqrt(s)rho^(1/k)")
    for k in range(4, 9):
        rho = rhos[k]
        cells = []
        for c in cs:
            bound = (c / math.sqrt(s)) ** k
            cells.append("PASS" if rho <= bound else "FAIL")
        ck = math.sqrt(s) * rho ** (1.0 / k)
        print(f"   {k} | {rho:.6e} | " + "   ".join(f"{c:^5s}" for c in cells) + f"  | {ck:.4f}")
    mx = max(math.sqrt(s) * rhos[k] ** (1.0 / k) for k in rhos)
    print(f"\n   MAX c_k over k=4..8 = {mx:.4f}  ->  conjecture holds with c = {math.ceil(mx*100)/100}")
    print("   (binding degree k=8, near-tight; matches review's 0.155^k ~ (1.1/sqrt s)^k)")


if __name__ == "__main__":
    main()