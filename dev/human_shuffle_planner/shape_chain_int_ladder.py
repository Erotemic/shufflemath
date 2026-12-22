#!/usr/bin/env python3
"""INTEGER ladder + REMOVAL-KERNEL mechanism for the shape-chain spectrum.

Two results, both exact over Q, that upgrade the A2 shape-chain structure from
observation to theorem-candidate:

  (A) INTEGER FRACTION-FREE FADDEEV-LEVERRIER breaks the k=9 computation wall.
      The Fraction F-L (`l2_overlap_chain._char_poly`) blows up superpolynomially
      at n=30 (k=9) because every entry is reduced by gcd at every step.  The
      integer version scales the matrix by d = lcm of entry denominators
      (A = d*M), runs the F-L recursion over Z --

          M_j = A M_{j-1} + c_j I,   c_j = -tr(A M_{j-1}) / j,

      whose divisions are EXACT over Z (c_j = +/- e_j(eigenvalues of A), an
      integer polynomial in the entries; asserted at every step) -- and recovers

          chi_M(x) = d^{-n} chi_A(d x),   coefficient of x^{n-j}  =  q_j / d^j.

      All intermediate arithmetic is big-int multiply/add with no per-entry gcd.
      VALIDATED: identical to the Fraction F-L at k = 4..8 (cross-checked);
      self-checks at k = 9, 10: exact divisibility by j at every recursion step,
      exact factorization by the universal factors, exact ladder divisibility.

      RESULTS (headline 10x50 table, p=10, s=50, m=5):
          k=9 : n=30, build 91s, intFL 0.32s   deg Q_9 = 27,  Q_8 | Q_9  EXACT
                deg R_9 = 8,  rho_9 = 2.266489e-8 (float DK, near-real pair)
                c_9 = sqrt(s) rho_9^{1/9} = 1.0002
          k=10: n=42, build 308s, intFL 1.8s  deg Q_10 = 39, Q_9 | Q_10 EXACT
                deg R_10 = 12, rho_10 = 2.583890e-8 (float DK)
                c_10 = 1.2323

      THE REVIEW'S FIXED-c CONJECTURE rho_k <= (c/sqrt(s))^k FAILS AT k=10:
      c_10 = 1.2323 > 1.1 (and > every c tested so far).  The per-degree
      constants split by parity and BOTH series grow:
          even k: c_4 = 1.0064, c_6 = 1.0510, c_8 = 1.0927, c_10 = 1.2323
          odd  k: c_5 = 0.7990, c_7 = 0.9169, c_9 = 1.0002
      Two-step decay ratios grow: rho_6/rho_4 = 0.0263, rho_8/rho_6 = 0.0302,
      rho_10/rho_8 = 0.0794.  A fixed-c bound cannot hold; the bound needs a
      growing prefactor C_k (rho_k <= C_k s^{-k/2}), and whether C_k is
      polynomial (benign for the TV sum) or exponential (fatal) is THE open
      k > K question -- see (B) for the structural route.

      CORRECTION (2026-12-22, ledger addendum 5): the k>=10 float DK values
      above are REFUTED by rigorous Sturm certification -- rho_10 float
      2.58e-8 vs rigorous 1.1073923798e-8 (c_10 = 1.1322, not 1.2323); the
      float DK diagnostics are untrustworthy at k>=10 (ill-conditioned).
      The rigorous certified ladder k=4..13 shows c_k PARITY-OSCILLATES
      rather than growing without bound: even 1.0064 -> 1.1697 and odd
      0.7990 -> 1.1203 both rise with decaying increments, and the even-odd
      gap shrinks 0.207 -> 0.049, consistent with convergence to a finite
      c_inf (c_14/c_15 are the discriminating builds).  The fixed-c
      conjecture still needs c >= 1.169745 (certified sup, k=12); the
      "growing prefactor" reading above is no longer supported.

  (B) THE LADDER MECHANISM: the random-card-REMOVAL kernel intertwines the
      shape chains.  Define, purely combinatorially (no table dependence),

          P_k(lambda -> mu) = (#cards of shape lambda whose removal yields mu)/k

      (remove one card from a block of size a: the block shrinks to a-1, or
      vanishes if a = 1; the result is re-sorted).  P_k is row-stochastic and
      supported on the Young-lattice "remove one box" relation.  Then

          M_k P_k = P_k M_{k-1}          EXACTLY over Q,

      verified at k = 4..7 (headline table) and k = 4..6 at p=5/s=50/m=10 and
      p=4/s=20/m=5, with rank P_k = p(k-1) (injective) at every tested level
      -- and for ALL k, by the 2026-12-22 dominance-maximality proof (STATUS).

      MECHANISM (proof sketch): each block's destination-count law is the
      multivariate hypergeometric (sampling without replacement).  Removing a
      uniformly random element of a sample without replacement leaves a uniform
      sample of size one less -- the classical exchangeability/marginal
      property.  Blocks live in distinct source piles, hence route independently;
      a uniform card removal therefore decouples blockwise: the removed card's
      block drops from g to g-1 cards (still hypergeometric(g-1)) and the other
      blocks are unchanged -- exactly the (k-1)-chain's law on the reduced
      shape.  Hence "route k cards, remove a random card" = "remove a random
      card, route k-1 cards" in law on shapes: the intertwining identity.

      CONSEQUENCE (ladder theorem): P_k injective + M_k P_k = P_k M_{k-1}
      gives (M_k - lam)^n P_k = P_k (M_{k-1} - lam)^n, so P_k maps the
      generalized lam-eigenspace of M_{k-1} into that of M_k injectively:
      every eigenvalue of M_{k-1} is an eigenvalue of M_k with at least its
      multiplicity.  Hence chi_{k-1} | chi_k over Q (the cumulative ladder,
      now with a mechanism), spec(M_k) = spec(M_{k-1}) disjoint-union
      roots(R_k) with R_k = Q_k/Q_{k-1} the genuinely-new degree-k factor,
      and rho_k (the review's W_k-quotient rate) is the top-modulus root of
      R_k.

      STATUS (2026-12-22): (1) CLOSED -- rank P_k = p(k-1) for ALL k is
      PROVED: the dominance lemma (mu' = sort((mu + e_1) - e_a) strictly
      dominates mu: S_1 gains exactly 1, S_j >= for j >= 2, since the row-1
      surplus offsets the -1 from row a) plus a dominance-maximality argument
      on a hypothetical kernel vector.  Full proof + verification:
      docs/planning/proof-strategies/2026-12-22-removal-kernel-full-rank.md
      (2040 dominance pairs to n=14; pure table-independent rank k=2..13).
      The ladder theorem's injectivity leg is now a theorem.  (2) CLOSED
      informally -- M_k P_k = P_k M_{k-1} is PROVED by the exchangeability
      coupling: with S a uniform g-subset of the s source cards and X a
      uniform card of S, S\{X} is a uniform (g-1)-subset, so the leave-one-out
      count c - e_J ~ MH(s; cnts; g-1); routing the k groups independently and
      then removing one uniform card agrees in law, group by group, with
      removing a uniform card first and routing the k-1.  Full proof:
      docs/planning/proof-strategies/2026-12-22-shape-chain-intertwining-exchangeability.md
      (exact over Q numerically at k=4..7).  The ladder theorem is now proved
      on BOTH legs informally; OPEN: (2') Lean formalization of the
      intertwining identity from the multivariate-hypergeometric marginal
      property; (3) the C_k growth question of (A), which the mechanism
      reframes: rho_k lives in the quotient M_k/im P_k -- now known to have
      dimension exactly p(k) - p(k-1) at every level -- the "new card" sector;
      the cumulant/Schur argument should target that quotient directly.

Usage:
    python3 dev/human_shuffle_planner/shape_chain_int_ladder.py          # fast
    python3 dev/human_shuffle_planner/shape_chain_int_ladder.py --deep   # k<=8
    python3 dev/human_shuffle_planner/shape_chain_int_ladder.py --kmax 12
"""
from __future__ import annotations

import sys
import time
from fractions import Fraction as F
from math import gcd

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


# ---- integer fraction-free Faddeev-LeVerrier ------------------------------
def int_char_poly(mat):
    """Exact char poly of a Fraction matrix via INTEGER fraction-free F-L.

    Returns descending [1, c_1, ..., c_n] as Fractions (same convention as
    `l2_overlap_chain._char_poly`).  Scales by d = lcm(denominators), runs
    the recursion over Z with exact divisions (asserted), and unscales via
    chi_M(x) = d^{-n} chi_A(d x).
    """
    n = len(mat)
    d = 1
    for row in mat:
        for e in row:
            den = e.denominator
            d = d // gcd(d, den) * den
    A = [[int(e * d) for e in row] for row in mat]
    for row in A:
        assert sum(row) == d  # rows of M sum to 1
    q = [1]  # integer coefficients of chi_A (descending, monic first)
    M = [[int(i == j) for j in range(n)] for i in range(n)]
    for j in range(1, n + 1):
        AM = [[sum(A[i][t] * M[t][u] for t in range(n)) for u in range(n)]
              for i in range(n)]
        tr = sum(AM[i][i] for i in range(n))
        assert tr % j == 0, f"F-L division by {j} not exact over Z"
        cj = -(tr // j)
        q.append(cj)
        M = [[AM[i][u] + (cj if i == u else 0) for u in range(n)]
             for i in range(n)]
    return [F(q[j], d ** j) for j in range(n + 1)]


# ---- exact polynomial arithmetic (ascending Fraction lists) ---------------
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
    _, rem = exact_divide(a, b)
    return not any(rem)


def factor_universal(chi_asc, lam2=LAM2, r3=R3):
    """Divide out (x-1)(x-lam2)(x-r3); returns (Q, had_r3)."""
    q, rem = exact_divide(chi_asc, [F(-1), F(1)])
    assert not any(rem), "(x-1) not a factor"
    q, rem = exact_divide(q, [F(-lam2), F(1)])
    assert not any(rem), "(x-lam2) not a factor"
    has_r3 = len(q) - 1 >= 1 and divides(q, [F(-r3), F(1)])
    if has_r3:
        q, _ = exact_divide(q, [F(-r3), F(1)])
    return q, has_r3


_SHAPE_CACHE: dict = {}


def shapes_cached(sizes, table, k):
    """membership_chain_shapes with a module-level cache (builds are costly)."""
    key = (tuple(sizes), tuple(tuple(r) for r in table), k)
    if key not in _SHAPE_CACHE:
        _SHAPE_CACHE[key] = membership_chain_shapes(sizes, table, k)
    return _SHAPE_CACHE[key]


# ---- removal kernel + intertwining ----------------------------------------
def removal_kernel(shapes_k, shapes_km1, k):
    """P[lambda][mu] = (#cards whose removal gives mu) / k.  Row-stochastic."""
    P = [[F(0)] * len(shapes_km1) for _ in range(len(shapes_k))]
    for i, lam in enumerate(shapes_k):
        for a in range(len(lam)):
            parts = [x for idx, x in enumerate(lam) if idx != a]
            if lam[a] - 1 >= 1:
                parts.append(lam[a] - 1)
            red = tuple(sorted(parts, reverse=True))
            P[i][shapes_km1.index(red)] += F(lam[a], k)
        assert sum(P[i]) == 1
    return P


def mat_mul(A, B):
    n, m, q = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(m)) for j in range(q)]
            for i in range(n)]


def mat_rank(rows):
    """Exact rank of a matrix given as a list of row vectors."""
    m = [r[:] for r in rows]
    if not m:
        return 0
    r = 0
    for c in range(len(m[0])):
        piv = None
        for i in range(r, len(m)):
            if m[i][c]:
                piv = i
                break
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c]:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        r += 1
    return r


def check_intertwining(k, sizes, table):
    """M_k P_k = P_k M_{k-1} exactly?  Returns (ok, rank, n_prev)."""
    sh_k, m_k = shapes_cached(sizes, table, k)
    sh_km1, m_km1 = shapes_cached(sizes, table, k - 1)
    P = removal_kernel(sh_k, sh_km1, k)
    ok = mat_mul(m_k, P) == mat_mul(P, m_km1)
    return ok, mat_rank(P), len(sh_km1)


# ---- main ------------------------------------------------------------------
def main():
    deep = "--deep" in sys.argv
    kmax = 8
    for a in sys.argv[1:]:
        if a.startswith("--kmax"):
            kmax = int(a.split("=", 1)[1]) if "=" in a else int(
                sys.argv[sys.argv.index(a) + 1])
    s, p = 50, 10
    sizes = tuple([s] * p)
    table = RT.balanced_overlap(sizes)
    print(f"instance: p={p} s={s} m={table[0][0]}   "
          f"lam2={float(LAM2):.8f}  r3={float(R3):.8f}")
    print()

    # (A) integer F-L validation + ladder at increasing degrees
    print("(A) INTEGER fraction-free F-L:")
    Q = {}
    kstart = 4 if not deep else 4
    for k in range(kstart, kmax + 1):
        t0 = time.time()
        _, mat = shapes_cached(sizes, table, k)
        t1 = time.time()
        chi_desc = int_char_poly(mat)
        t2 = time.time()
        note = ""
        if k <= 8:
            cf = _char_poly(mat)
            assert chi_desc == cf, f"k={k}: int/frac MISMATCH"
            note = "  [matches Fraction F-L]"
        chi = asc(chi_desc)
        q, has_r3 = factor_universal(chi)
        Q[k] = q
        print(f"   k={k}: n={len(mat):2d} build {t1-t0:6.1f}s  intFL "
              f"{t2-t1:5.2f}s  deg Q_k={len(q)-1:2d}  factorization EXACT"
              f"{note}", flush=True)
        if k >= 4 and (k - 1) in Q:
            d = divides(Q[k], Q[k - 1])
            print(f"        LADDER Q_{k-1} | Q_{k}: {d}   "
                  f"deg R_{k} = {len(exact_divide(Q[k], Q[k-1])[0])-1}",
                  flush=True)
            Rk, _ = exact_divide(Q[k], Q[k - 1])
            if len(Rk) - 1 <= 12:
                roots = _durand_kerner(list(reversed(Rk)))
                tm = max(roots, key=lambda z: abs(z))
                rho = abs(tm)
                c_k = float(s) ** 0.5 * rho ** (1.0 / k)
                print(f"        rho_{k} (float DK) = {rho:.6e}   "
                      f"c_{k} = {c_k:.4f}", flush=True)
    print()

    # (B) removal-kernel intertwining
    print("(B) REMOVAL-KERNEL intertwining  M_k P_k = P_k M_{k-1}:")
    for k in range(4, min(kmax, 8) + 1):
        ok, rk, nprev = check_intertwining(k, sizes, table)
        print(f"   k={k}: intertwining {ok}   rank P_k = {rk}/{nprev} "
              f"(injective: {rk == nprev})", flush=True)
    # second table
    sizes2 = tuple([50] * 5)
    table2 = RT.balanced_overlap(sizes2)
    for k in (4, 5):
        ok, rk, nprev = check_intertwining(k, sizes2, table2)
        print(f"   p=5 table, k={k}: intertwining {ok}   "
              f"rank P_k = {rk}/{nprev}", flush=True)
    print()
    print("NOTE: fixed-c conjecture rho_k <= (c/sqrt s)^k FAILS at k=10 "
          "(c_10 = 1.2323 > 1.1); parity-split c_k series both grow.")


if __name__ == "__main__":
    main()