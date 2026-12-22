#!/usr/bin/env python3
"""Sturm rate-dominance certification at (3,6) k=6 and (3,12) k=6.

Closes the recorded gap in /tmp/k6_leftover.log: the degree-32 leftover
after stripping the law factors (lam2^C(k,2), r3^C(k,3), lam2^2/2,
-lam2^2/(s-2)) was UNEXAMINED because rational-root enumeration hit a
2.3M-candidate set ("rate dominance NOT confirmed for the leftover").

Sturm's theorem counts DISTINCT REAL ROOTS in any interval exactly --
no enumeration.  Plan per instance:

  1. chi_nz = nonzero char poly of the labeled k-chain (rank trick),
     saved to /tmp/labeled_chi_k6_p3s{6,12}.py for later pinning.
  2. q = chi_nz / (x - 1)   (stationary factor, simple).
  3. Strip the law factors to their max multiplicities (reconciliation
     with the earlier probe: expect lam2^15, r3^20, half^30, neg^24,
     leftover deg 32 at (3,6)).
  4. sf = q / gcd(q, q')   (squarefree part; same distinct roots).
  5. Detailed balance pi_i M_ij == pi_j M_ji checked entrywise (exact):
     reversibility => M self-adjoint on l^2(pi) => ALL eigenvalues real.
  6. Sturm on sf: distinct real roots outside [-|lam2|, |lam2|] must be
     ZERO.  With (5), rate dominance for the FULL nonzero spectrum is
     certified -- leftover included.
  7. Cross-check: distinct real roots == deg(sf) <=> sf splits over R
     (realness established independently of (5)).

Result (2026-12-22): RATE_DOMINANCE_CERTIFIED = True at BOTH k=6
instances -- (3,6): rank 122, q deg 121, law factors {lam2:15, r3:20,
half:30, neg:24} stripped to maximal multiplicity, leftover deg 32
subsumed, sf deg 9, -c boundary root factored, Sturm outside=0, splits
over R, detailed balance exact (430920 nonzero pairs); (3,12): identical
structure (lam2=-2/33, r3=2/495, 531000 nonzero pairs).  Pinned by
tests/test_labeled_spectrum.py (TestSturmRateDominance, which re-runs
the polynomial part from the saved coefficients in
data/labeled_chi_k6_p3s{6,12}.py without recomputing the char polys).

Usage: python3 -I -u dev/human_shuffle_planner/sturm_rate_dom.py p3s6|p3s12
"""
import os
import sys
import time
from fractions import Fraction
from itertools import product
from math import comb

REPO = "/home/joncrall/code/shufflemath"
sys.path.insert(0, os.path.join(REPO, "dev", "human_shuffle_planner"))
sys.path.insert(0, REPO)

import l2_overlap_chain as L          # noqa: E402
import labeled_spectrum as LS         # noqa: E402
from experiments.human_shuffle import routing as RT  # noqa: E402

ONE = Fraction(1)
ZERO = Fraction(0)

INSTANCES = {
    "p3s6": ((6, 6, 6), 6),
    "p3s12": ((12, 12, 12), 6),
}


# ---------------- exact polynomial helpers (DESCENDING coefficients) -------

def p_eval(p, x):
    r = ZERO
    for c in p:
        r = r * x + c
    return r


def p_deriv(p):
    n = len(p) - 1
    if n < 1:
        return [ZERO]
    return [p[i] * (n - i) for i in range(n)]


def p_trim(p):
    q = list(p)
    while len(q) > 1 and q[0] == 0:
        q.pop(0)
    return q


def p_is_zero(p):
    return all(c == 0 for c in p)


def p_mod(a, b):
    """a mod b; requires b[0] != 0.  Trims trailing zeros."""
    _, r = L._divpoly_exact(a, b)
    return p_trim(r)


def p_gcd(a, b):
    a, b = p_trim(a), p_trim(b)
    while not p_is_zero(b):
        a, b = b, p_mod(a, b)
    return a


def p_div(a, b):
    q, r = L._divpoly_exact(a, b)
    assert p_is_zero(r), "exact division failed"
    return q


def sturm_seq(p):
    """[p, p', -rem(s_{i-1}, s_i), ...] until a zero remainder."""
    seq = [p_trim(p), p_trim(p_deriv(p))]
    while len(seq[-1]) > 1 or seq[-1][0] != 0:
        a, b = seq[-2], seq[-1]
        if p_is_zero(b):
            break
        r = p_mod(a, b)
        if p_is_zero(r):
            break
        seq.append([-c for c in r])
    return seq


def sign_variations(vals):
    v = 0
    prev = None
    for x in vals:
        if x > 0:
            s = 1
        elif x < 0:
            s = -1
        else:
            continue
        if prev is not None and s != prev:
            v += 1
        prev = s
    return v


def V_at(seq, x):
    return sign_variations([p_eval(p, x) for p in seq])


def V_plus_inf(seq):
    return sign_variations([p[0] for p in seq])


def V_minus_inf(seq):
    out = []
    for p in seq:
        s = p[0]
        if (len(p) - 1) % 2 == 1:
            s = -s
        out.append(s)
    return sign_variations(out)


# ---------------- detailed balance ------------------------------------------

def stationary(sizes, k):
    """pi(tau) = prod_v (s)_{n_v(tau)} / (ps)_k, lex state order."""
    p, s = len(sizes), sizes[0]
    N = p * s
    fallN = 1
    for t in range(k):
        fallN *= (N - t)
    pis = []
    for tau in product(range(p), repeat=k):
        counts = {}
        for v in tau:
            counts[v] = counts.get(v, 0) + 1
        num = 1
        for v in range(p):
            y = counts.get(v, 0)
            for t in range(y):
                num *= (s - t)
        pis.append(Fraction(num, fallN))
    return pis


def check_detailed_balance(sizes, table, k, pis):
    """Exact entrywise pi_i M_ij == pi_j M_ji; returns (ok, n_checked)."""
    M = L.labeled_k_chain(sizes, table, k)
    n = len(M)
    assert sum(pis) == 1, "stationary masses must sum to 1"
    for i in range(n):
        assert sum(M[i]) == 1, f"row {i} not stochastic"
    ok = True
    n_checked = 0
    for i in range(n):
        pi_i = pis[i]
        row = M[i]
        col_i = [M[j][i] for j in range(n)]
        for j in range(n):
            mij, mji = row[j], col_i[j]
            if mij == 0 and mji == 0:
                continue
            n_checked += 1
            if pi_i * mij != pis[j] * mji:
                ok = False
                print(f"  DB FAIL at ({i},{j}): {pi_i*mij} vs {pis[j]*mji}",
                      flush=True)
                return ok, n_checked
    return ok, n_checked


# ---------------- the certification ------------------------------------------

def strip_max(poly, root):
    """Divide out (x - root) while exact; returns (quotient, mult)."""
    mult = 0
    cur = poly
    while True:
        q, r = L._divpoly_exact(cur, [ONE, -root])
        if p_is_zero(r):
            cur = q
            mult += 1
        else:
            return cur, mult


def certify(name):
    sizes, k = INSTANCES[name]
    p, s = len(sizes), sizes[0]
    m = s // p
    table = RT.balanced_overlap(sizes)
    lam2 = -Fraction(m * (p - 1), s * (s - 1))
    c = abs(lam2)
    r3 = Fraction(2 * (p - 2) * (s - m), p * s * (s - 1) * (s - 2))
    half = lam2 ** 2 / 2
    neg = -lam2 ** 2 / (s - 2)
    print(f"=== {name}: sizes={sizes} k={k} m={m} lam2={lam2} "
          f"r3={r3} half={half} neg={neg}", flush=True)

    t0 = time.time()
    cp, rank = LS.labeled_chain_nonzero_charpoly(sizes, table, k)
    print(f"chi_nz: rank={rank} deg={len(cp)-1} ({time.time()-t0:.0f}s)",
          flush=True)
    out = f"/tmp/labeled_chi_k6_{name}.py"
    with open(out, "w") as f:
        f.write(f"# nonzero char poly (descending), sizes={sizes}, k={k}\n")
        f.write("# reload with: from fractions import Fraction\n")
        f.write(f"CHI = {cp!r}\nRANK = {rank}\n")
    print(f"saved {out}", flush=True)

    # q = chi_nz / (x - 1)
    q = p_div(cp, [ONE, -ONE])
    print(f"q = chi/(x-1): deg {len(q)-1}", flush=True)

    # law-factor split (reconciliation with /tmp/k6_leftover.log)
    ident = {}
    cur = q
    for nm, root in [("lam2", lam2), ("r3", r3), ("half", half), ("neg", neg)]:
        cur, mult = strip_max(cur, root)
        ident[nm] = mult
    print(f"law factors stripped: {ident}  leftover deg {len(cur)-1} "
          f"(expect C(k,2)={comb(k,2)}, C(k,3)={comb(k,3)})", flush=True)

    # squarefree part of q
    g = p_gcd(q, p_deriv(q))
    sf = p_div(q, g)
    print(f"deg sf = {len(sf)-1} (deg gcd = {len(g)-1})", flush=True)

    # detailed balance (exact)
    t0 = time.time()
    pis = stationary(sizes, k)
    db_ok, n_checked = check_detailed_balance(sizes, table, k, pis)
    print(f"detailed balance: {'OK' if db_ok else 'FAILED'} "
          f"({n_checked} nonzero pairs, {time.time()-t0:.0f}s)", flush=True)

    # Sturm on sf
    seq = sturm_seq(sf)
    bnd_hi = p_eval(sf, c) == 0
    bnd_lo = p_eval(sf, -c) == 0
    h = sf
    if bnd_hi:
        h = p_div(h, [ONE, -c])
    if bnd_lo:
        h = p_div(h, [ONE, c])
    seqh = sturm_seq(h)
    total_real = V_minus_inf(seqh) - V_plus_inf(seqh)
    inside = V_at(seqh, -c) - V_at(seqh, c)
    outside = total_real - inside
    distinct_real_sf = total_real + int(bnd_lo) + int(bnd_hi)
    split = (distinct_real_sf == len(sf) - 1)
    print(f"boundary roots: +c={bnd_hi} -c={bnd_lo} (c={c}={float(c):.6f})",
          flush=True)
    print(f"Sturm: distinct real roots total={total_real} "
          f"inside(-c,c)={inside} OUTSIDE={outside}", flush=True)
    print(f"split over R: {split} (distinct real {distinct_real_sf} vs "
          f"deg sf {len(sf)-1})", flush=True)

    certified = (outside == 0) and (db_ok or split)
    print(f"RATE_DOMINANCE_CERTIFIED({name}): {certified}", flush=True)
    if not certified:
        print(f"  WARNING: outside={outside} db_ok={db_ok} split={split}",
              flush=True)
    return certified


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "p3s6"
    ok = certify(which)
    print(f"{which.upper()}_EXIT={'0' if ok else '1'}")