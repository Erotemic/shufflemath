"""Double-coset / coset-intersection spectrum probe (2026-12-17).

Candidate theorem (operator direction 1, spectral-probe next step 1):
the spectrum of the ideal alternating-projection operator

    K = P_A P_B P_A          (P_A, P_B: within-pile uniform averaging
                              projections for pile partitions A and
                              B = T(A), T the fixed-table route)

is computed by the NORMALIZED COSET INTERSECTION MATRIX

    M[a][b] = |x_a H_A cap y_b H_B| / sqrt(|H_A| |H_B|)

indexed by the right cosets of H_A and H_B -- for pile partitions, the
card-to-pile membership patterns (Diaconis-Simper: double cosets of Young
subgroups are contingency tables).  The entries are computable WITHOUT
enumerating S_N:

    M[a][b] = prod_{I,J} d_{IJ}!    if n_{IJ} = d_{IJ} for all cells
              0                     otherwise,

where d_{IJ} = |A_I cap B_J| (the route-table overlap matrix) and
n_{IJ} = #{cards with A-label I and B-label J} (read off the two coset
patterns).  Claims to verify at N=5 sizes (2,3):

  (1) brute-force eig(P_A P_B P_A) = {sigma_i(M)^2} + zeros;
  (2) the combinatorial entry formula vs direct deck enumeration;
  (3) dim(V_A cap V_B) = #right cosets of <H_A, H_B> = multiplicity of
      eigenvalue 1 of K (mixing route => 1, the constants);
  (4) the alternating-projection law ||(P_B P_A)^t - P_U||_2 = c^(2t-1)
      with c = sigma_2(M), the Friedrichs cosine.

Also an N=4 (2,2) cross-check against the spectral probe's measured
values (eig = {1, 1/4, 1/4, 0} for the interleaved dense table).

Finally, ``coset_c_sweep`` runs the entry formula over EVERY route table of
a given size (no deck enumeration) and reports the Friedrichs cosine c and
the mixing dimension dim(V_A cap V_B) = #singular values of M equal to 1:
a route is mixing iff dim = 1 (then c < 1); a non-mixing route
(<H_A,H_B> a proper subgroup) has dim > 1 and c = 1 exactly.

Run: python3 dev/human_shuffle_planner/double_coset_probe.py
"""
import math
import sys
from fractions import Fraction as F
from itertools import combinations, permutations, product

REPO = "/home/joncrall/code/shufflemath"
sys.path.insert(0, REPO + "/dev/human_shuffle_planner")
sys.path.insert(0, REPO)
from spectral_probe import (build_P, group_of_blocks, gram_norm,  # noqa: E402
                            jacobi_eig, mat_mul, route_perm, spans_of)


# ---------------------------------------------------------------- patterns
def pattern_list(n, sizes):
    """All card-to-pile membership patterns (which cards go to which pile).
    Right cosets of the Young subgroup prod_i S_{s_i} correspond to these;
    the coset of deck x is determined by the per-block card multisets."""
    out = []

    def rec(remaining, k, acc):
        if k == len(sizes) - 1:
            out.append(tuple(acc) + (tuple(sorted(remaining)),))
            return
        for sub in combinations(sorted(remaining), sizes[k]):
            rec([c for c in remaining if c not in sub], k + 1,
                acc + (tuple(sub),))

    rec(tuple(range(n)), 0, ())
    return out


def deck_pattern(deck, blocks):
    """Per-block card multisets of a deck (its coset invariant)."""
    return tuple(tuple(sorted(deck[i] for i in b)) for b in blocks)


def generate_group(gens, n):
    """BFS closure of a generating set of permutations of range(n)."""
    elems = {tuple(range(n))}
    frontier = list(elems)
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                comp = tuple(g[h[i]] for i in range(n))
                if comp not in elems:
                    elems.add(comp)
                    new.append(comp)
        frontier = new
    return sorted(elems)


# ---------------------------------------------------------------- probe
def probe(n, sizes, table, t_max=3):
    p = len(sizes)
    nfact = math.factorial(n)
    spans = spans_of(sizes)                      # position tuples of A
    T = route_perm(n, sizes, table)             # T[old] = new
    B = tuple(tuple(T[pos] for pos in b) for b in spans)   # B = T(A)
    hA = 1
    for s in sizes:
        hA *= math.factorial(s)   # |H_A| = |H_B| (route preserves sizes)

    P_A = build_P(n, spans)
    P_B = build_P(n, B)
    K = mat_mul(mat_mul(P_A, P_B), P_A)
    evK = sorted(jacobi_eig(K), reverse=True)

    # coset spaces via membership patterns
    pats = pattern_list(n, sizes)
    idx = {pat: i for i, pat in enumerate(pats)}
    m = len(pats)
    M = [[0] * m for _ in range(m)]
    for x in permutations(range(n)):
        M[idx[deck_pattern(x, spans)]][idx[deck_pattern(x, B)]] += 1

    # normalized intersection matrix and its singular values
    Mnorm = [[F(M[a][b], hA) for b in range(m)] for a in range(m)]
    MtM = [[sum(Mnorm[a][i] * Mnorm[a][j] for a in range(m))
            for j in range(m)] for i in range(m)]
    sig = sorted((math.sqrt(max(0.0, float(x))) for x in jacobi_eig(MtM)),
                 reverse=True)

    # (2) combinatorial entry formula: prod d_{IJ}! when n_{IJ} = d_{IJ}
    d = [[len(set(spans[I]) & set(B[J])) for J in range(p)] for I in range(p)]
    ok_formula = True
    for ia, pa in enumerate(pats):
        labA = [0] * n
        for I, pile in enumerate(pa):
            for c in pile:
                labA[c] = I
        for ib, pb in enumerate(pats):
            labB = [0] * n
            for J, pile in enumerate(pb):
                for c in pile:
                    labB[c] = J
            nij = [[0] * p for _ in range(p)]
            for c in range(n):
                nij[labA[c]][labB[c]] += 1
            val = 0   # incompatible pattern pairs (nij != d) admit no deck
            if all(nij[I][J] == d[I][J] for I in range(p) for J in range(p)):
                val = 1
                for I in range(p):
                    for J in range(p):
                        val *= math.factorial(d[I][J])
            ok_formula &= (val == M[ia][ib])

    # (3) dim(V_A cap V_B) = #right cosets of <H_A, H_B>
    G = generate_group(list(group_of_blocks(n, spans))
                       + list(group_of_blocks(n, B)), n)
    dim_inter = nfact // len(G)
    mult1 = sum(1 for e in evK if e > 1 - 1e-7)

    # (4) alternating-projection law with c = sigma_2(M)
    c = sig[1] if len(sig) > 1 else 0.0
    Q = mat_mul(P_B, P_A)
    P_U = [[F(1, nfact)] * nfact for _ in range(nfact)]
    laws = []
    Qt = [[F(0)] * nfact for _ in range(nfact)]
    for i in range(nfact):
        Qt[i][i] = F(1)
    for t in range(1, t_max + 1):
        Qt = mat_mul(Qt, Q)
        D = [[Qt[i][j] - P_U[i][j] for j in range(nfact)]
             for i in range(nfact)]
        obs = gram_norm(D)
        pred = c ** (2 * t - 1)
        laws.append((t, obs, pred))

    return {
        "n": n, "sizes": sizes, "table": table, "T": T, "B": B,
        "evK": evK, "sig": sig, "M": M, "c": c, "dim_inter": dim_inter,
        "mult1": mult1, "ok_formula": ok_formula, "laws": laws,
        "p": p, "hA": hA, "m": m,
    }


# ------------------------------------------------------- c-sweep / mixing
def _gen_tables(sizes):
    """All integer transportation tables with row sums = col sums = sizes."""
    p = len(sizes)

    def comp(rem, k):
        if k == 0:
            if rem == 0:
                yield ()
            return
        for v in range(rem + 1):
            for rest in comp(rem - v, k - 1):
                yield (v,) + rest

    out = []
    for rows in product(*[list(comp(s, p)) for s in sizes]):
        cols = [sum(rows[i][j] for i in range(p)) for j in range(p)]
        if tuple(cols) == tuple(sizes):
            out.append([list(r) for r in rows])
    return out


def _overlap_matrix(sizes, table):
    """d[I][J] = |A_I cap B_J| for the chunk-stack route with this table."""
    n, p = sum(sizes), len(sizes)
    spans = spans_of(sizes)
    T = route_perm(n, sizes, table)
    B = tuple(tuple(T[pos] for pos in b) for b in spans)
    return [[len(set(spans[I]) & set(B[J])) for J in range(p)]
            for I in range(p)]


def coset_c_sweep(sizes):
    """c = sigma_2(M_norm) and the mixing dimension for EVERY route table of
    `sizes`, using only the combinatorial entry formula (no deck enumeration).

    M_norm[a][b] = (prod d_{IJ}! / |H|) * [n(a,b) = d].  The mixing dimension
    dim(V_A cap V_B) = N!/|<H_A,H_B>| equals the number of singular values of
    M_norm equal to 1 (check (1): eig(K) = sigma(M)^2 + zeros and check (3):
    mult(eig 1 of K) = dim(V_A cap V_B)).  So the route is MIXING iff exactly
    one singular value is 1 (the constants), and c = sigma_2 < 1; a non-mixing
    route (<H_A,H_B> a proper subgroup) has dim > 1 and c = 1 exactly -- the
    idealized operator does not contract."""
    n, p = sum(sizes), len(sizes)
    hA = math.prod(math.factorial(s) for s in sizes)
    pats = pattern_list(n, sizes)
    m = len(pats)
    labs = []
    for pa in pats:
        lab = [0] * n
        for I, pile in enumerate(pa):
            for c in pile:
                lab[c] = I
        labs.append(lab)
    print(f"=== c-sweep sizes={sizes} (N={n}, m={m}) ===")
    for table in _gen_tables(sizes):
        d = _overlap_matrix(sizes, table)
        pd = math.prod(math.factorial(x) for row in d for x in row)
        v = F(pd, hA)
        # build M explicitly (M[a][b] = v iff n(a,b) == d), then MtM = M^T M;
        # (M^T M)[i][j] = v^2 * #{a : compat(a,i) and compat(a,j)}
        M = [[F(0)] * m for _ in range(m)]
        for a in range(m):
            ci = _compat(labs[a], labs, d, p, n)
            for b in range(m):
                if ci[b]:
                    M[a][b] = v
        MtM = [[sum(M[a][i] * M[a][j] for a in range(m)) for j in range(m)]
               for i in range(m)]
        ev = jacobi_eig(MtM)
        sig2 = sorted((float(x) for x in ev), reverse=True)
        c = math.sqrt(max(0.0, sig2[1])) if len(sig2) > 1 else 0.0
        dim_inter = sum(1 for x in sig2 if x > 1 - 1e-7)
        mix = "mixing" if dim_inter == 1 else f"NON-MIXING(dim={dim_inter})"
        print(f"  table={table} d={d} c={c:.4f}  {mix}")


def _compat(lab_a, labs, d, p, n):
    """Boolean list: for each pattern index b, is n(a,b) == d?"""
    out = []
    for lab_b in labs:
        nij = [[0] * p for _ in range(p)]
        for c in range(n):
            nij[lab_a[c]][lab_b[c]] += 1
        out.append(all(nij[I][J] == d[I][J]
                       for I in range(p) for J in range(p)))
    return out


def report(res):
    n, sizes = res["n"], res["sizes"]
    print(f"N={n} sizes={sizes} table={res['table']} T={res['T']}")
    print(f"  B-blocks = {res['B']}  (coset space size m={res['m']}, "
          f"|H| = {res['hA']})")
    ev, sig = res["evK"], res["sig"]
    print(f"  eig(P_A P_B P_A) top 6: {['%.6g' % x for x in ev[:6]]}")
    print(f"  sigma(M_norm) top 6   : {['%.6g' % x for x in sig[:6]]}")
    sig2 = [s * s for s in sig[:6]]
    print(f"  sigma^2 top 6         : {['%.6g' % x for x in sig2]}")
    # spectrum agreement: eig(K) == sig^2 + zeros
    k_spec = sorted((s * s for s in sig), reverse=True) + \
        [0.0] * (math.factorial(n) - res["m"])
    k_spec = sorted(k_spec, reverse=True)
    agree = all(abs(ev[i] - k_spec[i]) < 1e-7 for i in range(len(ev)))
    print(f"  (1) eig(K) == sigma(M)^2 + 0^(N!-m): {agree}")
    print(f"  (2) combinatorial entry formula    : {res['ok_formula']}")
    print(f"  (3) dim(V_A cap V_B) = {res['dim_inter']} vs "
          f"mult(eig 1) = {res['mult1']}")
    c = res["c"]
    for t, obs, pred in res["laws"]:
        print(f"  (4) t={t}: ||(P_B P_A)^t - P_U||_2 = {obs:.6g}  "
              f"vs c^(2t-1) = {pred:.6g}  (c = {c:.6g})")


if __name__ == "__main__":
    # N=4 (2,2) cross-check against the spectral probe (dense interleaved
    # table): expect eig(K) = {1, 1/4, 1/4, 0}, c = 1/2.
    report(probe(4, (2, 2), [[1, 1], [1, 1]]))
    print()
    # N=5 (2,3): mixing tables.
    for table in ([[1, 1], [1, 2]], [[0, 2], [2, 1]]):
        report(probe(5, (2, 3), table))
        print()
    # c-sweep over all route tables: mixing detection + Friedrichs cosine.
    for sizes in [(2, 2), (2, 3), (3, 3), (2, 4)]:
        coset_c_sweep(sizes)
        print()