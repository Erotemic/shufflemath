"""Multi-pass GSR marginals via the inverse a-shuffle representation (2026-12-17).

Operator-directed increment (GPT feedback): the exact ``batch_law(s, r)`` of r
sequential forward-GSR passes is the **Bayer a-shuffle with ``a = 2^r``** in the
inverse/lifting representation — assign each card an independent uniform label
in ``{0,...,a-1}`` and stably sort by label.  This gives combinatorial
evaluators for the low-order marginals that the D2 coupled-pair DP
(``calibrate_pair_coupling.residual_pair_kernels``) needs, WITHOUT enumerating
the ``2^s``-per-pass permutation support (infeasible at s=50, r=16).

Convention (verified against literal enumeration below).  The project's
``forward_noise``/``riffle_step`` realizes the FORWARD GSR; GPT's
binomial-convolution formula computes the INVERSE a-shuffle.  At the level of
the whole law the two are inverse permutations, so:

  * single card:   forward_kernel[i][y] = inverse_kernel[y][i]
    (verified exact for s = 2..6, r = 1..3);
  * two cards:     forward[(i,j)][x][y] = inverse[(x,y)][i][j]
    (the two-point function swaps source and target slots; verified below).

Single-card marginal (inverse a-shuffle).  A card initially at position ``i``
(zero-based) with label ``ell`` ends at ``Y = X1 + X2`` with independent

    X1 ~ Binomial(i, (ell+1)/a),   X2 ~ Binomial(s-1-i, ell/a),

because an earlier card precedes it iff its label is <= ell, a later card
precedes it iff its label is < ell (equal labels keep order).  Hence

    P(Y = y | i) = (1/a) sum_{ell=0}^{a-1} P(X1+X2 = y | ell).

Scalability (operator).  Expanding each summand, it is a polynomial in ``ell``
of degree <= s-1 over the fixed denominator ``a^s``:

    P(Y=y|i) = (1/a^s) sum_{x1} C(i,x1) C(s-1-i,y-x1)
               * sum_{ell=0}^{a-1} (ell+1)^{x1} (a-1-ell)^{i-x1}
                                   ell^{y-x1} (a-ell)^{s-1-y+x1},

and the label sum is an exact integer power sum ``S_j(a-1) = sum_{ell<a} ell^j``
computed by the telescoping recurrence

    S_j(n) = [ (n+1)^{j+1} - sum_{k<j} C(j+1,k) S_k(n) ] / (j+1),

so the cost is polynomial in ``s`` and INDEPENDENT of ``a`` (no label
enumeration).  ``ashuffle_single_powsum`` implements this and is cross-checked
against the direct label enumeration.

Two-card marginal (inverse a-shuffle).  Condition on the labels (ellA, ellB)
of cards A (position i) and B (position j > i).  The other s-2 cards split by
position into before-i / between / after-j intervals; within an interval a
label counts toward rank_A / rank_B per the stable-sort rule, so the per-label
outcomes are a 4-category multinomial with thresholds determined by
(ellA, ellB), and rank_A, rank_B are convolutions of the three intervals plus
the distinguished-pair term:

    rank_A = [ellB < ellA] + Before(<=ellA) + Between(<ellA) + After(<ellA)
    rank_B = [ellA <= ellB] + Before(<=ellB) + Between(<=ellB) + After(<ellB)

``ashuffle_two`` implements this and is verified against literal enumeration.

Run: python3 dev/human_shuffle_planner/ashuffle_marginal_probe.py
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from math import comb

sys.path.insert(0, "/home/joncrall/code/shufflemath")
from experiments.human_shuffle.tv import point_mass, riffle_steps  # noqa: E402


# --------------------------------------------------------------- literal law
def batch_law_enum(s: int, r: int):
    """Literal r-pass batch law by enumerating the deck distribution."""
    law = point_mass(tuple(range(s)))
    for _ in range(r):
        law = riffle_steps(law, 0, s, 1)
    return law


def emp_single(law, s):
    """Forward single-card kernel: M[i][y] = P(card started at i ends at y)."""
    M = [[F(0)] * s for _ in range(s)]
    for deck, mass in law.items():
        for y in range(s):
            M[deck[y]][y] += mass
    return M


def emp_two(law, s):
    """Forward two-card kernel: T[(i,j)][x][y] = P(card i -> x AND card j -> y)."""
    T = {}
    for deck, mass in law.items():
        pos = [0] * s
        for y in range(s):
            pos[deck[y]] = y
        for i in range(s):
            for j in range(i + 1, s):
                T.setdefault((i, j), [[F(0)] * s for _ in range(s)])
                T[(i, j)][pos[i]][pos[j]] += mass
    return T


# ------------------------------------------------- polynomial helpers (in ell)
# Coefficient lists over the rationals, index = power of ell.
def poly_x_pow(k):
    """ell^k."""
    p = [0] * (k + 1)
    p[k] = 1
    return p


def poly_ell_plus_1_pow(k):
    """(ell+1)^k = sum_m C(k,m) ell^m."""
    return [F(comb(k, m)) for m in range(k + 1)]


def poly_c_minus_ell_pow(c, k):
    """(c - ell)^k = sum_m C(k,m) c^{k-m} (-1)^m ell^m."""
    return [F(comb(k, m)) * F(c) ** (k - m) * (-1) ** m for m in range(k + 1)]


def poly_mul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                out[i + j] += x * y
    return out


def poly_mul4(a, b, c, d):
    return poly_mul(poly_mul(a, b), poly_mul(c, d))


def power_sums(n, J):
    """S_j(n) = sum_{ell=0}^{n} ell^j for j = 0..J, exact integers, via the
    telescoping recurrence S_j(n) = [(n+1)^{j+1} - sum_{k<j} C(j+1,k) S_k(n)]/(j+1).
    Cost O(J^2) big-int operations; independent of how n is represented."""
    S = [0] * (J + 1)
    for j in range(J + 1):
        tot = (n + 1) ** (j + 1)
        for k in range(j):
            tot -= comb(j + 1, k) * S[k]
        assert tot % (j + 1) == 0
        S[j] = tot // (j + 1)
    return S


# ------------------------------------------------- single-card a-shuffle
def binom_pmf(k: int, n: int, p: F):
    if k < 0 or k > n:
        return F(0)
    return F(comb(n, k)) * p ** k * (1 - p) ** (n - k)


def ashuffle_single(s: int, a: int):
    """Inverse a-shuffle single-card kernel by direct label enumeration.

    Returns G[i][y] = P(card started at i ends at y) for the INVERSE a-shuffle.
    The project's FORWARD kernel is G transposed.
    """
    G = [[F(0)] * s for _ in range(s)]
    for i in range(s):
        for ell in range(a):
            p1 = F(ell + 1, a)
            p2 = F(ell, a)
            for y in range(s):
                acc = F(0)
                for x1 in range(max(0, y - (s - 1 - i)), min(i, y) + 1):
                    acc += binom_pmf(x1, i, p1) * binom_pmf(y - x1, s - 1 - i, p2)
                G[i][y] += acc / a
    return G


def ashuffle_single_powsum(s: int, a: int):
    """Inverse a-shuffle single-card kernel via exact integer power sums.

    Cost is polynomial in s and independent of a: the label sum is replaced by
    S_j(a-1) for j <= s-1.  This is the scalable evaluator (a = 2^16 at s = 50).
    """
    S = power_sums(a - 1, s - 1)
    G = [[F(0)] * s for _ in range(s)]
    aF = F(a)
    for i in range(s):
        for y in range(s):
            total = F(0)
            for x1 in range(max(0, y - (s - 1 - i)), min(i, y) + 1):
                x2 = y - x1
                poly = poly_mul4(
                    poly_ell_plus_1_pow(x1),                # (ell+1)^{x1}
                    poly_c_minus_ell_pow(a - 1, i - x1),    # (a-1-ell)^{i-x1}
                    poly_x_pow(x2),                         # ell^{x2}
                    poly_c_minus_ell_pow(a, s - 1 - i - y + x1),  # (a-ell)^{...}
                )
                label_sum = F(0)
                for j, c in enumerate(poly):
                    if c:
                        label_sum += c * S[j]
                total += F(comb(i, x1)) * comb(s - 1 - i, x2) * label_sum
            G[i][y] += total / aF ** s
    return G


# ------------------------------------------------- two-card a-shuffle
def interval_dist(m, tA, tB, a):
    """Joint law of (#labels < tA, #labels < tB) over m iid uniform labels in
    {0,...,a-1}.  Returns {(cntA, cntB): prob} (exact Fractions).

    Per-label outcomes partition into: both (< min), A-only (< tA, >= tB),
    B-only (< tB, >= tA), neither; a 4-category multinomial.
    """
    lo, hi = min(tA, tB), max(tA, tB)
    p_both = F(lo, a)
    if tA > tB:
        p_a_only, p_b_only = F(tA - tB, a), F(0)
    elif tB > tA:
        p_a_only, p_b_only = F(0), F(tB - tA, a)
    else:
        p_a_only = p_b_only = F(0)
    p_none = 1 - p_both - p_a_only - p_b_only
    out = {}
    for nboth in range(m + 1):
        rem = m - nboth
        for na in range(rem + 1):
            for nb in range(rem - na + 1):
                nn = rem - na - nb
                if nn < 0:
                    continue
                p = (F(comb(m, nboth)) * F(comb(rem, na))
                     * F(comb(rem - na, nb)) * F(comb(nn, nn))
                     * p_both ** nboth * p_a_only ** na * p_b_only ** nb
                     * p_none ** nn)
                if p:
                    key = (nboth + na, nboth + nb)
                    out[key] = out.get(key, F(0)) + p
    return out


def ashuffle_two(s: int, a: int, i: int, j: int):
    """Inverse a-shuffle two-card kernel for source positions i < j.

    Returns T[x][y] = P(card at i ends at x AND card at j ends at y) for the
    INVERSE a-shuffle.  The project's forward kernel satisfies
    forward[(i,j)][x][y] = T_inverse[(x,y)][i][j] (slot swap), verified below.
    """
    n_before, n_between, n_after = i, j - i - 1, s - 1 - j
    T = [[F(0)] * s for _ in range(s)]
    for ellA in range(a):
        for ellB in range(a):
            pairA = 1 if ellB < ellA else 0    # B lands before A
            pairB = 1 if ellA <= ellB else 0   # A lands before B
            dist_before = interval_dist(n_before, ellA + 1, ellB + 1, a)
            dist_between = interval_dist(n_between, ellA, ellB + 1, a)
            dist_after = interval_dist(n_after, ellA, ellB, a)
            joint = {(0, 0): F(1)}
            for dist in (dist_before, dist_between, dist_after):
                newj = {}
                for (ra, rb), p in joint.items():
                    for (ca, cb), q in dist.items():
                        key = (ra + ca, rb + cb)
                        newj[key] = newj.get(key, F(0)) + p * q
                joint = newj
            for (ra, rb), p in joint.items():
                x, y = ra + pairA, rb + pairB
                if 0 <= x < s and 0 <= y < s:
                    T[x][y] += p / (a * a)
    return T


# --------------------------------------------------------------- verification
def verify_single():
    print("(1) single-card: forward kernel == transpose(inverse a-shuffle)")
    ok_all = True
    for s in range(2, 7):
        for r in range(1, 4):
            a = 2 ** r
            emp = emp_single(batch_law_enum(s, r), s)
            G = ashuffle_single(s, a)
            match = all(emp[i][y] == G[y][i] for i in range(s) for y in range(s))
            ok_all &= match
            print(f"    s={s} r={r} a={a}: {match}")
    print(f"    (1) all match: {ok_all}")
    return ok_all


def verify_single_powsum():
    print("\n(2) power-sum evaluator == direct label enumeration (independent of a)")
    ok_all = True
    for s in range(2, 7):
        for a in (2, 4, 8, 16, 32, 64):
            G1 = ashuffle_single(s, a)
            G2 = ashuffle_single_powsum(s, a)
            match = all(G1[i][y] == G2[i][y] for i in range(s) for y in range(s))
            ok_all &= match
            print(f"    s={s} a={a}: {match}")
    # Scale demonstration: a = 2^16 at s = 50 (the production parameters),
    # with no label enumeration anywhere.
    import time
    t0 = time.monotonic()
    G = ashuffle_single_powsum(50, 2 ** 16)
    dt = time.monotonic() - t0
    rowsum_ok = all(sum(G[i]) == 1 for i in range(50))
    print(f"    s=50 a=65536 (production scale): rows sum to 1: {rowsum_ok} "
          f"(powsum evaluator, {dt:.2f} s)")
    ok_all &= rowsum_ok
    print(f"    (2) all match: {ok_all}")
    return ok_all


def verify_two():
    print("\n(3) two-card: forward[(i,j)][x][y] == inverse[(x,y)][i][j]")
    ok_all = True
    for s in (3, 4, 5):
        for r in (1, 2):
            a = 2 ** r
            emp = emp_two(batch_law_enum(s, r), s)
            cache = {}
            for i in range(s):
                for j in range(i + 1, s):
                    cache[(i, j)] = ashuffle_two(s, a, i, j)
            match = True
            for (i, j), T in emp.items():
                for x in range(s):
                    for y in range(s):
                        if x == y:
                            # both sides degenerate (distinct cards share a
                            # slot / one card takes two targets): probability 0
                            if T[x][y] != 0:
                                match = False
                            continue
                        if x < y:
                            rhs = cache[(x, y)][i][j]
                        else:
                            # inverse[(x,y)][i][j] = inverse[(y,x)][j][i]
                            rhs = cache[(y, x)][j][i]
                        if T[x][y] != rhs:
                            match = False
            ok_all &= match
            print(f"    s={s} r={r} a={a}: {match}")
    print(f"    (3) all match: {ok_all}")
    return ok_all


def verify_d2_bridge():
    print("\n(4) D2 bridge: residual kernels K1/K2 built from a-shuffle "
          "marginals == enumeration-based residual_pair_kernels")
    sys.path.insert(0, "/home/joncrall/code/shufflemath/dev/human_shuffle_planner")
    from experiments.human_shuffle import routing as RT
    from calibrate_pair_coupling import residual_pair_kernels

    ok_all = True
    for s, r in ((4, 1), (5, 2), (5, 1), (6, 2)):
        a = 2 ** r
        alpha, K1_enum, K2_enum = residual_pair_kernels(s, r)
        # alpha from the closed form (what a scalable pipeline would use)
        assert RT.uniform_component(s, r) == alpha
        # single-card map marginal of Q, from the a-shuffle formula (transposed)
        G = ashuffle_single(s, a)
        single_a = [[G[v][u] for v in range(s)] for u in range(s)]
        K1_a = [[(single_a[u][v] - alpha / s) / (1 - alpha) for v in range(s)]
                for u in range(s)]
        k1_ok = K1_a == K1_enum
        # two-card map marginal of Q, from the a-shuffle formula (slot swap):
        # pair_rows[(u,v)][x][y] = P_Q(card u->x, card v->y)
        #   = inverse[(x,y)][u][v] = ashuffle_two(x,y)[u][v]  (x < y)
        #   = ashuffle_two(y,x)[v][u]                          (x > y)
        cache = {}
        for i in range(s):
            for j in range(i + 1, s):
                cache[(i, j)] = ashuffle_two(s, a, i, j)
        k2_ok = True
        for (u, v), flat_enum in K2_enum.items():
            flat_a = [F(0)] * (s * s)
            for x in range(s):
                for y in range(s):
                    if x == y:
                        continue
                    if x < y:
                        p = cache[(x, y)][u][v]
                    else:
                        p = cache[(y, x)][v][u]
                    flat_a[x * s + y] = (p - alpha / (s * (s - 1))) / (1 - alpha)
            if flat_a != flat_enum:
                k2_ok = False
        ok = k1_ok and k2_ok
        ok_all &= ok
        print(f"    s={s} r={r} a={a}: K1 match={k1_ok}  K2 match={k2_ok}")
    print(f"    (4) all match: {ok_all}")
    return ok_all


if __name__ == "__main__":
    a1 = verify_single()
    a2 = verify_single_powsum()
    a3 = verify_two()
    a4 = verify_d2_bridge()
    print(f"\nALL: single={a1} powsum={a2} two={a3} d2bridge={a4}")