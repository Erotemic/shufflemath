#!/usr/bin/env python3
"""A2 increment 1: the L^2 overlap-chain machinery, exact-rational core.

Campaign item A2 (`docs/planning/goals/2026-12-18-nonstop-optimality-campaign.md`):
the N=500 upper bound via the L^2 overlap chain.  The current certificate is
the pair-coupling chain ``TV <= (n-1)(1-q)^t`` with ``q`` from
``routing.finite_macro_q`` (q ~ 0.076-0.096 at p=10, r=16); the audit measured
the TRUE degree-2 contraction at ~0.018 per round.  This probe builds the
exact objects that bound the certificate's looseness and assembles the first
chain-based estimate:

1.  ``single_pass_kernel(s)`` / ``position_kernel_pow(s, r)``: the EXACT
    one-card position kernel of forward GSR on an s-pile (old position -> new
    position), r passes by matrix composition.  Closed form for one pass:
    the card at position u carries label w_u (Bernoulli 1/2) and

        new position = #zeros below u                      (label 0)
                     = u + #zeros above u                 (label 1)

    so the PRODUCTION kernel (card motion) is the transpose

        K[u][v] = C(v,u)/2^(v+1)  (u <= v)  +  C(s-v-1, u-v)/2^(s-v)
        (u >= v),

    verified against ``tv.riffle_step`` point-mass pushforward at every
    position for s <= 6.

2.  ``membership_chain(sizes, table)``: the EXACT idealized two-state
    membership chain (same-pile / different-pile) under uniform within-pile
    positions.  For the dense balanced 10x50 table:
    P(same|same) = 10*C(5,2)/C(50,2) = 4/49,  P(same|diff) = 10*25/2500 = 1/10,
    second eigenvalue lambda_2 = 4/49 - 1/10 = -9/490 ~ -0.0184 -- the exact
    rationals behind the audit's measured 0.0816 / 0.100 / 0.018.  (The
    consecutive-block route semantics of ``route_fixed`` and the interleaved
    assignment of ``balanced_overlap``'s Counter give the same numbers.)

3.  ``cross_pile_same_dest(sizes, table, r)``: the EXACT per-round
    probability that two cards from DIFFERENT piles end in the same
    destination pile, as a function of their within-pile positions, under
    r riffle passes -- exact because the two piles are riffled with
    independent noise, so the post-riffle positions are independent with
    laws ``position_kernel(s, r)`` rows.  Reports the range over all
    position pairs and the uniform-position average, to be compared with
    the idealized 1/10.

4.  ``tv_decay_ratio``: the exact full-deck TV trajectory of the protocol
    at small instances (via ``calibrate_pair_coupling.exact_tv_trajectory``),
    its per-round decay ratio rho, compared with |lambda_2| and with the
    coupling's per-round survival 1-q.

5.  Assembly estimate at the headline instance: t_min and canonical seconds
    for ``TV <= (n-1) gamma^t`` at gamma = |lambda_2| (and the coupling's
    1-q for comparison), via the existing ``_overlap_plan_seconds`` mirror.
    STATUS: CONJECTURAL -- the same-pile correlated-riffle joint law, the
    within-pile residual telescope terms d_s(r), and the high-degree tail
    bound are the open parts (A2 increments 2-3); nothing here is yet a
    certificate.

6.  A2 increment 2 -- ``membership_chain_shapes(sizes, table, k)``: the
    EXACT k-card membership SHAPE chain.  State = partition shape of k
    specific cards' pile memberships; one transition = one routing round
    under the batch's uniform component, each same-pile group of g cards
    drawing its destination counts from the multivariate-hypergeometric law
    prod_j C(cnt_j, d_j)/C(s, g) independently across groups.  k=2
    reproduces item 2's chain exactly (lambda_2 = -9/490); k>=3 gives the
    degree-k contraction inputs of the L^2 bound.  Plus eigenvalue
    diagnostics (``shape_chain_contraction``: exact char poly via
    Faddeev-LeVerrier, Durand-Kerner float roots).  Rigorous eigenvalue
    bounds and the high-degree tail are increment-3 work.

All arithmetic exact (``fractions.Fraction``); measurements are evidence
about bound quality, never certificates at large n.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
from fractions import Fraction
from math import comb
from typing import Dict, List, Optional, Sequence, Tuple

REPO = os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__))))
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, REPO)
sys.path.insert(0, HERE)

from experiments.human_shuffle import routing as RT  # noqa: E402
from experiments.human_shuffle.tv import point_mass, riffle_step  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Exact one-card position kernels
# ---------------------------------------------------------------------------

def single_pass_kernel(s: int) -> Tuple[Tuple[Fraction, ...], ...]:
    """One PRODUCTION GSR pass on an s-pile: K[u][v] = P(old u -> new v).

    The word map of ``tv.forward_noise`` is the old->new assignment
    ``pi_w`` (the j-th consumed card goes to slot ``result[j]``); the
    production deck application ``tv.riffle_positions`` with that perm
    moves the card at old position ``u`` to new position ``pi_w^{-1}(u)``
    (the stable-sort / Lean convention of the A1 bridge).  Hence

        K[u][v] = P(pi_w(v) = u).

    For the word map, the card at old position ``v`` with label
    ``w_v = 0`` lands at ``#zeros below v`` and with ``w_v = 1`` at
    ``v + #zeros above v`` (independent binomials over the disjoint
    intervals), giving

        K[u][v] = C(v, u)/2^(v+1)          for u <= v   (label 0 card)
                + C(s-v-1, u-v)/2^(s-v)   for u >= v   (label 1 card)

    Verified entrywise against ``tv.riffle_step`` point-mass pushforward
    for every position at s <= 6 (``verify_position_kernel``).
    """
    if s < 1:
        raise ValueError("pile size must be >= 1")
    rows: List[List[Fraction]] = []
    for u in range(s):
        row = [Fraction(0)] * s
        for v in range(u, s):  # u <= v: label-0 card at v -> position u
            row[v] += comb(v, u) * Fraction(1, 1 << (v + 1))
        for v in range(0, u + 1):  # u >= v: label-1 card at v -> position u
            row[v] += comb(s - v - 1, u - v) * Fraction(1, 1 << (s - v))
        rows.append(row)
    return tuple(tuple(row) for row in rows)


def _matmul(A, B):
    s = len(A)
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(s))
                       for j in range(s)) for i in range(s))


_KERNEL_CACHE: Dict[Tuple[int, int], Tuple[Tuple[Fraction, ...], ...]] = {}


def position_kernel_pow(s: int, r: int) -> Tuple[Tuple[Fraction, ...], ...]:
    """K^r by repeated squaring on exact Fractions (cached per (s, r))."""
    key = (s, r)
    hit = _KERNEL_CACHE.get(key)
    if hit is not None:
        return hit
    K = single_pass_kernel(s)
    # acc starts at the IDENTITY (not K): initializing acc = K makes the
    # squaring loop return K^(r+1)-type powers (caught by
    # tests/test_l2_overlap_chain.py::test_kernel_pow_two_equals_product).
    acc = tuple(tuple(Fraction(int(i == j)) for j in range(s))
                for i in range(s))
    base = K
    e = r
    while e:
        if e & 1:
            acc = _matmul(acc, base)
        base = _matmul(base, base)
        e >>= 1
    out = acc
    _KERNEL_CACHE[key] = out
    return out


def verify_position_kernel(max_s: int = 6) -> int:
    """Check K[u][v] against the production riffle_step point-mass law."""
    checks = 0
    for s in range(1, max_s + 1):
        K = single_pass_kernel(s)
        for u in range(s):
            law = riffle_step(point_mass(tuple(range(s))), 0, s)
            # riffle_step returns a law over flat decks; extract the
            # new->old position map semantics: mass of "card u lands at v".
            landed = [Fraction(0)] * s
            for deck, mass in law.items():
                # deck[v] = old position of the card now at v
                for v in range(s):
                    if deck[v] == u:
                        landed[v] += mass
            for v in range(s):
                assert landed[v] == K[u][v], (s, u, v, landed[v], K[u][v])
                checks += 1
    return checks


# ---------------------------------------------------------------------------
# 2. Exact idealized membership chain
# ---------------------------------------------------------------------------

def _dest_map(sizes: Sequence[int], table: Sequence[Sequence[int]]):
    """dest(i, u) = destination pile of within-pile position u of pile i.

    route_fixed semantics (actions.py / measure_overlap_tv.route_law): the
    cells of row i are taken as CONSECUTIVE position blocks in table order.
    """
    p = len(sizes)
    maps = []
    for i in range(p):
        m = [0] * sizes[i]
        u = 0
        for j in range(p):
            for _ in range(table[i][j]):
                m[u] = j
                u += 1
        assert u == sizes[i]
        maps.append(tuple(m))
    return maps


def membership_chain(sizes: Sequence[int],
                     table: Sequence[Sequence[int]]
                     ) -> Tuple[Fraction, Fraction, Fraction]:
    """Idealized two-state membership chain under uniform positions.

    Returns ``(a, b, lam2)`` with
    ``a = P(same dest | same pile)``, ``b = P(same dest | diff piles)``
    and the chain's second eigenvalue ``lam2 = a - b`` (the per-round
    degree-2 contraction of the membership chain; the chain is
    [[a, 1-a], [b, 1-b]]).  Homogeneous tables only (equal sizes).
    """
    p = len(sizes)
    if p < 2:
        raise ValueError("need >= 2 piles")
    dests = _dest_map(sizes, table)
    # a_i: P(two uniform distinct positions of pile i -> same destination)
    a_vals: List[Fraction] = []
    for i in range(p):
        s = sizes[i]
        cells: Dict[int, int] = {}
        for j in dests[i]:
            cells[j] = cells.get(j, 0) + 1
        pairs_same = sum(c * (c - 1) for c in cells.values())
        a_vals.append(Fraction(pairs_same, s * (s - 1)) if s >= 2
                      else Fraction(0))
    # b_ij: P(independent uniform positions in piles i, j -> same dest)
    b_vals: List[Fraction] = []
    for i in range(p):
        cnti = [0] * p
        for x in dests[i]:
            cnti[x] += 1
        for j in range(i + 1, p):
            cntj = [0] * p
            for y in dests[j]:
                cntj[y] += 1
            same = sum(cnti[k] * cntj[k] for k in range(p))
            b_vals.append(Fraction(same, sizes[i] * sizes[j]))
    # Homogeneous input (equal sizes, identical table rows) gives one
    # number; heterogeneous tables are out of scope for this probe.
    if len(set(a_vals)) != 1 or len(set(b_vals)) != 1:
        raise ValueError("membership_chain expects a homogeneous table")
    a, b = a_vals[0], b_vals[0]
    return a, b, a - b


# ---------------------------------------------------------------------------
# 2b. Exact k-card membership SHAPE chain (A2 increment 2: degree-k
#     contraction from k-card pile chains)
# ---------------------------------------------------------------------------

def _partitions(k: int) -> List[Tuple[int, ...]]:
    """All partitions of ``k`` as non-increasing tuples (deterministic order).

    A shape records which of ``k`` specific cards share a pile: parts are
    the group sizes.  Groups always sit in DISTINCT piles (a part is a
    maximal same-pile group), so under the batch's uniform component the
    groups' destination draws are independent.
    """
    def rec(rem: int, maxg: int, acc: List[int]):
        if rem == 0:
            yield tuple(acc)
            return
        for g in range(min(rem, maxg), 0, -1):
            yield from rec(rem - g, g, acc + [g])
    return list(rec(k, k, []))


def _group_dest_dist(s: int, cnts: Sequence[int], g: int
                     ) -> Dict[Tuple[int, ...], Fraction]:
    """Multivariate-hypergeometric destination law for one pile group.

    A pile of ``s`` cards sends ``cnts[j]`` cards to destination ``j``.
    Under the batch's uniform component (within-pile positions uniform),
    the ``g`` cards of one pile have destination-count vector ``d`` with

        P(d) = prod_j C(cnts[j], d_j) / C(s, g),

    the standard multivariate hypergeometric law (a uniform assignment of
    the s cards with the fixed counts, read off the g specified cards).
    """
    p = len(cnts)
    denom = comb(s, g)
    out: Dict[Tuple[int, ...], Fraction] = {}

    def rec(j: int, rem: int, comp: List[int], num: int) -> None:
        if j == p:
            if rem == 0:
                out[tuple(comp)] = Fraction(num, denom)
            return
        for d in range(min(rem, cnts[j]), -1, -1):
            c = comb(cnts[j], d)
            if c:
                rec(j + 1, rem - d, comp + [d], num * c)

    rec(0, g, [], 1)
    return out


def membership_chain_shapes(sizes: Sequence[int],
                            table: Sequence[Sequence[int]],
                            k: int) -> Tuple[List[Tuple[int, ...]],
                                             List[List[Fraction]]]:
    """EXACT k-card membership shape chain for ONE routing round.

    State: the partition shape of ``k`` specific cards' pile memberships.
    Transition: one routing round under the balanced table with the batch's
    uniform component -- each group of ``g`` cards (one part of the shape,
    one pile) draws its destination-count vector from
    :func:`_group_dest_dist`, independently across groups (distinct piles,
    independent noise), and the new shape is the partition of the summed
    destination counts.  Homogeneous tables with identical rows only.

    Returns ``(shapes, matrix)``: ``shapes`` the ordered partition list,
    ``matrix[i][j]`` the exact P(shape_i -> shape_j); rows sum to 1.

    The k=2 case reproduces :func:`membership_chain` exactly:
    ``[[a, 1-a], [b, 1-b]]`` with ``a = 4/49``, ``b = 1/10`` for the dense
    balanced 10x50 table and second eigenvalue ``lam2 = a - b = -9/490``.
    The k>=3 cases are the degree-k contraction inputs the campaign's A2
    L^2 bound needs ("exact degree-k contraction from k-card pile chains");
    CAVEAT: exact under the batch's uniform component only -- the residual
    (mass 1-alpha ~ 1.85% at s=50, r=16) is the telescope term of
    increment 3, not covered here.
    """
    p = len(sizes)
    s = sizes[0]
    if any(x != s for x in sizes):
        raise ValueError("membership_chain_shapes expects equal pile sizes")
    cnts = tuple(table[0])
    if any(tuple(row) != cnts for row in table):
        raise ValueError("membership_chain_shapes expects identical rows")
    if sum(cnts) != s:
        raise ValueError("table row must sum to the pile size")
    if any(p * cnts[j] != sizes[j] for j in range(p)):
        raise ValueError("table columns must fill the destination piles "
                         "(identical rows force cnts = sizes/p)")
    shapes = _partitions(k)
    idx = {sh: i for i, sh in enumerate(shapes)}
    group_dist = {g: _group_dest_dist(s, cnts, g) for g in range(1, k + 1)}
    mat: List[List[Fraction]] = [[Fraction(0)] * len(shapes)
                                 for _ in shapes]
    for i, shape in enumerate(shapes):
        # DP over summed destination-count vectors (deduplicated: far
        # fewer vectors than composition products).
        dist: Dict[Tuple[int, ...], Fraction] = {tuple([0] * p): Fraction(1)}
        for g in shape:
            new: Dict[Tuple[int, ...], Fraction] = {}
            for counts, prob in dist.items():
                for comp, pr in group_dist[g].items():
                    key = tuple(counts[j] + comp[j] for j in range(p))
                    new[key] = new.get(key, Fraction(0)) + prob * pr
            dist = new
        for counts, prob in dist.items():
            nshape = tuple(sorted((c for c in counts if c > 0), reverse=True))
            mat[i][idx[nshape]] += prob
        assert sum(mat[i]) == 1, (k, shape)
    return shapes, mat


def _char_poly(mat: List[List[Fraction]]) -> List[Fraction]:
    """Characteristic polynomial coefficients (exact), Faddeev-LeVerrier.

    Returns ``[1, c_1, ..., c_n]`` for ``lambda^n + c_1 lambda^{n-1} + ...
    + c_n = det(lambda I - M)``.
    """
    n = len(mat)
    coeffs: List[Fraction] = [Fraction(1)]
    M: List[List[Fraction]] = [[Fraction(int(i == j)) for j in range(n)]
                               for i in range(n)]
    for kk in range(1, n + 1):
        AM = [[sum(mat[i][t] * M[t][j] for t in range(n)) for j in range(n)]
              for i in range(n)]
        ck = -sum(AM[i][i] for i in range(n)) / kk
        coeffs.append(ck)
        M = [[AM[i][j] + (ck if i == j else Fraction(0)) for j in range(n)]
             for i in range(n)]
    return coeffs


def _durand_kerner(coeffs: List[Fraction], iters: int = 200,
                   tol: float = 1e-14) -> List[complex]:
    """Roots of a real polynomial (float diagnostic; exact matrix is the
    rigorous object).  Durand-Kerner from spread initial guesses."""
    n = len(coeffs) - 1
    if n <= 0:
        return []
    if n == 1:
        return [complex(-float(coeffs[1]), 0.0)]
    zs = [complex(0.4 + 0.9j) ** (i + 1) for i in range(n)]
    cf = [float(c) for c in coeffs]

    def pv(z: complex) -> complex:
        acc = 0j
        for c in cf:
            acc = acc * z + c
        return acc

    for _ in range(iters):
        new = list(zs)
        for i in range(n):
            denom = 1 + 0j
            for j in range(n):
                if i != j:
                    denom *= (zs[i] - zs[j])
            if denom == 0:
                continue
            new[i] = zs[i] - pv(zs[i]) / denom
        if max(abs(new[i] - zs[i]) for i in range(n)) < tol:
            zs = new
            break
        zs = new
    return zs


def shape_chain_contraction(sizes: Sequence[int],
                            table: Sequence[Sequence[int]],
                            k: int) -> Dict[str, object]:
    """Degree-k per-round contraction diagnostic for the shape chain.

    Reports the exact transition matrix (as strings) and the eigenvalues of
    :func:`membership_chain_shapes`: the characteristic polynomial is exact
    (Faddeev-LeVerrier over Fractions); the roots are Durand-Kerner float
    diagnostics.  ``lam_k`` = the second-largest modulus eigenvalue, to be
    compared with ``|lam_2| = 9/490`` and the measured TV decay.  Rigorous
    eigenvalue BOUNDS (needed for a certificate) are increment-3 work.
    """
    shapes, mat = membership_chain_shapes(sizes, table, k)
    coeffs = _char_poly(mat)
    roots = _durand_kerner(coeffs)
    moduli = sorted((abs(z) for z in roots), reverse=True)
    lam_k = moduli[1] if len(moduli) > 1 else 0.0
    return {
        "k": k,
        "shapes": [list(sh) for sh in shapes],
        "matrix": [[str(mat[i][j]) for j in range(len(shapes))]
                   for i in range(len(shapes))],
        "char_poly": [str(c) for c in coeffs],
        "eigenvalue_moduli": [f"{m:.10f}" for m in moduli],
        "lam_k": f"{lam_k:.10f}",
    }


# ---------------------------------------------------------------------------
# 2c. Labeled degree-2 sector: the pile-pair chain (A2 increment 3)
# ---------------------------------------------------------------------------
# DEGREE-2 SECTOR THEOREM (rigorous, uniform sizes + identical rows).
# For a uniform table (sizes = (s,)*p, cnts = (m,)*p, s = p*m) the labeled
# 2-card membership chain on ORDERED pile pairs (states (i,j) in p x p,
# tracking pile(a), pile(b) for two specific cards a != b) has transition
#   P((i,i) -> (k,k)) = cnts[k](cnts[k]-1) / (s(s-1)),
#   P((i,i) -> (k,l)) = cnts[k]cnts[l]     / (s(s-1))   (k != l),
#   P((i,j) -> (k,l)) = cnts[k]cnts[l]     / s^2        (i != j),
# i.e. the hypergeometric group-of-2 law inside a pile and the independent
# product law across piles.  Its spectrum is exactly
#   {1, lambda_2} union {0}^{p^2 - 2},  lambda_2 = -(s-m)/(s(s-1)),
# PROOF (hand, exact): (i) every antisymmetric vector e_(i,j) - e_(j,i)
# lies in the kernel, because all off-diagonal sources share the same
# product-law row (independent of (i,j)); (ii) the diagonal fiber
# e_(i,i) - e_(j,j) lies in the kernel (same-pile rows are identical);
# (iii) the off-diagonal fiber (sum-zero combinations) lies in the kernel;
# (iv) the symmetric sector lumps to the 2-state shape chain M_2 (same /
# different classes), whose non-trivial eigenvalue is lambda_2.  Kernel
# dimension C(p,2) + (p-1) + (C(p,2)-1) = p^2 - 2, so rank(M) = 2 and
# lambda_2 = trace(M) - 1.  CONSEQUENCE: the pair-collision rate is the
# exact and COMPLETE degree-2 contraction -- there are no hidden degree-2
# modes for the L^2 assembly.  (For k >= 3 the same-shape labeled states no
# longer share card-level rows -- e.g. (i,i,j) vs (i,j,i) for k=3 -- so the
# labeled higher sectors need their own analysis; open, increment 4.)

def pile_pair_chain(sizes: Sequence[int],
                    table: Sequence[Sequence[int]]
                    ) -> List[List[Fraction]]:
    """Exact labeled degree-2 membership chain on ordered pile pairs.

    Requires uniform sizes ``(s,)*p`` with identical table rows and uniform
    counts ``cnts = (m,)*p`` (the dense balanced family; the headline
    instance is ``(50,)*10``).  States are ordered pairs ``(i, j)`` of pile
    indices (row index ``i*p + j``); rows sum to 1 exactly.
    """
    p = len(sizes)
    cnts = tuple(table[0])
    s = sizes[0]
    if not all(x == s for x in sizes):
        raise ValueError("pile_pair_chain requires uniform sizes")
    if not all(tuple(row) == cnts for row in table):
        raise ValueError("pile_pair_chain requires identical rows")
    if not all(p * c == s for c in cnts):
        raise ValueError("table columns must fill the destinations "
                         "(identical rows force cnts = sizes/p)")
    M = [[Fraction(0)] * (p * p) for _ in range(p * p)]
    for i in range(p):
        for j in range(p):
            r = i * p + j
            for k in range(p):
                for l in range(p):
                    if i == j:
                        num = (cnts[k] * (cnts[k] - 1) if k == l
                               else cnts[k] * cnts[l])
                        M[r][k * p + l] = Fraction(num, s * (s - 1))
                    else:
                        M[r][k * p + l] = Fraction(cnts[k] * cnts[l],
                                                   s * s)
    return M


def rank_over_q(M: List[List[Fraction]]) -> int:
    """Exact rank of a Fraction matrix by Gaussian elimination (RREF)."""
    A = [row[:] for row in M]
    n = len(A)
    row = 0
    for col in range(n):
        piv = next((r for r in range(row, n) if A[r][col] != 0), None)
        if piv is None:
            continue
        A[row], A[piv] = A[piv], A[row]
        pv = A[row][col]
        A[row] = [x / pv for x in A[row]]
        for r in range(n):
            if r != row and A[r][col] != 0:
                f = A[r][col]
                A[r] = [x - f * y for x, y in zip(A[r], A[row])]
        row += 1
        if row == n:
            break
    return row


def degree2_sector_report(sizes: Sequence[int],
                          table: Sequence[Sequence[int]]
                          ) -> Dict[str, object]:
    """Verify the degree-2 sector theorem exactly on one uniform table.

    Checks: rows sum to 1; exact rank == 2; ``trace - 1 == lambda_2``
    (the closed form ``-(s-m)/(s(s-1))``); and every antisymmetric basis
    vector ``e_(i,j) - e_(j,i)`` is in the kernel (exact, over Fractions).
    """
    p = len(sizes)
    s = sizes[0]
    m = s // p
    M = pile_pair_chain(sizes, table)
    for row in M:
        assert sum(row) == 1, "pile-pair rows must sum to 1"
    rank = rank_over_q(M)
    trace = sum(M[i][i] for i in range(p * p))
    lam2 = Fraction(-(s - m), s * (s - 1))
    kernel_ok = True
    for i in range(p):
        for j in range(i + 1, p):
            v = [Fraction(0)] * (p * p)
            v[i * p + j] = Fraction(1)
            v[j * p + i] = Fraction(-1)
            if any(sum(M[r][c] * v[c] for c in range(p * p)) != 0
                   for r in range(p * p)):
                kernel_ok = False
                break
    return {
        "p": p, "s": s, "m": m,
        "rank": rank, "rank_expected": 2,
        "trace_minus_1": str(trace - 1),
        "lambda_2": str(lam2),
        "lambda_2_matches_trace": trace - 1 == lam2,
        "antisymmetric_in_kernel": kernel_ok,
        "kernel_dim_expected": p * p - 2,
        "status": "RIGOROUS (hand proof + exact verification)",
    }


# ---------------------------------------------------------------------------
# 2d. Labeled degree-k chains: sector structure (A2 increment 4)
# ---------------------------------------------------------------------------
# LABELED SECTOR THEOREM (degrees 3-4, exact divisibility + float margin).
# For uniform sizes (s,)*p with identical rows (cnts = (m,)*p, s >= k), the
# LABELED k-card membership chain on ORDERED pile k-tuples (p^k states,
# tracking (pile(card_1), ..., pile(card_k)) for k specific cards) has
# transition: group the source cards by pile; each group of g cards from a
# pile draws its destinations by the falling-factorial law
#   prod_j (m)_{t_j} / (s)_g,  (s)_g = s(s-1)...(s-g+1),
# t_j = #group cards going to destination j, groups INDEPENDENT.  Then:
#   (i)  chi(shape M_k) | chi(labeled) EXACTLY (zero remainder over Q);
#   (ii) lambda_2 = -(s-m)/(s(s-1)) is a root of EXACT multiplicity
#        C(k, 2) -- one pair-collision mode per pair of tracked cards
#        (each pair's marginal is the pile-pair chain, whose unique
#        nontrivial eigenvalue is lambda_2, by the degree-2 sector
#        theorem); verified (x-lam2)^{C(k,2)} | chi and
#        (x-lam2)^{C(k,2)+1} does NOT divide, for k=3 (mult 3) and k=4
#        (mult 6);
#   (iii) every other root has modulus strictly below |lambda_2| (Durand-
#        Kerner float diagnostic with huge margin: k=3 next is 2/9 vs 1/3;
#        k=4 next is ~0.042 vs 2/15).
# CONSEQUENCE: the pair mode remains the exact RATE bottleneck at every
# degree <= 4 -- the shape chain does not understate the rate; the extra
# labeled sectors only raise the MULTIPLICITY of lambda_2 (constants, not
# rates).  The constant assembly (how C(k,2)-fold multiplicity per k cards
# combines into the deck TV constant) is the remaining open piece.

def labeled_k_chain(sizes: Sequence[int],
                    table: Sequence[Sequence[int]],
                    k: int) -> List[List[Fraction]]:
    """Exact labeled k-card membership chain on ordered pile k-tuples.

    Requires uniform sizes ``(s,)*p``, identical rows ``cnts = (m,)*p``,
    and ``s >= k`` (a group of k cards must fit in one pile).  States are
    ordered k-tuples of pile indices in lexicographic order; rows sum to 1
    exactly (asserted by the caller-facing report).
    """
    from itertools import product as _product
    p = len(sizes)
    cnts = tuple(table[0])
    s = sizes[0]
    m = s // p
    if not all(x == s for x in sizes):
        raise ValueError("labeled_k_chain requires uniform sizes")
    if not all(tuple(row) == cnts for row in table):
        raise ValueError("labeled_k_chain requires identical rows")
    if not all(p * c == s for c in cnts):
        raise ValueError("table columns must fill the destinations")
    if s < k:
        raise ValueError("labeled_k_chain requires s >= k")
    states = list(_product(range(p), repeat=k))
    idx = {st: i for i, st in enumerate(states)}
    N = len(states)
    M = [[Fraction(0)] * N for _ in range(N)]
    for src in states:
        r = idx[src]
        groups: Dict[int, List[int]] = {}
        for c, v in enumerate(src):
            groups.setdefault(v, []).append(c)
        for dst in states:
            num = Fraction(1)
            for cards in groups.values():
                g = len(cards)
                ff = 1
                for t in range(g):
                    ff *= (s - t)
                tcount: Dict[int, int] = {}
                for c in cards:
                    tcount[dst[c]] = tcount.get(dst[c], 0) + 1
                for t in tcount.values():
                    for u in range(t):
                        num *= (m - u)
                num /= Fraction(ff, 1)
            M[r][idx[dst]] = num
    return M


def _poly_pow_x_minus_r(r: Fraction, mult: int) -> List[Fraction]:
    """Exact coefficients of (x - r)^mult, monic, descending."""
    b = [Fraction(1)]
    for _ in range(mult):
        nb = [Fraction(0)] * (len(b) + 1)
        for i, c in enumerate(b):
            nb[i] += c
            nb[i + 1] += c * (-r)
        b = nb
    return b


def _divpoly_exact(a: List[Fraction], b: List[Fraction]):
    """Exact polynomial division; returns (quotient, remainder)."""
    n, m = len(a) - 1, len(b) - 1
    q = [Fraction(0)] * (n - m + 1)
    r = list(a)
    for i in range(n - m + 1):
        coef = r[i] / b[0]
        q[i] = coef
        for j in range(m + 1):
            r[i + j] -= coef * b[j]
    return q, r[n - m + 1:]


def labeled_sector_report(sizes: Sequence[int],
                          table: Sequence[Sequence[int]],
                          k: int) -> Dict[str, object]:
    """Verify the labeled sector structure at degree k exactly.

    Checks: rows sum to 1; ``chi(shape M_k) | chi(labeled)`` (zero
    remainder over Q); lambda_2 has exact multiplicity ``C(k,2)`` (the
    ``C(k,2)``-th power divides, the ``(+1)``-st does not); and the
    Durand-Kerner diagnostic for the next-largest root modulus after
    removing the lambda_2 factor (float, margin-checked against
    ``|lambda_2|``).  For k >= 4 the char poly is expensive (~80 s at
    p^k = 81); callers should prefer k <= 3 in tests.
    """
    from math import comb
    p = len(sizes)
    s = sizes[0]
    m = s // p
    M = labeled_k_chain(sizes, table, k)
    for row in M:
        assert sum(row) == 1, "labeled chain rows must sum to 1"
    shapes, smat = membership_chain_shapes(sizes, table, k)
    cp = _char_poly(M)
    scp = _char_poly(smat)
    _, rem_shape = _divpoly_exact(cp, scp)
    shape_divides = all(x == 0 for x in rem_shape)
    lam2 = Fraction(-(s - m), s * (s - 1))
    mult_target = comb(k, 2)
    _, rem_t = _divpoly_exact(cp, _poly_pow_x_minus_r(lam2, mult_target))
    _, rem_t1 = _divpoly_exact(cp, _poly_pow_x_minus_r(lam2, mult_target + 1))
    lam2_mult = mult_target if (all(x == 0 for x in rem_t)
                                and not all(x == 0 for x in rem_t1)) else None
    q, rem_stat = _divpoly_exact(cp, _poly_pow_x_minus_r(lam2, mult_target))
    q2, rem_stat2 = _divpoly_exact(q, _poly_pow_x_minus_r(Fraction(1), 1))
    stationary_simple = all(x == 0 for x in rem_stat2)
    roots = _durand_kerner(q2)
    next_mod = max((abs(z) for z in roots), default=0.0)
    return {
        "k": k, "p": p, "s": s, "states": p ** k,
        "lambda_2": str(lam2),
        "chi_shape_divides": shape_divides,
        "lambda_2_multiplicity": lam2_mult,
        "lambda_2_multiplicity_expected": mult_target,
        "stationary_eigenvalue_simple": stationary_simple,
        "next_root_modulus_float": f"{next_mod:.10f}",
        "next_below_lambda_2": next_mod < float(abs(lam2)) - 1e-6,
        "status": "EXACT divisibility + float root diagnostic",
    }


# ---------------------------------------------------------------------------
# 3. Exact cross-pile same-destination probability under r riffle passes
# ---------------------------------------------------------------------------

def cross_pile_same_dest(sizes: Sequence[int],
                         table: Sequence[Sequence[int]], r: int
                         ) -> Dict[str, object]:
    """Exact per-round P(same destination | different piles, positions).

    Two cards in different piles are riffled with INDEPENDENT noise, so
    after r passes their new positions are independent with the r-pass
    kernel rows.  For each pile pair (i, j) and position pair (u, v):

        P = sum_{u', v' : dest(i,u') = dest(j,v')} K_r[u][u'] K_r[v][v']

    computed exactly.  Reports the min/max over ALL (pair, position) and
    the uniform-position average per pile pair (positions uniform: the
    audit's idealized b = 1/10 analogue, now with the r-pass position law).
    """
    p = len(sizes)
    dests = _dest_map(sizes, table)
    out: Dict[str, object] = {"per_pair": {}}
    glob_min: Optional[Fraction] = None
    glob_max: Optional[Fraction] = None
    for i in range(p):
        Ki = position_kernel_pow(sizes[i], r)
        for j in range(i + 1, p):
            Kj = position_kernel_pow(sizes[j], r)
            # bucket kernel rows by destination: B[i][u][d] = mass to dest d
            bi = [[Fraction(0)] * p for _ in range(sizes[i])]
            for u in range(sizes[i]):
                for up in range(sizes[i]):
                    m = Ki[u][up]
                    if m:
                        bi[u][dests[i][up]] += m
            bj = [[Fraction(0)] * p for _ in range(sizes[j])]
            for v in range(sizes[j]):
                for vp in range(sizes[j]):
                    m = Kj[v][vp]
                    if m:
                        bj[v][dests[j][vp]] += m
            vals = [[Fraction(0)] * sizes[i] for _ in range(sizes[j])]
            total = Fraction(0)
            for u in range(sizes[i]):
                bu = bi[u]
                for v in range(sizes[j]):
                    bv = bj[v]
                    pr = sum(bu[d] * bv[d] for d in range(p))
                    vals[u][v] = pr
                    total += pr
            avg = Fraction(total, sizes[i] * sizes[j])
            flat = [vals[u][v] for u in range(sizes[i])
                    for v in range(sizes[j])]
            mn, mx = min(flat), max(flat)
            out["per_pair"][(i, j)] = {"min": mn, "max": mx, "avg": avg}
            glob_min = mn if glob_min is None else min(glob_min, mn)
            glob_max = mx if glob_max is None else max(glob_max, mx)
    out["global_min"] = glob_min
    out["global_max"] = glob_max
    return out


# ---------------------------------------------------------------------------
# 4. Exact TV decay at small instances
# ---------------------------------------------------------------------------

def tv_decay(n: int, p: int, r: int, t_max: int = 8,
             support_cap: int = 4_000_000) -> Dict[str, object]:
    """Exact full-deck TV trajectory + per-round decay ratios.

    Uses the measurement primitives (semantics cannot drift from the
    certificate tooling).  Returns the trajectory and the ratios
    rho_t = TV(t+1)/TV(t) where defined.
    """
    from calibrate_pair_coupling import exact_tv_trajectory
    sizes = tuple(n // p for _ in range(p))
    table = RT.balanced_overlap(sizes)
    traj = exact_tv_trajectory(n, sizes, table, r, t_max, support_cap,
                               lambda tr: False)
    ratios = [Fraction(traj[t + 1], traj[t]) if traj[t] else None
              for t in range(len(traj) - 1)]
    q = RT.finite_macro_q(sizes, r)
    return {"n": n, "p": p, "r": r, "tv": [str(x) for x in traj],
            "ratios": [str(x) for x in ratios if x is not None],
            "q": str(q), "one_minus_q": str(1 - q)}


# ---------------------------------------------------------------------------
# 5. Assembly estimate at the headline instance
# ---------------------------------------------------------------------------

def assembly_estimate(n: int = 500, eps: Fraction = Fraction(1, 1000)
                      ) -> Dict[str, object]:
    """Rounds/macros and canonical seconds under TV <= (n-1) gamma^(2t).

    UNITS: ``lam2 = a - b`` of the membership chain is the contraction per
    ROUTING ROUND (one [riffle + route] pass); a MACRO is two rounds
    (A->B, B->A), exactly as ``_overlap_plan_seconds`` and the coupling
    certificate's ``t`` count them.  So the per-macro factor is
    ``gamma**2`` and the bound reads ``TV <= (n-1) * gamma**(2t)``.

    gamma candidates: |lambda_2| of the idealized membership chain (the
    degree-2 contraction) and the coupling's 1-q at r=16 for comparison.
    Seconds via the interpreter-verified mirror ``_overlap_plan_seconds``
    (dense balanced table, p=10).
    """
    from experiments.human_shuffle.profile import load_profile
    profile = load_profile(os.path.join(
        REPO, "examples", "profiles", "reference_constant_time.json"))
    sizes = RT.balanced_sizes(n, profile.max_riffle_cards)
    table = RT.balanced_overlap(sizes)
    a, b, lam2 = membership_chain(sizes, table)
    gamma = abs(lam2)
    out: Dict[str, object] = {"sizes": sizes, "a": str(a), "b": str(b),
                              "lam2": str(lam2), "gamma_per_round": str(gamma)}
    # minimal ROUND count with (n-1) gamma^rounds <= eps
    t_rounds = 0
    bound = Fraction(n - 1)
    while bound > eps and t_rounds < 10_000:
        bound *= gamma
        t_rounds += 1
    out["t_min_rounds"] = t_rounds if bound <= eps else None
    # macros = ceil(rounds / 2) (a macro is two rounds)
    out["t_min_macros"] = -(-t_rounds // 2) if bound <= eps else None
    # coupling comparison at r=16 (the incumbent's r)
    q16 = RT.finite_macro_q(sizes, 16, table)
    qu = RT.round_down_q(q16)
    out["q16"] = str(q16)
    out["t_min_coupling_r16"] = RT.min_macros(n, qu, eps)
    # seconds for the chain estimate at a few r (route cost dominates at
    # small t; report the dense-table mirror)
    secs: Dict[str, object] = {}
    if out["t_min_macros"] is not None:
        for r in (8, 12, 16, 20):
            secs[r] = str(RT._overlap_plan_seconds(
                profile, n, sizes, table, r, out["t_min_macros"]))
    out["seconds_by_r"] = secs
    return out


def residual_aware_estimate(n: int = 500,
                            eps: Fraction = Fraction(1, 1000),
                            r_max: int = 40) -> Dict[str, object]:
    """A2 increment 3: residual-aware chain bound at the headline instance.

    Bound:  ``TV <= (n-1) * gamma^R  +  residual(R, r)`` with the EXACT
    ``gamma = |lambda_2| = 9/490`` (increments 1-2) and R = routing rounds
    (R even: a macro is two rounds A->B, B->A).

    Two residual assemblies, both CONJECTURAL until the residual decay is
    proved (the flat one mirrors the Lean-proved 99-card bound
    ``q_X + (X+1)(d50(r) + d49(r))``):

      flat       residual = R * p * d_s(r)   -- per-round per-pile riffle
                 bias injected every round, no decay assumed;
      telescope  residual = p * d_s(r)/(1-gamma)
                 -- geometric accumulation IF the residual itself decays at
                 gamma per round (the sharper target architecture).

    ``d_s(r) = single_tv(s, r)`` is the EXACT a-shuffle TV (Eulerian/ballot
    formula, ``experiments/literature_model_checks.py``): the per-round
    per-pile riffle bias, exact rational, halving per extra pass at large r.

    Reports, per assembly, the minimal executable (R, r) with exact total
    bound <= eps and the canonical seconds via the interpreter-verified
    mirror.  OPEN pieces (increment 3 remainder): the constant (n-1) as an
    L^2 dimension factor, the labeled (non-shape) sectors, the rigorous
    residual decay, and the high-degree tail.
    """
    from experiments.human_shuffle.profile import load_profile
    from experiments.literature_model_checks import single_tv
    profile = load_profile(os.path.join(
        REPO, "examples", "profiles", "reference_constant_time.json"))
    sizes = RT.balanced_sizes(n, profile.max_riffle_cards)
    table = RT.balanced_overlap(sizes)
    p = len(sizes)
    s = sizes[0]
    _, _, lam2 = membership_chain(sizes, table)
    gamma = abs(lam2)
    out: Dict[str, object] = {
        "n": n, "eps": str(eps), "p": p, "s": s,
        "gamma": str(gamma), "gamma_float": float(gamma),
    }
    # minimal EVEN round count with (n-1) gamma^R <= eps (chain term alone)
    R = 2
    while Fraction(n - 1) * gamma ** R > eps and R <= 20:
        R += 2
    chain = Fraction(n - 1) * gamma ** R
    budget = eps - chain
    out["R_rounds"] = R
    out["chain_term"] = str(chain)
    out["chain_term_float"] = float(chain)
    out["residual_budget"] = str(budget)

    def min_r(residual_fn) -> Optional[int]:
        for r in range(1, r_max + 1):
            if residual_fn(r) <= budget:
                return r
        return None

    d = lambda r: single_tv(s, r)  # noqa: E731
    flat_r = min_r(lambda r: R * p * d(r))
    teles_r = min_r(lambda r: p * d(r) / (1 - gamma))
    t_macros = R // 2
    secs: Dict[str, object] = {}
    for name, r in (("flat", flat_r), ("telescope", teles_r)):
        if r is None:
            continue
        residual = (R * p * d(r) if name == "flat"
                    else p * d(r) / (1 - gamma))
        total = chain + residual
        secs[name] = {
            "r": r,
            "d_s_r": str(d(r)),
            "d_s_r_float": float(d(r)),
            "residual": str(residual),
            "residual_float": float(residual),
            "total_bound": str(total),
            "total_le_eps": total <= eps,
            "seconds": str(RT._overlap_plan_seconds(
                profile, n, sizes, table, r, t_macros)),
        }
    out["assemblies"] = secs
    out["delta_table"] = {str(r): float(d(r)) for r in range(8, 25)}
    out["status"] = "CONJECTURAL"
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--skip-verify", action="store_true")
    ap.add_argument("--decay", action="store_true",
                    help="run the exact small-instance TV decay sweep")
    ap.add_argument("--cross", action="store_true",
                    help="run the exact cross-pile kernel sweep at p=10")
    ap.add_argument("--shapes", default=None,
                    help="comma-separated k values for the exact shape-chain "
                         "spectra at the dense 10x50 table (e.g. 2,3,4,5)")
    ap.add_argument("--residual", default=None,
                    help="comma-separated eps values (e.g. 1/100,1/1000) for "
                         "the residual-aware chain bound (A2 increment 3)")
    ap.add_argument("--out", default=None)
    args = ap.parse_args()

    report: Dict[str, object] = {}
    if not args.skip_verify:
        report["kernel_checks"] = verify_position_kernel(6)
    sizes10 = tuple([50] * 10)
    table10 = RT.balanced_overlap(sizes10)
    a, b, lam2 = membership_chain(sizes10, table10)
    report["membership_10x50"] = {
        "a_same": str(a), "b_diff": str(b), "lam2": str(lam2),
        "float_lam2": float(lam2),
        "audit_expectation": "4/49, 1/10, -9/490"}
    report["assembly"] = assembly_estimate()
    if args.cross:
        cp = cross_pile_same_dest(sizes10, table10, 16)
        report["cross_pile_r16"] = {
            "global_min": str(cp["global_min"]),
            "global_max": str(cp["global_max"]),
            "avg_pair_0_1": str(cp["per_pair"][(0, 1)]["avg"]),
        }
    if args.decay:
        report["decay"] = [
            tv_decay(9, 3, 4), tv_decay(9, 3, 3), tv_decay(8, 2, 4),
            tv_decay(8, 2, 3),
        ]
    if args.shapes:
        report["shape_chains"] = [
            shape_chain_contraction(sizes10, table10, int(k))
            for k in args.shapes.split(",")
        ]
    if args.residual:
        report["residual_aware"] = [
            residual_aware_estimate(500, Fraction(*map(int, e.split("/"))))
            for e in args.residual.split(",")
        ]
    print(json.dumps(report, indent=1, default=str))
    if args.out:
        os.makedirs(os.path.dirname(args.out), exist_ok=True)
        with open(args.out, "w") as fh:
            json.dump(report, fh, indent=1, default=str)
    return 0


if __name__ == "__main__":
    sys.exit(main())