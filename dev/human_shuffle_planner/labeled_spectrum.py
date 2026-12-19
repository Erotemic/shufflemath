"""Exact spectra of labeled degree-k membership chains (A2 increment 4 step 2).

The labeled k-card chain ``l2_overlap_chain.labeled_k_chain`` acts on the
``p^k`` ordered pile k-tuples with a row-stochastic exact-rational matrix.
Its full characteristic polynomial via Faddeev-LeVerrier costs O(n^3) with
exploding Fraction denominators (n = p^k; already ~90 s at n = 81).  This
module computes the SAME information exactly and far cheaper:

* ``labeled_chain_nonzero_charpoly`` -- the nonzero spectrum of M equals the
  spectrum of M restricted to its image.  With rank r small (r = 41 at
  n = 243), an exact RREF of M^T gives a basis of im(M^T) (its pivot
  columns), a Gram left-inverse gives coordinates, and the r x r restriction
  matrix has char poly = nonzero char poly of M (zeros excluded).  Runtime
  is dominated by the RREF, O(n^3) with modest denominators: k=5 at n=243
  takes ~20 s versus hours for the direct route.
* ``labeled_chain_rational_roots`` -- complete enumeration of the rational
  roots of a monic Q-polynomial: clear denominators (L = lcm), then every
  rational root p/q in lowest terms has q | L and p | a0 (constant term).
  Divisor enumeration over smooth a0 and L, each candidate verified by exact
  polynomial division.  No float root-finding is involved: every root in the
  output is proved a root by zero-remainder division.
* ``labeled_spectrum_exact`` -- the full exact spectrum {root: multiplicity}
  plus the zero multiplicity and the rank, with the stationary factor
  (x - 1) stripped and verified.

Verified facts pinned by ``tests/test_labeled_spectrum.py`` (all EXACT):

* k=2: chi = (x-1)(x-lam2) x^{p^2-2}, rank 2 (increment 3, hand proof).
* k=3: chi = (x-1)(x-lam2)^3 (x-r3) x^{p^3-5} for p >= 3; for p = 2 the
  r3 slot is 0.  r3 = 2(p-2)(s-m)/(p s (s-1)(s-2)) verified at
  (p,s) in {(2,4),(2,6),(2,8),(3,3),(3,6),(3,9),(3,12),(4,4),(4,8),
  (5,5)} -- including the p=2 vanishing.
* k=4: rank 14 at (p,s) = (3,6): chi = (x-1)(x+2/15)^6 (x-1/45)^4
  (x-1/25)(x-2/225)^2 x^67; (3,12): the C(4,3) block is (x-2/495)^4 with
  r3 = 2/495 (formula again); p=2, s=8: rank 8, chi = (x-1)(x+1/14)^6
  (x-9/490) x^8.
* k=5: rank 41 at (3,6): nonzero spectrum {(-2/15)x10, (1/45)x10,
  (2/225)x10, (1/25)x5, (-1/225)x4, (-2/75)x1}; (8,8): rank 16,
  {(-1/14)x10, (9/490)x5}.  Multiplicities C(k,2) for lam2 and C(k,3) for
  the r3 rate hold at k = 3, 4, 5.
* Rate dominance: in every computed instance every non-lam2 rate is strictly
  smaller in modulus than |lam2| = (s-m)/(s(s-1)) -- exact rational
  comparison, no floats.  At the headline instance (p=10, s=50, m=5) this
  is lam2 = -9/490 with r3 = 3/4900.

Rank sequences observed: p=2 gives 2^{k-1} (k=2..5: 2, 4, 8, 16); p=3 gives
(3^{k-1}+1)/2 (k=2..5: 2, 5, 14, 41); p=4, p=5 give rank 5 at k=3.
The general-k structural law (multiplicities C(k,j), rate formulas, rank
formula) remains CONJECTURAL beyond these verifications.
"""
from __future__ import annotations

import sys
from fractions import Fraction
from math import gcd
from typing import Dict, List, Sequence, Tuple

if __package__ in (None, ""):  # allow running from the planner directory
    sys.path.insert(0, __file__.rsplit("/", 1)[0])
    sys.path.insert(0, __file__.rsplit("/", 2)[0])

import l2_overlap_chain as L  # noqa: E402

# ----------------------------------------------------------------------------
# exact linear algebra helpers
# ----------------------------------------------------------------------------


def _rref_with_pivots(mat: List[List[Fraction]]
                      ) -> Tuple[List[List[Fraction]], List[int]]:
    """Exact RREF; returns (rref rows, pivot column indices)."""
    m = [row[:] for row in mat]
    nrows = len(m)
    ncols = len(m[0]) if nrows else 0
    piv: List[int] = []
    r = 0
    for c in range(ncols):
        i = next((i for i in range(r, nrows) if m[i][c] != 0), None)
        if i is None:
            continue
        m[r], m[i] = m[i], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for j in range(nrows):
            if j != r and m[j][c] != 0:
                f = m[j][c]
                m[j] = [a - f * b for a, b in zip(m[j], m[r])]
        piv.append(c)
        r += 1
        if r == nrows:
            break
    return m[:r], piv


def _invert_exact(aq: List[List[Fraction]]) -> List[List[Fraction]]:
    """Gauss-Jordan inverse of a square Fraction matrix (input not mutated)."""
    r = len(aq)
    aug = [aq[i][:] + [Fraction(1) if i == j else Fraction(0)
                       for j in range(r)] for i in range(r)]
    for c in range(r):
        i = next(i for i in range(c, r) if aug[i][c] != 0)
        aug[c], aug[i] = aug[i], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for j in range(r):
            if j != c and aug[j][c] != 0:
                f = aug[j][c]
                aug[j] = [x - f * y for x, y in zip(aug[j], aug[c])]
    return [row[r:] for row in aug]


def labeled_chain_nonzero_charpoly(sizes: Sequence[int],
                                   table: Sequence[Sequence[int]],
                                   k: int) -> Tuple[List[Fraction], int]:
    """Exact monic descending char poly of the NONZERO spectrum of the
    labeled k-chain, plus the rank.

    Orientation: ``labeled_k_chain`` builds a row-stochastic M (row-vector
    chain).  spec(M) = spec(M^T); for N = M^T the image im(N) is
    N-invariant (N im(N) = im(N^2) subset im(N)), and the nonzero spectrum
    of N with multiplicity equals that of N restricted to im(N).  A basis of
    im(N) is the set of pivot columns of the exact RREF of N; coordinates of
    N*basis_j in the basis come from the Gram left-inverse
    (B^T B)^{-1} B^T, valid since the basis has full column rank.
    """
    M = L.labeled_k_chain(sizes, table, k)
    n = len(M)
    Nt = [[M[j][i] for j in range(n)] for i in range(n)]  # M^T
    _, pivc = _rref_with_pivots(Nt)
    r = len(pivc)
    if r == 0:
        return [Fraction(1)], 0
    basis = [[Nt[i][c] for i in range(n)] for c in pivc]
    BtB = [[sum(basis[t][i] * basis[u][i] for i in range(n))
            for u in range(r)] for t in range(r)]
    Ginv = _invert_exact(BtB)
    T = [[Fraction(0)] * r for _ in range(r)]
    for j in range(r):
        w = [sum(Nt[i][c] * basis[j][c] for c in range(n)) for i in range(n)]
        bw = [sum(basis[t][i] * w[i] for i in range(n)) for t in range(r)]
        cvec = [sum(Ginv[t][u] * bw[u] for u in range(r)) for t in range(r)]
        for i in range(r):
            T[i][j] = cvec[i]
    return L._char_poly(T), r


# ----------------------------------------------------------------------------
# complete exact rational-root enumeration
# ----------------------------------------------------------------------------

_DEFAULT_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def _factor_small(n: int,
                  primes: Sequence[int] = _DEFAULT_PRIMES) -> Dict[int, int]:
    """Trial-division factorization; raises if a leftover cofactor is
    composite (the candidate set must stay provably complete)."""
    f: Dict[int, int] = {}
    n = abs(n)
    for pr in primes:
        while n % pr == 0:
            f[pr] = f.get(pr, 0) + 1
            n //= pr
    if n > 1:
        d = 3
        prime = True
        while d * d <= n:
            if n % d == 0:
                prime = False
                break
            d += 2
        if prime:
            f[n] = f.get(n, 0) + 1
        else:
            raise ValueError(
                f"constant-term leftover {n} is composite; "
                "extend the trial-division primes")
    return f


def _divisors(fac: Dict[int, int]) -> List[int]:
    ds = [1]
    for p, e in fac.items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return ds


def labeled_chain_rational_roots(
        poly: List[Fraction],
        max_candidates: int = 2_000_000) -> Tuple[List[Tuple[Fraction, int]],
                                                  List[Fraction]]:
    """All rational roots of a monic descending Fraction polynomial, with
    exact multiplicities, plus the leftover factor.

    Rational root theorem after clearing denominators: scaling by
    L = lcm(denominators) gives integer coefficients with leading
    coefficient L, so every rational root p/q (lowest terms) has q | L and
    p | a0.  Both are smooth in the verified instances; the enumeration is
    provably complete for rational roots (non-rational roots remain in the
    leftover).
    """
    q = list(poly)
    assert q[0] == 1, "expected monic descending coefficients"
    # strip zero roots first (trailing zeros; the rank-trick polynomial has
    # none by construction, but stay robust)
    zeros = 0
    while len(q) > 1 and q[-1] == 0:
        q = q[:-1]
        zeros += 1
    found: List[Tuple[Fraction, int]] = []
    if zeros:
        found.append((Fraction(0), zeros))
    if len(q) <= 1:
        return found, q
    Lden = 1
    for c in q:
        Lden = Lden * c.denominator // gcd(Lden, c.denominator)
    a0 = q[-1] * Lden
    assert a0.denominator == 1 and a0 != 0
    fac_a0 = _factor_small(int(a0))
    fac_L = _factor_small(Lden)
    div_a0 = _divisors(fac_a0)
    div_L = _divisors(fac_L)
    if len(div_a0) * len(div_L) > max_candidates:
        raise ValueError(
            f"candidate set too large: {len(div_a0) * len(div_L)}")
    cands = set()
    for da in div_a0:
        for dL in div_L:
            g = gcd(da, dL)
            cands.add(Fraction(da // g, dL // g))
            cands.add(Fraction(-da // g, dL // g))
    rest = q
    for r in sorted(cands, key=lambda f: -abs(f)):
        mult = 0
        while len(rest) > 1:
            qq, rem = L._divpoly_exact(rest, [Fraction(1), -r])
            if all(x == 0 for x in rem):
                mult += 1
                rest = qq
            else:
                break
        if mult:
            found.append((r, mult))
    return found, rest


def labeled_spectrum_exact(sizes: Sequence[int],
                           table: Sequence[Sequence[int]],
                           k: int,
                           precomputed: Tuple[List[Fraction], int] | None =
                           None) -> Dict[str, object]:
    """Full exact spectrum of the labeled k-chain.

    Returns {"rank", "spectrum": {str(root): mult} (nonzero roots, stationary
    included), "zeros", "leftover_degree"}; raises ValueError if the nonzero
    spectrum does not split completely over Q (leftover degree > 0).
    ``precomputed`` may carry an already-computed (char poly, rank) pair.
    """
    cp, r = precomputed if precomputed is not None else \
        labeled_chain_nonzero_charpoly(sizes, table, k)
    # stationary multiplicity by repeated exact division
    stat = 0
    q = cp
    while len(q) > 1:
        qq, rem = L._divpoly_exact(q, [Fraction(1), -Fraction(1)])
        if all(x == 0 for x in rem):
            stat += 1
            q = qq
        else:
            break
    if stat == 0:
        raise ValueError("stationary factor (x-1) did not divide exactly")
    roots, rest = labeled_chain_rational_roots(q)
    if len(rest) - 1 != 0:
        raise ValueError(
            f"nonzero spectrum does not split over Q; leftover degree "
            f"{len(rest) - 1}")
    spectrum: Dict[str, int] = {"1": stat}
    for root, mult in roots:
        spectrum[str(root)] = spectrum.get(str(root), 0) + mult
    n = len(sizes) ** k  # state-space dimension of the labeled chain
    total = sum(spectrum.values())
    return {"rank": r, "spectrum": spectrum, "zeros": n - total,
            "leftover_degree": 0}