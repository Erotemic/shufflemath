#!/usr/bin/env python3
"""Test the restated A2 conjecture rho_k <= (c/sqrt(s))^k on the SHAPE (cluster)
chain at the headline dense balanced 10x50 table.

The single-round LABELED chain gave a negative result (rho_k k-independent =
|lam2|, ledger b5006ae): the pair marginal propagates through higher degrees.
The conjecture instead targets the CLUSTER object.  The shape chain
(membership_chain_shapes) tracks only the partition shape of k cards' pile
memberships, with each same-pile group drawing destinations from the
multivariate-hypergeometric (sampling-without-replacement) law -- exactly the
cluster cumulant the review's mechanism describes.  Its spectrum is the cluster
rate ladder.  Here we compute it exactly (Faddeev-LeVerrier) with float roots
(Durand-Kerner) and test the decay conjecture.

RESULTS (ledger 2026-12-21 "shape chain IDENTIFIES the conjecture's object"):
* the 2nd-modulus eigenvalue is lam2 = 9/490 for EVERY k = 2..8 (the pair
  marginal is the universal dominant mode -- no full-sector radius decays);
* the spectrum is a degree-mode ladder whose rungs are the pure degree-j rates
  (k=3 sub-pair mode = r3 = 3/4900 exactly; the k=4 NEW mode 4.1036e-4 is an
  EXACT match to the review's rho_4 = 4.1e-4), identifying rho_k as the pure
  degree-k / W_k-quotient rate;
* pair-product dominance: rho_4/lam2^2 = 1.22, rho_8/lam2^4 = 2.86 (slowly
  growing C_k), i.e. rho_k ~ C_k * lam2^{k/2} ~ C_k * s^{-k/2};
* the minimal c with rho_k <= (c/sqrt(s))^k at both review points is ~1.093.
CAVEAT: Durand-Kerner floats lose precision below ~1e-5 at k >= 5.
"""
from __future__ import annotations

import sys
import math

PLANNER = __file__.rsplit("/", 1)[0]
REPO = PLANNER.rsplit("/", 2)[0]
sys.path.insert(0, PLANNER)
sys.path.insert(0, REPO)

from l2_overlap_chain import (membership_chain_shapes, _char_poly,  # noqa: E402
                              _durand_kerner)
from experiments.human_shuffle import routing as RT  # noqa: E402


def main():
    s = 50
    p = 10
    sizes = tuple([s] * p)
    table = RT.balanced_overlap(sizes)
    # sanity: homogeneous identical rows, cnts = (m,)*p with p*m = s
    row0 = tuple(table[0])
    assert all(tuple(r) == row0 for r in table), "table not homogeneous"
    m = row0[0]
    assert all(c == m for c in row0) and p * m == s, f"bad cnts {row0}"
    print(f"instance: p={p} s={s} m={m}  (dense balanced headline table)")
    print(f"lam2 (pair rate) = (s-m)/(s(s-1)) = { (s-m)/(s*(s-1)) :.10f}")
    print()

    # conjecture constants to test
    cs = [1.0, 1.1, 1.25, math.sqrt(2.0)]
    header = "  k | p(k) |  lam_k (2nd modulus) |  " + "  ".join(
        f"(c/sqrt s)^k c={c:g}" for c in cs)
    print(header)
    print("-" * len(header))

    results = {}
    for k in range(2, 9):
        shapes, mat = membership_chain_shapes(sizes, table, k)
        coeffs = _char_poly(mat)
        roots = _durand_kerner(coeffs)
        moduli = sorted((abs(z) for z in roots), reverse=True)
        # strip the trivial stationary eigenvalue 1 (top modulus)
        nontriv = [mm for mm in moduli if mm < 1.0 - 1e-9]
        lam_k = nontriv[0] if nontriv else 0.0
        results[k] = lam_k
        print(f"k={k}  p(k)={len(shapes)}  FULL nontrivial spectrum (moduli):")
        print("   " + "  ".join(f"{m:.6e}" for m in nontriv))
        # the review's rho_4=4.1e-4, rho_8=3.25e-7: search for a match below lam2
        below = [m for m in nontriv if m < lam_k * (1 - 1e-6)]
        if below:
            print(f"   sub-pair modes: " + "  ".join(f"{m:.6e}" for m in below))

    print()
    # fit c from the data: c_k = sqrt(s) * lam_k^(1/k); report whether bounded
    print("per-k fit  c_k = sqrt(s) * lam_k^(1/k)  (need c_k <= const):")
    for k, lam in results.items():
        if lam > 0:
            ck = math.sqrt(s) * lam ** (1.0 / k)
            print(f"  k={k}: lam_k={lam:.6e}  c_k={ck:.6f}")

    # ratio test: does lam_k decay geometrically in k?  lam_{k+1}/lam_k
    print()
    print("ratio lam_{k+1}/lam_k (geometric decay => constant ratio < 1/sqrt?):")
    ks = sorted(results)
    for i in range(len(ks) - 1):
        a, b = results[ks[i]], results[ks[i + 1]]
        if a > 0:
            print(f"  k={ks[i]}->{ks[i+1]}: {b/a:.6f}   "
                  f"(1/sqrt(s) = {1/math.sqrt(s):.6f})")


if __name__ == "__main__":
    main()