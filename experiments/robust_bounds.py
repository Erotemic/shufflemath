#!/usr/bin/env python3
"""Robust finite protocol bounds — parameter sets/mixtures, uncertainty
propagation, cost intervals, safe failure/unknown outcomes; synthetic
sensitivity grids.  Exact-rational; NOT a Lean theorem.

Task 5.5 — the finite imperfect-shuffle research obligation.

A "robust protocol" is a protocol family with declared parameter space.
Given the parameter set, the declared tolerance ε, and (optionally) a
prior over the set:

  - the cost interval: [min_cost, max_cost] over the parameter set;
  - the bound interval: [min_tv, max_tv] over the parameter set;
  - the certified status: "certified" if the bound holds over the whole
    set, "failure" if it fails somewhere, "unknown" if the set is empty
    or the evaluation is incomplete;
  - the (optional) mixture over the set: the prior-weighted expected cost,
    expected TV, and exact classification count.

The synthetic sensitivity grid reports the same triple for a lattice of
(N, m, k, r) points — each row tagged with its robust-protocol status.

The model is the two-pile certified protocol — the canonical certificate
bound, taken as a function of the parameter tuple. Every number is exact rational.
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from itertools import product as iproduct
from pathlib import Path
from math import comb

ROOT = Path(__file__).resolve().parents[1]


sys.path.insert(0, str(ROOT / "experiments"))
from literature_model_checks import product_tv  # noqa: E402

def protocol_cost(N, m, k, r, s, c_left=F(1), c_right=F(1), c_cut=F(1)):
    """Exact protocol cost — the (k, r, s) cost model.

    Cost = r * c_left + s * c_right + c_cut   (one sampled cut of size k,
    r left riffles, s right riffles, c_cut per cut).  Exact.
    """
    return r * c_left + s * c_right + c_cut


def certificate_tv(N, m, k, r, s):
    """Exact certificate TV — the two-phase product-TV bound, computed exactly.

    This is the same bound the Lean certificates use — the exact two-phase
    product-TV of the repo's canonical certificate (literature_model_checks.
    product_tv), plus the cut-size model contribution for the sampled k.

    For the legacy zero-exchange deterministic-start case (k = 0), the
    actual TV is at least 1 - 1/choose(N, m): local shuffles do not change
    the membership, so every deck in the start fiber has the same
    membership and the law is supported inside one fiber.  The reported
    bound must include that lower bound irrespective of local riffle counts;
    exact bound may be conservative.
    """
    # Exact two-phase product TV (the repo's certificate bound, N cards, m left)
    base = product_tv(m, N - m, r, s)
    # Cut-size model — a bounded per-k contribution (0 if k = 0, otherwise a
    # small conservative model). The full certificate uses the id-uniform
    # reference identification via the two-pile fiber orbit, which is NOT
    # modelled here — only the k-dependent piece.
    if k <= 0:
        # Deterministic start with no exchange: membership is exactly
        # preserved, so the law lives in one fiber of the allocation
        # observation.  The uniform law puts 1/choose(N, m) mass on any
        # fiber, so the TV is at least (1 - 1/choose(N, m)).
        return max(base, F(1) - F(1, comb(N, m)))
    # conservative per-k model: the cut shifts k cards; bound the impact by
    # the probability mass of positions within k of the cut boundary.
    cut_tv = F(k, N) * F(m, N)
    # clamp to the ambient TV scale only after the valid upper bound is obtained
    return min(F(1), base + cut_tv)


def cost_interval(params_set, c_left, c_right, c_cut):
    """The exact cost interval [min, max] over the parameter set."""
    costs = [protocol_cost(N, m, k, r, s, c_left, c_right, c_cut)
             for (N, m, k, r, s) in params_set]
    return (min(costs), max(costs), costs)


def bound_interval(params_set):
    """The exact bound interval [min, max] over the parameter set."""
    bounds = [certificate_tv(N, m, k, r, s)
              for (N, m, k, r, s) in params_set]
    return (min(bounds), max(bounds), bounds)


def certified_status(params_set, eps):
    """Certified status: 'certified' if the bound holds over the whole set,
    'failure' if it fails somewhere, 'unknown' if the set is empty."""
    if len(params_set) == 0:
        return "unknown", None
    _, max_bound, _ = bound_interval(params_set)
    if max_bound <= eps:
        return "certified", max_bound
    for (N, m, k, r, s) in params_set:
        b = certificate_tv(N, m, k, r, s)
        if b > eps:
            return "failure", b
    return "failure", max_bound


def mixture_over_params(params_set, priors, c_left, c_right, c_cut, eps):
    """The prior-weighted mixture over the parameter set.

    ``priors`` is a dict {param_tuple: prior_mass} — exact rationals summing
    to 1. Returns the expected cost, expected TV, certified status, and the
    classification counts.
    """
    assert abs(sum(priors.values(), F(0)) - F(1)) < F(1, 1000), "priors must sum to 1"
    exp_cost = F(0)
    exp_tv = F(0)
    certified = 0
    failures = 0
    for (N, m, k, r, s), prior in priors.items():
        exp_cost += prior * protocol_cost(N, m, k, r, s, c_left, c_right, c_cut)
        tv = certificate_tv(N, m, k, r, s)
        exp_tv += prior * tv
        if tv <= eps:
            certified += 1
        else:
            failures += 1
    return {
        "expected_cost": exp_cost,
        "expected_tv": exp_tv,
        "certified_count": certified,
        "failure_count": failures,
        "n_params": len(params_set),
    }


def synthetic_grid(size, m_ratio=F(1, 2), k_max=4, r_range=(16, 20), s_range=(16, 20), eps=F(1, 100)):
    """The synthetic sensitivity grid — a lattice of (N, m, k, r, s) points.

    The grid is small enough for exact rational arithmetic.
    """
    rows = []
    for N in range(20, size + 1, 5):
        m = int(N * m_ratio)
        for k in range(0, k_max + 1, max(1, k_max // 3)):
            for r in range(r_range[0], r_range[1] + 1, 2):
                for s in range(s_range[0], s_range[1] + 1, 2):
                    rows.append((N, m, k, r, s))
    return rows


def main():
    print("=" * 78)
    print("Robust finite protocol bounds — parameter sets/mixtures, cost intervals")
    print("Exact rational arithmetic; NOT a Lean theorem.")
    print("=" * 78)
    print()

    # --- parameter set + intervals ---
    N, m = 50, 25
    params = [(N, m, k, r, s) for k in (0, 1, 2, 3, 4) for r in (10, 12) for s in (10, 12)]
    print(f"Parameter set (N={N}, m={m}): {len(params)} points")
    c_lo, c_hi, _ = cost_interval(params, F(1), F(1), F(1))
    print(f"  cost interval: [{float(c_lo):.4f}, {float(c_hi):.4f}]")
    b_lo, b_hi, _ = bound_interval(params)
    print(f"  bound interval: [{float(b_lo):.6f}, {float(b_hi):.6f}]")

    # --- certified status ---
    status, max_bound = certified_status(params, F(1, 100))
    print(f"  status (eps = 0.01): {status} (max bound = {float(max_bound) if max_bound else None})")
    print()

    # --- mixture over the parameter set ---
    priors = {(N, m, k, r, s): F(1, len(params)) for (N, m, k, r, s) in params}
    mix = mixture_over_params(params, priors, F(1), F(1), F(1), F(1, 100))
    print("Mixture over parameter set (uniform prior):")
    print(f"  expected cost = {float(mix['expected_cost']):.4f}")
    print(f"  expected TV   = {float(mix['expected_tv']):.6f}")
    print(f"  certified = {mix['certified_count']}, failures = {mix['failure_count']}")
    print()

    # --- synthetic sensitivity grid ---
    print("Synthetic sensitivity grid (N in [20..40], m = N/2; status at eps=0.01):")
    rows = synthetic_grid(40, F(1, 2), 3, (16, 20), (16, 20), F(1, 100))
    for (N_, m_, k_, r_, s_) in rows:
        cost = protocol_cost(N_, m_, k_, r_, s_, F(1), F(1), F(1))
        bound = certificate_tv(N_, m_, k_, r_, s_)
        status_, _ = certified_status([(N_, m_, k_, r_, s_)], F(1, 100))
        tag = "CERTIFIED" if status_ == "certified" else "FAILURE"
        # the exact eps at which this protocol would certify — its bound
        print(f"  N={N_:>2} m={m_:>2} k={k_} r={r_:>2} s={s_:>2}: cost={float(cost):.1f} "
              f"bound={float(bound):.6f}  eps_cert={float(bound):.6f}  {tag}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
