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

Epsilon semantics (non-strict): certification and mixture classification
here use ``tv <= eps`` — a bound equal to epsilon exactly still counts as
certified.  This deliberately differs from the strict ``budget < epsilon``
feasibility convention of the recommendation CLI (``recommend_cli.py``)
and the comparison tables (``comparison_table.py``).  Each public surface
documents its own comparison; the two conventions are never mixed inside
one API.

The model is the two-pile certified protocol — the canonical certificate
bound, taken as a function of the parameter tuple. Every number is exact rational.
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from itertools import product as iproduct
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


sys.path.insert(0, str(ROOT / "experiments"))
from literature_model_checks import product_tv  # noqa: E402
from spectral_first_mode import _validate_int  # noqa: E402


def _validate_params(N, m, k, r, s):
    """Validate the two-pile certificate domain BEFORE any computation.

    All five counts must be exact integers (no fractional truncation):
    ``N >= 1``, ``0 <= m <= N``, ``0 <= k <= min(m, N - m)``, and
    ``r, s >= 0``.  Anything else raises ``ValueError`` so callers
    (``certificate_tv``, ``protocol_cost``, ``bound_interval``,
    ``certified_status``, mixtures) treat invalid points as declared
    failures rather than crashing deep in ``comb``/``product_tv``.
    Returns the validated integer tuple.
    """
    N = _validate_int(N, "N")
    m = _validate_int(m, "m")
    k = _validate_int(k, "k")
    r = _validate_int(r, "r")
    s = _validate_int(s, "s")
    if N < 1 or not (0 <= m <= N):
        raise ValueError(f"invalid pile parameters (N={N}, m={m})")
    if not (0 <= k <= min(m, N - m)):
        raise ValueError(
            f"invalid exchange size k={k} for piles (N={N}, m={m})")
    if r < 0 or s < 0:
        raise ValueError(f"invalid riffle counts (r={r}, s={s})")
    return N, m, k, r, s


def _validate_costs(c_left, c_right, c_cut):
    """Declared unit costs must be exact finite nonnegative numbers.

    Costs may be zero (a free action); negative costs are invalid and
    raise ``ValueError``.  Non-numeric inputs are rejected explicitly —
    invalid values are never silently clamped into legitimate inputs.
    """
    out = []
    for name, c in (("c_left", c_left), ("c_right", c_right), ("c_cut", c_cut)):
        if isinstance(c, bool) or not isinstance(c, (int, F, float)):
            raise ValueError(f"cost {name}={c!r} must be a number")
        if isinstance(c, float) and (c != c or c in (float("inf"), float("-inf"))):
            raise ValueError(f"cost {name}={c!r} must be finite")
        if c < 0:
            raise ValueError(f"cost {name}={c!r} must be nonnegative")
        out.append(F(c))
    return tuple(out)


def protocol_cost(N, m, k, r, s, c_left=F(1), c_right=F(1), c_cut=F(1)):
    """Exact protocol cost — the (k, r, s) cost model.

    Cost = r * c_left + s * c_right + c_cut   (one sampled cut of size k,
    r left riffles, s right riffles, c_cut per cut).  Exact.

    The parameter domain is validated (integer counts; ``certificate_tv``
    domains) and the declared costs must be finite and nonnegative —
    zero costs are legal, negative costs raise ``ValueError``.
    """
    _validate_params(N, m, k, r, s)
    c_left, c_right, c_cut = _validate_costs(c_left, c_right, c_cut)
    return r * c_left + s * c_right + c_cut


def certificate_tv(N, m, k, r, s):
    """Exact certificate TV UPPER BOUND for the two-phase robust family.

    Model: from a named deterministic start, one uniformly sampled subset
    swap exchanges k cards from each pile, then independent local riffles
    (r left, s right).  Domains are validated BEFORE computing: N >= 1,
    0 <= m <= N, 0 <= k <= min(m, N - m), and r, s >= 0; anything else
    raises ValueError.

    One independently uniform subset swap reaches exactly
    R = C(m, k) * C(N - m, k) distinct left memberships, uniformly, out of
    M = C(N, m) total (distinct (left, right) pairs give distinct
    fibers), so the allocation TV floor is 1 - R/M; local riffles preserve
    the allocation.  The terminal error is bounded conditionally within the
    fiber by product_tv(m, N - m, r, s) (valid for ANY ordered deck from a
    prefix), and the triangle inequality gives the conservative certificate

        TV(law, uniform) <= (1 - R/M) + product_tv(m, N - m, r, s),

    clamped to [0, 1] strictly AFTER the bound is constructed.  The k = 0
    case is exactly this formula with R = 1 (no exchange: the law is
    supported in ONE allocation fiber).  This is an upper bound, not the
    exact TV; inability to certify is not proof of actual failure, and for
    more than one exchange use the actual carried allocation law.

    Domains are validated BEFORE computing via the shared integer-count
    validator: fractional or negative counts raise ``ValueError`` (never
    a deep ``TypeError`` from ``comb``), so ``certified_status`` classifies
    invalid points as declared failures.
    """
    N, m, k, r, s = _validate_params(N, m, k, r, s)
    # Allocation floor: one sampled subset swap reaches R distinct left
    # memberships out of M, uniformly -> allocation TV = 1 - R/M.
    R = comb(m, k) * comb(N - m, k)
    M = comb(N, m)
    lower = F(1) - F(R, M)
    # Exact two-phase product TV (the repo's certificate bound, N cards, m left)
    base = product_tv(m, N - m, r, s)
    return min(F(1), lower + base)


def cost_interval(params_set, c_left, c_right, c_cut):
    """The exact cost interval [min, max] over the parameter set."""
    costs = [protocol_cost(N, m, k, r, s, c_left, c_right, c_cut)
             for (N, m, k, r, s) in params_set]
    return (min(costs), max(costs), costs)


def bound_interval(params_set):
    """The exact bound interval [min, max] over the parameter set.

    Domain-invalid points (invalid piles, exchange size, or riffle counts)
    contribute None; the interval is taken over the supported points only,
    and None means 'not certified'.
    """
    bounds = []
    for (N, m, k, r, s) in params_set:
        try:
            bounds.append(certificate_tv(N, m, k, r, s))
        except ValueError:
            bounds.append(None)
    supported = [b for b in bounds if b is not None]
    lo = min(supported) if supported else None
    hi = max(supported) if supported else None
    return (lo, hi, bounds)


def certified_status(params_set, eps):
    """Certified status: 'certified' if the bound holds over the whole set,
    'failure' if it fails somewhere or cannot be computed, 'unknown' if the
    set is empty.  Domain-invalid points count as failures, never as
    certificates.  Comparison is NON-STRICT: a per-point bound (or the
    set's max bound) equal to epsilon exactly still certifies — the
    failure trigger is ``b > eps``.  (The recommendation CLI instead uses
    strict ``budget < epsilon``; see the module docstring.)"""
    if len(params_set) == 0:
        return "unknown", None
    for (N, m, k, r, s) in params_set:
        try:
            b = certificate_tv(N, m, k, r, s)
        except ValueError:
            return "failure", None
        if b > eps:
            return "failure", b
    _, max_bound, _ = bound_interval(params_set)
    if max_bound <= eps:
        return "certified", max_bound
    return "failure", max_bound


def _validate_mixture_inputs(params_set, priors):
    """Normalized nonnegative priors over exactly the declared set, plus
    validated parameter domains (both piles, exchange size, riffle counts).

    Model semantics: the two-pile certified family from a deterministic
    start; ``k`` is the sampled exchange size, ``r``/``s`` the left/right
    local riffle counts.  Costs are in declared cost units (c_left, c_right,
    c_cut); TV bounds are exact rationals in [0, 1].
    """
    if set(priors) != set(params_set):
        raise ValueError("priors must cover exactly the declared parameter set")
    for p, prior in priors.items():
        if prior < 0:
            raise ValueError(
                f"mixture priors must be nonnegative (got {prior} for {p})")
    if sum(priors.values(), F(0)) != 1:
        raise ValueError("priors must sum exactly to 1")
    for (N, m, k, r, s) in params_set:
        _validate_params(N, m, k, r, s)


def mixture_over_params(params_set, priors, c_left, c_right, c_cut, eps):
    """The prior-weighted mixture over the parameter set.

    ``priors`` is a dict {param_tuple: prior_mass} — exact nonnegative
    rationals summing to exactly 1 over exactly the declared parameter set
    (validated; negative or unnormalized priors raise ValueError).

    Returns the expected cost and the classification counts.  ``expected_tv``
    is the prior-weighted average of the per-branch TV bounds; it is reported
    only when *every* branch is supported and all branches live on the same
    deck space (a single N — distinct N values do not even share a deck
    space, so their laws cannot be mixed).  In every other case
    ``expected_tv`` is ``None`` — an explicit unknown.  An unevaluated or
    unsupported branch is never silently dropped as mass 0, and the reported
    average is never conflated with the exact TV of the mixture (it is only
    an upper bound on it, by convexity of TV within one deck space).
    Per-branch classification into ``certified_count`` uses the non-strict
    ``tv <= eps`` convention (an exact tie counts as certified), matching
    ``certified_status`` and this module's documented semantics.
    """
    _validate_mixture_inputs(params_set, priors)
    exp_cost = F(0)
    exp_tv = F(0)
    all_supported = True
    certified = 0
    failures = 0
    unsupported = 0
    for (N, m, k, r, s), prior in priors.items():
        exp_cost += prior * protocol_cost(N, m, k, r, s, c_left, c_right, c_cut)
        try:
            tv = certificate_tv(N, m, k, r, s)
        except ValueError:
            unsupported += 1
            failures += 1
            all_supported = False
            continue
        exp_tv += prior * tv
        if tv <= eps:
            certified += 1
        else:
            failures += 1
    distinct_spaces = len({p[0] for p in params_set})
    reported_tv = exp_tv if (all_supported and distinct_spaces == 1) else None
    return {
        "expected_cost": exp_cost,
        "expected_tv": reported_tv,
        "certified_count": certified,
        "failure_count": failures,
        "unsupported_count": unsupported,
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
    tv_str = (f"{float(mix['expected_tv']):.6f}"
              if mix['expected_tv'] is not None else "unknown (unsupported branches)")
    print(f"  expected TV   = {tv_str}")
    print(f"  certified = {mix['certified_count']}, failures = {mix['failure_count']}")
    print()

    # --- synthetic sensitivity grid ---
    print("Synthetic sensitivity grid (N in [20..40], m = N/2; status at eps=0.01):")
    rows = synthetic_grid(40, F(1, 2), 3, (16, 20), (16, 20), F(1, 100))
    for (N_, m_, k_, r_, s_) in rows:
        cost = protocol_cost(N_, m_, k_, r_, s_, F(1), F(1), F(1))
        try:
            bound = certificate_tv(N_, m_, k_, r_, s_)
        except ValueError:
            bound = None
        status_, _ = certified_status([(N_, m_, k_, r_, s_)], F(1, 100))
        tag = "CERTIFIED" if status_ == "certified" else "FAILURE"
        if bound is None:
            # unsupported parameter point — no valid sufficient bound
            print(f"  N={N_:>2} m={m_:>2} k={k_} r={r_:>2} s={s_:>2}: cost={float(cost):.1f} "
                  f"bound=N/A (no valid sufficient bound)  {tag}")
        else:
            # the exact eps at which this protocol would certify — its bound
            print(f"  N={N_:>2} m={m_:>2} k={k_} r={r_:>2} s={s_:>2}: cost={float(cost):.1f} "
                  f"bound={float(bound):.6f}  eps_cert={float(bound):.6f}  {tag}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
