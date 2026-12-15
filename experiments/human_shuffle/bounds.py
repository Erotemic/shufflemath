"""Scalable exclusion / lower-bound tools (H3).

Every *sound* bound here is exact rational or integer arithmetic and applies
to the ``ideal`` model (GSR-only randomness; deterministic actions
multiplied by exactly one support element).  The randomized-count model
injects genuine randomness through sampled counts, so the support
multipliers do NOT apply there — those certificates are the chi-square
bounds in :mod:`.routing` instead.  Bounds from the two models are never
mixed.

Contents
--------
* :func:`support_riffle_lower` — minimum number of riffles (count only).
* :func:`budget_support_lower` — relaxed knapsack in integer time ticks.
* :func:`profile_time_lower_bound` — the knapsack generalization to an
  actual profile's exact rational costs, converted back to seconds.
* :func:`entropy_deficit_bits` / :func:`entropy_seconds_lower_bound` —
  auxiliary (information-theoretic) estimates with explicit error margins;
  NOT used as the sole basis of any exclusion claim.
* :func:`tv_interval` — exact interval form of full-deck TV for sparse laws.
"""
from __future__ import annotations

import math
from fractions import Fraction
from math import factorial, lcm
from typing import Dict, List, Optional, Sequence, Tuple

from .profile import HumanProfile
from .tv import Law

# ---------------------------------------------------------------------------
# Support bounds (ideal model only; exact)
# ---------------------------------------------------------------------------

def riffle_support(s: int) -> int:
    """Number of distinct interleavings of a one-pass GSR on ``s`` cards."""
    return 2 ** s - s


def support_riffle_lower(n: int, cap: int, eps: Fraction) -> Optional[int]:
    """Minimum riffle COUNT for TV <= eps in the ideal model, or None.

    A riffle on ``s`` cards has support ``2**s - s``; no deterministic
    action increases support.  If the product of supports over any legal
    script stays below ``(1-eps) * n!`` then TV > eps for that script.
    Returns the minimum count of riffles needed (each at most ``cap``
    cards).  ``None`` means even the largest legal riffle cannot reach the
    threshold (``cap < 2`` or per-pass support too small).  NOT applicable
    to the randomized-count model.
    """
    if eps >= 1:
        return 0
    target = (1 - eps) * factorial(n)
    if target <= 1:
        return 0
    s_max = min(n, cap)
    if s_max < 2:
        return None
    support = riffle_support(s_max)
    current = 1
    r = 0
    while current < target:
        current *= support
        r += 1
        if r > 10 ** 6:
            return None
    return r


def budget_support_lower(n: int, eps: Fraction,
                         action_types: Sequence[Tuple[int, int]]) -> Optional[int]:
    """Exact relaxed knapsack lower bound in integer time ticks.

    ``action_types`` pairs ``(positive integer tick cost, support
    multiplier)``.  Physical legality, layout, and final handling are
    ignored; every stochastic operation of the declared grammar must be
    included.  Returns the minimum tick budget that can reach the support
    threshold ``(1-eps) * n!`` — a valid lower bound on the tick cost of
    any feasible plan.  ``None`` means the relaxation itself can never meet
    the threshold.  Ideal model only.
    """
    assert all(isinstance(c, int) and c > 0 and isinstance(s, int) and s >= 1
               for c, s in action_types)
    target = (1 - eps) * factorial(n)
    if target <= 1:
        return 0
    if not any(support > 1 for _, support in action_types):
        return None
    dp = [1]
    cap = factorial(n)
    while dp[-1] < target:
        t = len(dp)
        best = dp[-1]
        for c, support in action_types:
            if c <= t:
                cand = dp[t - c] * support
                if cand > best:
                    best = cand
        dp.append(min(cap, best))
        if len(dp) > 10 ** 7:
            raise OverflowError("knapsack horizon exceeded; widen eps or cap")
    return len(dp) - 1


# ---------------------------------------------------------------------------
# Profile-priced knapsack (ideal model; exact)
# ---------------------------------------------------------------------------

def profile_action_tick_costs(
    profile: HumanProfile, n: int, cap: int,
) -> Tuple[List[Tuple[int, int]], Fraction]:
    """Exact integer tick costs of every legal riffle, plus the tick unit.

    The tick unit is ``1 / L`` where ``L`` is the lcm of the denominators
    of all legal action costs of the profile (riffles at every legal pile
    size, plus the deterministic actions at their legal sizes — they carry
    support multiplier 1 and only consume time).  Riffle ``(tick cost,
    support) = (cost(s) * L, 2**s - s)``.
    """
    cap = min(cap, n)
    denominators = []
    # Riffle costs at every legal size.
    for s in range(2, cap + 1):
        if profile.has_cost("riffle"):
            denominators.append(profile.cost("riffle", s=s).denominator)
    # Deterministic action costs (support 1; they can only consume time).
    legal_sizes = list(range(1, n + 1))
    for op in ("cut", "stack", "move_chunk"):
        if not profile.has_cost(op):
            continue
        for s in legal_sizes:
            if op == "cut":
                for k in (1, s - 1):
                    if 1 <= k < s:
                        denominators.append(
                            profile.cost("cut", s=s, k=k).denominator)
            elif op == "stack":
                for t in (1, s):
                    denominators.append(
                        profile.cost("stack", s=s, t=t).denominator)
            else:
                denominators.append(
                    profile.cost("move_chunk", s=s).denominator)
    if not denominators:
        raise ValueError("no priced action; nothing to bound")
    unit_den = 1
    for d in denominators:
        unit_den = lcm(unit_den, d)
        if unit_den > 10 ** 15:
            raise OverflowError(
                "profile cost denominators are too varied for an exact "
                "integer-tick knapsack")
    actions: List[Tuple[int, int]] = []
    if profile.has_cost("riffle"):
        for s in range(2, cap + 1):
            actions.append((int(profile.cost("riffle", s=s) * unit_den),
                            riffle_support(s)))
    return actions, Fraction(1, unit_den)


def profile_time_lower_bound(
    profile: HumanProfile, n: int, eps: Fraction, *,
    cap: Optional[int] = None,
) -> Optional[Tuple[Fraction, str]]:
    """Exact ideal-model time lower bound from the support knapsack.

    Returns ``(seconds_lower_bound, note)`` or ``None`` when the relaxation
    cannot certify (cap < 2, denominators too varied, threshold unreachable).
    The bound is the minimum total tick cost of any multiset of legal
    stochastic actions whose supports can reach ``(1-eps) n!`` — valid for
    EVERY plan of the ideal grammar, since deterministic actions multiply
    support by exactly 1.  NOT valid for the randomized-count model.
    """
    if eps >= 1:
        return Fraction(0), "threshold trivial"
    cap_eff = profile.max_riffle_cards if cap is None else min(cap, n)
    try:
        actions, unit = profile_action_tick_costs(profile, n, cap_eff)
    except OverflowError as exc:
        return None, f"tick conversion failed: {exc}"
    ticks = budget_support_lower(n, eps, actions)
    if ticks is None:
        return None, ("even unlimited riffles below the capacity cannot reach "
                      "(1-eps)*n! support; no ideal-model plan is feasible")
    return ticks * unit, "support knapsack (ideal model)"


# ---------------------------------------------------------------------------
# Information-theoretic (auxiliary, inexact; never sole exclusion basis)
# ---------------------------------------------------------------------------

def _binary_entropy(eps: float) -> float:
    if eps <= 0 or eps >= 1:
        return 0.0
    return -eps * math.log2(eps) - (1 - eps) * math.log2(1 - eps)


def entropy_deficit_bits(n: int, eps: float,
                         *, margin_bits: float = 1e-9) -> float:
    """Conservative lower estimate of the bit deficit a TV<=eps plan must pay.

    A law within TV <= eps of uniform on ``S_n`` has entropy at least
    ``log2(n!) - h(eps) - eps*log2(n!-1)`` (scaffold §F).  Deterministic
    actions inject no entropy; one riffle pass on ``s`` cards injects at
    most ``s`` bits.  This function uses floating-point logs with an
    explicit downward margin so the returned value UNDERestimates the
    deficit; it is an auxiliary diagnostic, and exclusion claims rely on
    the exact support/knapsack bounds instead.
    """
    base = math.log2(factorial(n))
    if n >= 2:
        base -= eps * math.log2(factorial(n) - 1)
    return base - _binary_entropy(eps) - margin_bits


def entropy_seconds_lower_bound(
    profile: HumanProfile, n: int, eps: Fraction, *,
    cap: Optional[int] = None, margin_bits: float = 1e-9,
) -> Optional[Tuple[float, str]]:
    """Auxiliary entropy-based time estimate (seconds), inexact.

    ``bits_per_second`` is maximized over legal riffle sizes:
    ``max_s s / cost_riffle(s)``.  Reported for diagnostics and
    cross-checks only; NOT a sound exclusion certificate by itself.
    """
    cap_eff = min(profile.max_riffle_cards if cap is None else cap, n)
    if not profile.has_cost("riffle") or cap_eff < 2:
        return None, "no riffles; entropy cannot be injected"
    bps = max(Fraction(s) / profile.cost("riffle", s=s)
              for s in range(2, cap_eff + 1))
    deficit = entropy_deficit_bits(n, float(eps), margin_bits=margin_bits)
    if deficit <= 0:
        return 0.0, "threshold trivial"
    return float(Fraction(deficit) / bps), "entropy estimate (auxiliary)"


# ---------------------------------------------------------------------------
# Exact TV interval form
# ---------------------------------------------------------------------------

def tv_interval(law: Law, n: int) -> Tuple[Fraction, Fraction]:
    """Exact ``[L, U]`` with ``L <= TV <= U`` for a sparse exact law.

    For an exactly known law this collapses to ``TV = U`` (the interval
    form exists so certificates can carry laws whose masses are known only
    within declared intervals; callers then widen ``U`` by the mass
    uncertainty separately).  ``L = sum max(v - u, 0)`` over the support.
    """
    u = Fraction(1, factorial(n))
    excess = sum((v - u for v in law.values() if v > u), Fraction(0))
    exact = (sum(abs(v - u) for v in law.values())
             + (factorial(n) - len(law)) * u) / 2
    return excess, exact