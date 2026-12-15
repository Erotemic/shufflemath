"""Defect-aware robust time optimizer over routing families (H5).

Model (scaffold §G): each riffle pass independently degenerates to the
identity with probability ``delta``; otherwise it applies the ordinary
forward GSR.  Deterministic cuts/stacks/route_fixed steps are unaffected.

Sound certificate (minorization contraction, exact rationals):

* A single riffle pass on an ``s``-card pile has kernel
  ``K >= ((1-delta) * uniform_component(s, r)) * U`` — the GSR kernel
  carries the uniform component ``(a)_s / a^s`` (``a = 2^r``,
  ``routing.uniform_component``) and the identity branch only adds mass.
* A riffle round over ``p`` piles is a product kernel, so its deck
  minorization is ``beta = ((1-delta) * alpha_min) ** p`` with
  ``alpha_min = min_s uniform_component(s, r)``.  Uniform is invariant
  under every deterministic permutation, so routing steps preserve the
  minorization, and composing kernels each ``>= beta U`` gives a kernel
  ``>= beta U`` (the overlap macro is two such rounds).
* For any kernel ``K = beta U + (1-beta) R`` and any incoming law
  ``mu``:  ``mu K^t = U (1 - (1-beta)^t) + (1-beta)^t rho_t`` with
  ``rho_t`` a probability, hence ``TV(mu K^t, U) <= (1-beta)^t`` —
  independent of the incoming law (the deterministic setup cuts put us at
  a point mass, which is the worst case anyway).

Robust feasibility: ``TV <= (1-beta)^t <= eps`` uniformly over the
declared defect set.  A robust optimum with the same time objective cannot
be cheaper than the nominal one when the nominal model is in the
uncertainty set (``delta = 0`` is), and ``plan_robust_routing`` with an
ideal ``DefectSpec`` delegates exactly to the ideal planner — the
delta=0 reduction.

Two declared objectives:

* ``nominal_time``: robust quality at nominal (no-retry) time.  Time is
  the canonical analytic cost; quality uses the defect-charged beta.
* ``retry_expected_time``: passes are retried until non-degenerate, so
  the effective pass sequence is ideal (beta without the delta factor)
  and expected time charges ``1/(1-delta)`` attempts per pass.  Only
  EXPECTED time is reported — geometric retries have no finite worst
  case (scaffold §G2); detection/recovery overhead is declared to be
  folded into the per-pass price.

All comparisons are exact rational; the macro count search verifies the
final inequality with exact Fraction powers, never floating thresholds.
"""
from __future__ import annotations

import dataclasses
import math
import os
import sys
from fractions import Fraction
from typing import Optional, Sequence, Tuple

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__)))))

from experiments.human_shuffle.actions import Action, PlanError, interpret
from experiments.human_shuffle.bounds import (
    budget_support_lower, profile_action_tick_costs,
)
from experiments.human_shuffle.defects import DefectSpec, retry_expected_attempts
from experiments.human_shuffle.profile import HumanProfile, ProfileError
from experiments.human_shuffle.routing import (
    RoutingCertificate, RoutingPlan, _build_overlap_plan, _candidate_families,
    _overlap_plan_seconds, balanced_overlap, uniform_component,
)


def robust_time_lower_bound(
    profile: HumanProfile, n: int, eps: Fraction, *,
    cap: Optional[int] = None,
) -> Tuple[Optional[Fraction], str]:
    """Exact defect-model time lower bound from the support knapsack.

    A physical script with ``t`` riffle passes produces a law that is a
    mixture over defect patterns ``P`` (each pattern fixes which passes
    degenerate to the identity): ``mu = sum_P w_P mu_P`` with every
    ``mu_P`` a deterministic routing law carrying at most ``t`` riffles
    (a failed pass contributes the identity permutation, support factor
    1).  Hence ``|supp mu| <= 2**t * S_t`` where ``S_t`` is the ideal
    support bound, and robust feasibility ``TV <= eps`` forces
    ``|supp mu| >= (1-eps) n!`` by the overlap identity.  Folding the
    ``2**t`` pattern factor into every pass — doubling each riffle's
    support multiplier — turns the ideal knapsack into a valid lower
    bound on the time of any plan robustly feasible against the declared
    defect set.  Exact rational/integer arithmetic throughout.
    """
    if eps >= 1:
        return Fraction(0), "threshold trivial"
    cap_eff = profile.max_riffle_cards if cap is None else min(cap, n)
    try:
        actions, unit = profile_action_tick_costs(profile, n, cap_eff)
    except OverflowError as exc:
        return None, f"tick conversion failed: {exc}"
    ticks = budget_support_lower(n, eps, [(c, 2 * s) for c, s in actions])
    if ticks is None:
        return None, ("even unlimited riffles below the capacity cannot reach "
                      "(1-eps)*n! support; no defect-model plan is feasible")
    return (ticks * unit,
            "support knapsack with defect-pattern factor (defect model)")


def fraction_display(x: Fraction, *, bit_limit: int = 64) -> str:
    """Human display of an exact rational.

    Rationals arising from ``(1-beta)^t`` or ``((1-delta)*alpha)^p`` at
    large pile counts carry 10**4-10**5-bit integers, beyond Python's
    default 4300-digit string-conversion limit.  The exact value is never
    lost (it stays a ``Fraction`` in the certificate); only the display
    degrades to a declared float approximation with bit sizes.
    """
    if (x.numerator.bit_length() <= bit_limit
            and x.denominator.bit_length() <= bit_limit):
        return str(x)
    return (f"~{float(x):.6e} [exact: numerator {x.numerator.bit_length()} "
            f"bits / denominator {x.denominator.bit_length()} bits]")


def riffle_minorization(delta: Fraction, alpha: Fraction) -> Fraction:
    """Per-pass deck minorization weight ``(1-delta) * alpha``."""
    return (1 - delta) * alpha


def deck_beta(sizes: Sequence[int], r: int, delta: Fraction) -> Fraction:
    """Per-macro minorization weight for the overlap protocol.

    Each of the two rounds has deck minorization ``((1-delta)*alpha_min)^p``
    (product over piles, identity branch adds mass); composing two such
    kernels does not lose weight, so the macro bound equals one round's.
    """
    alphas = [uniform_component(s, r) for s in sizes]
    alpha_min = min(alphas) if alphas else Fraction(1)
    return riffle_minorization(delta, alpha_min) ** len(sizes)


def robust_macro_count(beta: Fraction, eps: Fraction,
                       max_t: int = 1 << 20) -> Optional[int]:
    """Smallest ``t`` with ``(1-beta)^t <= eps``, verified exactly.

    A float estimate bounds the search; the returned ``t`` is confirmed
    with exact ``Fraction`` powers (and ``t-1`` is confirmed infeasible).
    """
    if not (0 < eps <= 1):
        raise ValueError("eps must be in (0, 1]")
    if not (0 <= beta <= 1):
        raise ValueError("beta must be in [0, 1]")
    if beta == 0:
        return None
    if beta == 1:
        return 0 if eps >= 1 else None
    # Float estimate (never a decision): t ~ ln(eps)/ln(1-beta).  log1p is
    # essential here: for small beta, `1.0 - float(beta)` rounds to exactly
    # 1.0 and the estimate would collapse, starting the exact loop at t=1
    # and crawling toward max_t one exact Fraction power at a time.
    fb = float(beta)
    eps_f = float(eps)
    log_eps = math.log(eps_f) if eps_f > 0.0 else math.log(sys.float_info.min)
    if fb >= 1.0:
        # beta rounds to 1 (beta >= 1 - 2^-54): the exact loop from t=1
        # decides; (1-beta) is then ~0 so it terminates almost immediately.
        t = 1
    else:
        log_om = math.log1p(-fb)  # in (-inf, 0) for 0 < beta < 1
        est = log_eps / log_om if log_om < 0.0 else 0.0
        t = max(1, int(math.ceil(est)))
    one_minus = 1 - beta
    while t <= max_t and one_minus ** t > eps:
        t += 1
    if t > max_t:
        return None
    assert one_minus ** t <= eps and (t == 1 or one_minus ** (t - 1) > eps)
    return t


def plan_robust_routing(
    profile: HumanProfile,
    defect: DefectSpec,
    n: int,
    eps: Fraction,
    *,
    objective: str = "nominal_time",
    r_max: int = 24,
    p_max: Optional[int] = None,
) -> Optional[RoutingPlan]:
    """Minimum-time robust plan over the deterministic routing families.

    Returns ``None`` when no declared family certifies ``(1-beta)^t <= eps``
    within ``r_max`` (an honest NO_PLAN certificate for this grammar, not
    for the whole model).  The emitted ``RoutingPlan`` carries the robust
    TV bound in its certificate; executing it uses the ideal interpreter
    (the action sequence is unchanged — defects alter the law, not the
    grammar), and ``cert.note`` declares which objective was optimized.
    """
    if objective not in ("nominal_time", "retry_expected_time"):
        raise ValueError(f"bad objective {objective!r}")
    if defect.is_ideal and objective == "nominal_time":
        # The delta=0 reduction: delegate to the ideal planner unchanged.
        from experiments.human_shuffle.routing import plan_deterministic_routing
        return plan_deterministic_routing(profile, n, eps, r_max=r_max,
                                          p_max=p_max)
    delta = defect.riffle_identity_failure
    retry_factor = (retry_expected_attempts(1 - delta)
                    if objective == "retry_expected_time" else None)
    best: Optional[RoutingPlan] = None
    best_cost: Optional[Fraction] = None
    for sizes in _candidate_families(profile, n, p_max):
        single_pile = len(sizes) == 1
        table = ((n,),) if single_pile else balanced_overlap(sizes)
        for r in range(1, r_max + 1):
            if single_pile:
                # One round = one whole-deck riffle action; the unit is the
                # round (not the two-round macro).
                beta = riffle_minorization(
                    Fraction(0) if retry_factor else delta,
                    uniform_component(n, r))
            else:
                beta = deck_beta(sizes, r,
                                 Fraction(0) if retry_factor else delta)
            t = robust_macro_count(beta, eps)
            if t is None:
                continue
            try:
                if single_pile:
                    seconds = t * r * profile.cost("riffle", s=n)
                else:
                    seconds = _overlap_plan_seconds(
                        profile, n, sizes, table, r, t)
            except ProfileError:
                continue  # a price is missing or a capacity blocks this family
            if retry_factor is not None:
                # Charge each riffle pass 1/(1-delta) attempts (expected).
                if single_pile:
                    riffle_total = seconds  # every second IS a riffle pass
                else:
                    riffle_each = sum(profile.cost("riffle", s=s)
                                      for s in sizes if s >= 2)
                    riffle_total = t * 2 * r * riffle_each
                seconds = (seconds - riffle_total) + riffle_total * retry_factor
            if best_cost is not None and seconds >= best_cost:
                continue
            if single_pile:
                actions = tuple(Action("riffle", (0, r)) for _ in range(t))
                try:
                    ex = interpret(profile, actions, n, model="ideal")
                except PlanError:
                    continue
                if ex.total_seconds != (t * r * profile.cost("riffle", s=n)):
                    continue
                from experiments.human_shuffle.routing import RoutingCertificate
                cert = RoutingCertificate(
                    model="ideal", n=n, sizes=sizes, table=table, r=r,
                    macros=t, riffles=t * r, tv_upper=(1 - beta) ** t,
                    chi2=None, q=None, q_used=None,
                    expected_chunks=None, worst_chunks=None,
                    canonical_seconds=ex.total_seconds,
                    expected_seconds=seconds, worst_seconds=None,
                    note=("robust single-pile minorization certificate: "
                          f"beta={fraction_display(beta)}, TV <= (1-beta)^{t}; "
                          f"objective={objective}"))
                best = RoutingPlan(cert=cert, actions=actions)
            else:
                plan = _build_overlap_plan(profile, n, sizes, table, r, t,
                                           verify=True)
                if plan is None:
                    continue
                # Re-certify with the robust bound (keep ideal execution model).
                cert = dataclasses.replace(
                    plan.cert,
                    tv_upper=(1 - beta) ** t,
                    expected_seconds=seconds,
                    worst_seconds=None,  # retries have no finite worst case
                    note=(f"robust minorization certificate: "
                          f"beta={fraction_display(beta)}, "
                          f"TV <= (1-beta)^{t} = {fraction_display((1 - beta) ** t)}; "
                          f"objective={objective}"
                          + (f"; expected retry factor {retry_factor}/pass"
                             if retry_factor is not None else "")),
                )
                best = RoutingPlan(cert=cert, actions=plan.actions)
            best_cost = seconds
    return best