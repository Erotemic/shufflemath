"""Planner core: status vocabulary and incumbent/lower-bound assembly (H4).

Status semantics (goal §3, binding):

* ``OPTIMAL`` — a feasible plan at cost C is exhibited AND every legal
  plan strictly cheaper than C is excluded (both directions, in the
  declared model and grammar).  For small decks this is the exact
  Dijkstra oracle plus its exclusion certificate; for large decks it
  requires a matching lower bound.
* ``BOUNDED`` — a feasible incumbent at U plus a valid lower bound L;
  the report publishes ``[L, U]``, the gap ``U - L``, and the ratio.
  A nonzero gap is NOT closure.
* ``NO_PLAN_WITHIN_BUDGET`` / infeasibility statements carry the exact
  searched domain; an upper bound above eps is never called infeasibility.

The two operation models keep separate certificates: ``ideal`` (GSR-only
randomness; support/knapsack lower bounds apply) and ``randomized_counts``
(priced sampled tables; chi-square TV bounds apply, support bounds do
not).
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import List, Optional, Tuple

from . import bounds as B
from . import routing as RT
from .actions import Action, PlanExecution, interpret
from .oracle import exclusion_certificate, exact_min_time
from .profile import HumanProfile, ProfileError

#: Deck sizes at or below which the exact oracle is attempted by default.
DEFAULT_EXACT_MAX_N = 5


@dataclass(frozen=True)
class PlannerResult:
    """One planner answer with its full evidence trail (JSON-serializable
    via :func:`to_json`)."""

    status: str                 # OPTIMAL | BOUNDED | NO_PLAN_WITHIN_BUDGET
    model: str                  # ideal | randomized_counts
    n: int
    eps: Fraction
    profile_name: str
    provenance: str
    # Incumbent (feasible plan) — None only with an infeasibility statement.
    incumbent_seconds: Optional[Fraction]
    incumbent_seconds_float: Optional[float]
    tv_upper: Optional[Fraction]
    # Lower bound on the optimal cost (valid, declared model only).
    lower_bound_seconds: Optional[Fraction]
    lower_bound_source: str = ""
    # Optimality evidence.
    excluded: bool = False      # True => every strictly cheaper plan infeasible
    exact_oracle: bool = False  # True => found by the complete small-deck search
    notes: Tuple[str, ...] = ()
    actions: Tuple[Action, ...] = ()

    @property
    def gap(self) -> Optional[Fraction]:
        if (self.incumbent_seconds is not None
                and self.lower_bound_seconds is not None):
            return self.incumbent_seconds - self.lower_bound_seconds
        return None

    @property
    def ratio(self) -> Optional[Fraction]:
        if (self.incumbent_seconds is not None
                and self.lower_bound_seconds is not None
                and self.lower_bound_seconds > 0):
            return self.incumbent_seconds / self.lower_bound_seconds
        return None

    def to_json(self) -> dict:
        def frac(x):
            return None if x is None else str(x)
        return {
            "status": self.status,
            "model": self.model,
            "n": self.n,
            "epsilon": str(self.eps),
            "profile": self.profile_name,
            "provenance": self.provenance,
            "incumbent_seconds": frac(self.incumbent_seconds),
            "incumbent_seconds_float": self.incumbent_seconds_float,
            "tv_upper": frac(self.tv_upper),
            "lower_bound_seconds": frac(self.lower_bound_seconds),
            "lower_bound_source": self.lower_bound_source,
            "gap": frac(self.gap),
            "ratio": frac(self.ratio),
            "excluded": self.excluded,
            "exact_oracle": self.exact_oracle,
            "notes": list(self.notes),
            "actions": [f"{a.kind}{a.args}" for a in self.actions],
        }


def _knapsack_lower(profile: HumanProfile, n: int,
                    eps: Fraction) -> Tuple[Optional[Fraction], str]:
    res = B.profile_time_lower_bound(profile, n, eps)
    if res is None:
        return None, "no exact knapsack bound available"
    seconds, note = res
    return seconds, note


def plan(profile: HumanProfile, n: int, eps: Fraction, *,
         model: str = "ideal",
         exact_max_n: int = DEFAULT_EXACT_MAX_N,
         r_max: int = 24,
         p_max: Optional[int] = None) -> PlannerResult:
    """Produce the best available answer for (profile, n, eps, model)."""
    if eps <= 0 or eps > 1:
        raise ValueError("epsilon must be in (0, 1]")
    if model not in ("ideal", "randomized_counts"):
        raise ValueError(f"unknown model {model!r}")
    notes: List[str] = []

    # --- trivial deck -------------------------------------------------------
    if n == 1:
        return PlannerResult(
            status="OPTIMAL", model=model, n=n, eps=eps,
            profile_name=profile.name, provenance=profile.provenance,
            incumbent_seconds=Fraction(0), incumbent_seconds_float=0.0,
            tv_upper=Fraction(0), actions=(),
            lower_bound_seconds=Fraction(0), lower_bound_source="trivial",
            excluded=True, exact_oracle=True,
            notes=("single card is already uniform",))

    # --- exact small-deck oracle (ideal model only; never mixed) -----------
    if model == "ideal" and n <= exact_max_n:
        allow_swap = profile.has_cost("move_chunk")
        witness = exact_min_time(profile, n, eps, allow_swap=allow_swap)
        lb, lb_src = _knapsack_lower(profile, n, eps)
        if witness is not None:
            cost, path, actual = witness
            # The oracle is complete for positive costs: this IS the optimum.
            actions = _oracle_path_to_actions(path, n)
            return PlannerResult(
                status="OPTIMAL", model=model, n=n, eps=eps,
                profile_name=profile.name, provenance=profile.provenance,
                incumbent_seconds=cost, incumbent_seconds_float=float(cost),
                tv_upper=actual, actions=actions,
                lower_bound_seconds=cost, lower_bound_source="exact oracle",
                excluded=True, exact_oracle=True,
                notes=("complete Dijkstra over the declared grammar; the "
                       "first feasible pop is the global optimum",))
        # Oracle exhausted without a feasible state: the grammar cannot
        # reach TV <= eps (state space finite; search was unbounded).
        return PlannerResult(
            status="NO_PLAN_WITHIN_BUDGET", model=model, n=n, eps=eps,
            profile_name=profile.name, provenance=profile.provenance,
            incumbent_seconds=None, incumbent_seconds_float=None,
            tv_upper=None,
            lower_bound_seconds=lb, lower_bound_source=lb_src,
            excluded=True, exact_oracle=True,
            notes=("exhaustive search over all reachable states found no "
                   "feasible plan in this model/grammar",))

    # --- scalable family incumbents ----------------------------------------
    if model == "ideal":
        rt_plan = RT.plan_deterministic_routing(profile, n, eps,
                                                r_max=r_max, p_max=p_max)
    else:
        rt_plan = RT.plan_randomized_routing(profile, n, eps,
                                             r_max=max(r_max, 40),
                                             p_max=p_max)
    lb, lb_src = _knapsack_lower(profile, n, eps) if model == "ideal" \
        else (None, "support bounds do not apply to the randomized-count model")

    if rt_plan is None:
        return PlannerResult(
            status="NO_PLAN_WITHIN_BUDGET", model=model, n=n, eps=eps,
            profile_name=profile.name, provenance=profile.provenance,
            incumbent_seconds=None, incumbent_seconds_float=None,
            tv_upper=None,
            lower_bound_seconds=lb, lower_bound_source=lb_src,
            excluded=False, exact_oracle=False,
            notes=tuple(notes) + ("no feasible plan found in the searched "
                                  "routing family; this is NOT a proof of "
                                  "infeasibility",))

    cert = rt_plan.cert
    cost = (cert.canonical_seconds if model == "ideal"
            else cert.expected_seconds)
    assert cost is not None
    status = "BOUNDED"
    if lb is not None and lb >= cost:
        status = "OPTIMAL"
        notes = ("knapsack lower bound matches the incumbent; optimal "
                 "within the declared grammar")
    return PlannerResult(
        status=status, model=model, n=n, eps=eps,
        profile_name=profile.name, provenance=profile.provenance,
        incumbent_seconds=cost,
        incumbent_seconds_float=float(cost),
        tv_upper=cert.tv_upper, actions=rt_plan.actions,
        lower_bound_seconds=lb, lower_bound_source=lb_src,
        excluded=False, exact_oracle=False,
        notes=tuple(notes) + (
            f"routing certificate: model={cert.model} sizes_p={len(cert.sizes)} "
            f"r={cert.r} macros={cert.macros} riffles={cert.riffles}"
            + (f" chi2={float(cert.chi2):.6g}" if cert.chi2 is not None else "")
            + (f" q={float(cert.q):.9g}" if cert.q is not None else ""),
            "incumbent is a feasible upper bound; the gap to the lower "
            "bound is unresolved search, not closure"
            if status == "BOUNDED" else ""))


def _oracle_path_to_actions(path: Tuple[Tuple[str, Tuple[int, ...]], ...],
                            n: int) -> Tuple[Action, ...]:
    """Convert oracle paths into interpreter actions.

    The oracle's layouts are pile-index based with the same cut/riffle/
    stack semantics as the interpreter.  The oracle's adjacent-pile swap
    (exchange the contents of piles i, i+1) is exactly the interpreter's
    ``move(i+1 -> position i)``, priced by ``move_chunk`` in both.
    """
    actions: List[Action] = []
    for kind, args in path:
        if kind == "cut":
            actions.append(Action("cut", (args[0], args[1])))
        elif kind == "riffle":
            actions.append(Action("riffle", (args[0], 1)))
        elif kind == "stack":
            actions.append(Action("stack", (args[0], args[0] + 1)))
        elif kind == "swap":
            actions.append(Action("move", (args[0] + 1, args[0])))
        else:
            raise ProfileError(f"oracle emitted unknown action {kind!r}")
    return tuple(actions)