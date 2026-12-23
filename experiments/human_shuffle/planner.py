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
from . import plancherel as PL
from . import routing as RT
from .actions import Action, PlanExecution, PlanError, interpret
from .oracle import (
    exclusion_certificate, exact_min_time, exact_single_pile_min_passes,
)
from .profile import HumanProfile, ProfileError

#: Deck sizes at or below which the exact oracle is attempted by default.
DEFAULT_EXACT_MAX_N = 5

#: Deck sizes at or below which the exact single-pile pass-count incumbent
#: is computed by default.  Whole-deck forward-GSR TV is exact and cheap
#: while ``n!`` x ``2**n`` stays small (n = 6: instantaneous; the §4 matrix
#: rows need n <= 6).  Larger n is opt-in via ``pass_max_n``.
DEFAULT_EXACT_PASS_N = 6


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
    """Best exact ideal-model LB: charged-cuts adjacency bound, with the
    deck-support knapsack as fallback.

    The charged-cuts bound (:func:`experiments.human_shuffle.bounds
    .charged_cuts_time_lower_bound`, guide 2 §1) charges every cut ``K`` bits
    of adjacency potential and every card a riffle participation, and
    subsumes the support knapsack plus the mandatory ``ceil(n/cap)-1``
    cuts/stacks (285 s at N=500, eps=1/1000; the support knapsack alone
    gives 228).  Status: paper proof + exact Python, Lean pending — the
    same certification level as the Plancherel U certificates.  The support
    knapsack is kept as fallback for the corner where the charged bound
    degenerates to 0 (``eps >= 1 - 1/n``) while the knapsack still
    certifies.

    The per-card participation bound (``B.profile_per_card_time_lower_bound``)
    is deliberately NOT combined here: its derivation was REFUTED on
    2026-12-22 (docs/planning/reviews/2026-12-22-progress-review.md §1) by
    an explicit N=500 routing plan with 50 riffle actions in which every
    card participates exactly 5 times and TV <= 5.2e-4, so "TV <= eps forces
    r_min participations per card" is false.
    """
    res = B.profile_time_lower_bound(profile, n, eps)
    support = res if res is not None \
        else (None, "no exact knapsack bound available")
    charged_sec, charged_note = B.charged_cuts_time_lower_bound(
        profile, n, eps)
    if support[0] is None or charged_sec >= support[0]:
        return charged_sec, charged_note
    return support


def _single_pile_pass_candidate(
    profile: HumanProfile, n: int, eps: Fraction,
) -> Optional[Tuple[Fraction, Fraction, Tuple[Action, ...], int]]:
    """Exact single-pile pass-count incumbent (ideal model), or None.

    ``t`` one-pass whole-deck riffles from the point mass, certified by
    the EXACT TV of the literal forward-GSR law — no q/chi-square
    relaxation between the pass count and the certificate.  ``None`` when
    no pass count within the cap certifies, or when the profile cannot
    legally/priceably execute the plan (e.g. ``n`` above riffle capacity).
    """
    res = exact_single_pile_min_passes(n, eps)
    if res is None:
        return None
    t, tv_value = res
    actions = tuple(Action("riffle", (0, 1)) for _ in range(t))
    try:
        ex = interpret(profile, actions, n, model="ideal")
    except PlanError:
        return None
    return ex.total_seconds, tv_value, actions, t


def plan(profile: HumanProfile, n: int, eps: Fraction, *,
         model: str = "ideal",
         exact_max_n: int = DEFAULT_EXACT_MAX_N,
         r_max: int = 24,
         p_max: Optional[int] = None,
         pass_max_n: Optional[int] = None,
         all_pairs: bool = False) -> PlannerResult:
    """Produce the best available answer for (profile, n, eps, model).

    ``all_pairs`` (ideal model only) certifies the routing family with the
    chain-free bound ``(1-q)^t`` instead of the proven chained
    ``(n-1)(1-q)^t``; see :func:`experiments.human_shuffle.routing
    .macro_tv_bound` for the empirical support and its measured caveat.
    """
    pass_n = DEFAULT_EXACT_PASS_N if pass_max_n is None else pass_max_n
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
        # A certified single-pile pass-count plan at cost C lets the oracle
        # run with horizon C: Dijkstra then decides EVERY script of cost
        # <= C, and a feasible plan at C exists, so the first feasible pop
        # is the global optimum.  (Without it the search is unbounded.)
        pc = (_single_pile_pass_candidate(profile, n, eps)
              if n <= pass_n else None)
        limit = pc[0] if pc is not None else None
        witness = exact_min_time(profile, n, eps, allow_swap=allow_swap,
                                 limit=limit)
        lb, lb_src = _knapsack_lower(profile, n, eps)
        if witness is not None:
            cost, path, actual = witness
            # The oracle is complete for positive costs: this IS the optimum.
            actions = _oracle_path_to_actions(path, n)
            oracle_notes = ["complete Dijkstra over the declared grammar; "
                            "the first feasible pop is the global optimum"]
            if pc is not None:
                oracle_notes.append(
                    f"search horizon = exact single-pile pass-count cost "
                    f"({pc[3]} whole-deck GSR passes, {float(pc[0]):g}s)")
            return PlannerResult(
                status="OPTIMAL", model=model, n=n, eps=eps,
                profile_name=profile.name, provenance=profile.provenance,
                incumbent_seconds=cost, incumbent_seconds_float=float(cost),
                tv_upper=actual, actions=actions,
                lower_bound_seconds=cost, lower_bound_source="exact oracle",
                excluded=True, exact_oracle=True,
                notes=tuple(oracle_notes))
        if pc is not None:
            # Unreachable under Dijkstra soundness (the pass-count plan is
            # feasible within the horizon); reported honestly if ever hit.
            cost, tv_upper, actions, t = pc
            return PlannerResult(
                status="BOUNDED", model=model, n=n, eps=eps,
                profile_name=profile.name, provenance=profile.provenance,
                incumbent_seconds=cost, incumbent_seconds_float=float(cost),
                tv_upper=tv_upper, actions=actions,
                lower_bound_seconds=lb, lower_bound_source=lb_src,
                excluded=False, exact_oracle=False,
                notes=(f"exact single-pile pass count ({t} passes); oracle "
                       "returned no witness inside its own horizon — an "
                       "anomaly, reported rather than hidden",))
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

    # --- exact single-pile pass-count incumbent (ideal model, small n) -----
    pc = None
    if model == "ideal" and n <= pass_n:
        pc = _single_pile_pass_candidate(profile, n, eps)

    # --- scalable family incumbents ----------------------------------------
    # Guide 3 §1.3: run the cheap, strong families FIRST and pass their best
    # cost to the deterministic routing search as a cutoff (at N=500 that
    # search takes ~94% of planner time and cannot win against the
    # Plancherel family).  The candidate list below keeps its original order,
    # so tie-breaks are unchanged.
    # Lean-proved deterministic two-pile family (A1).
    dex = RT.plan_deterministic_exchange(profile, n, eps, model=model)
    # General two-pile family for n <= 2*cap (A3, review priority 1).
    tpf = RT.plan_two_pile_family(profile, n, eps, model=model)
    # Plancherel trace-certificate routing family (2026-12-22 review,
    # step 2).  Paper proof + exact Python certificate, Lean pending, so
    # this moves U only; the family keeps its own tuned search defaults
    # (r <= 26 passes/route, R <= 12 routes), independent of --r-max.
    plc = (PL.plan_plancherel_routing(profile, n, eps)
           if model == "ideal" else None)
    cutoff = min((c[0] for c in (dex, tpf, plc) if c is not None),
                 default=None)
    if model == "ideal":
        rt_plan = RT.plan_deterministic_routing(profile, n, eps,
                                                r_max=r_max, p_max=p_max,
                                                all_pairs=all_pairs,
                                                cutoff=cutoff)
    else:
        rt_plan = RT.plan_randomized_routing(profile, n, eps,
                                             r_max=max(r_max, 40),
                                             p_max=p_max)
    lb, lb_src = _knapsack_lower(profile, n, eps) if model == "ideal" \
        else (None, "support bounds do not apply to the randomized-count model")
    if model == "ideal":
        dy_sec, dy_note = B.dyadic_pass_exclusion(profile, n, eps)
        if dy_sec is not None and (lb is None or dy_sec > lb):
            lb, lb_src = dy_sec, dy_note

    # --- merge certified incumbents (cheapest wins; ties -> pass count) ----
    candidates: List[Tuple[Fraction, Fraction, Tuple[Action, ...],
                           Tuple[str, ...]]] = []
    if pc is not None:
        cost_pc, tv_pc, actions_pc, t = pc
        candidates.append((cost_pc, tv_pc, actions_pc, (
            f"exact single-pile pass count: {t} whole-deck forward-GSR "
            f"passes; EXACT TV certificate (no relaxation)",)))
    if rt_plan is not None:
        cert = rt_plan.cert
        cost_rt = (cert.canonical_seconds if model == "ideal"
                   else cert.expected_seconds)
        assert cost_rt is not None
        candidates.append((cost_rt, cert.tv_upper, rt_plan.actions, (
            f"routing certificate: model={cert.model} "
            f"sizes_p={len(cert.sizes)} r={cert.r} macros={cert.macros} "
            f"riffles={cert.riffles}"
            + (f" chi2={float(cert.chi2):.6g}" if cert.chi2 is not None else "")
            + (f" q={float(cert.q):.9g}" if cert.q is not None else "")
            + (" all-pairs (1-q)^t bound: DP-verified at calibration scale, "
               "NOT implied by the neighbor-only analysis; the chained "
               "(n-1)(1-q)^t bound stays the proven fallback"
               if getattr(cert, "all_pairs", False) else ""),)))
    # --- Lean-proved deterministic two-pile family (A1) --------------------
    if dex is not None:
        candidates.append(dex)
    # --- General two-pile family for n <= 2*cap (A3, review priority 1) ----
    if tpf is not None:
        candidates.append(tpf)
    # --- Plancherel trace-certificate routing family (2026-12-22 review,
    # step 2).  Paper proof + exact Python certificate, Lean pending, so
    # this moves U only.
    if plc is not None:
        candidates.append(plc)

    if not candidates:
        return PlannerResult(
            status="NO_PLAN_WITHIN_BUDGET", model=model, n=n, eps=eps,
            profile_name=profile.name, provenance=profile.provenance,
            incumbent_seconds=None, incumbent_seconds_float=None,
            tv_upper=None,
            lower_bound_seconds=lb, lower_bound_source=lb_src,
            excluded=False, exact_oracle=False,
            notes=tuple(notes) + ("no feasible plan found in the searched "
                                  "routing family or pass-count path; this "
                                  "is NOT a proof of infeasibility",))

    cost, tv_upper, actions, inc_notes = min(candidates, key=lambda c: c[0])
    status = "BOUNDED"
    extra: Tuple[str, ...] = ()
    if lb is not None and lb >= cost:
        status = "OPTIMAL"
        extra = ("lower bound matches the incumbent; optimal within the "
                 "declared grammar",)
    return PlannerResult(
        status=status, model=model, n=n, eps=eps,
        profile_name=profile.name, provenance=profile.provenance,
        incumbent_seconds=cost,
        incumbent_seconds_float=float(cost),
        tv_upper=tv_upper, actions=actions,
        lower_bound_seconds=lb, lower_bound_source=lb_src,
        excluded=False, exact_oracle=False,
        notes=tuple(notes) + inc_notes + extra + (
            ("incumbent is a feasible upper bound; the gap to the lower "
             "bound is unresolved search, not closure",)
            if status == "BOUNDED" else ()))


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