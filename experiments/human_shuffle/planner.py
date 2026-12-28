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
from .actions import Action, PlanExecution, PlanError, interpret
from . import clumpy
from .clumpy_plans import plan_clumpy
from . import small_decks
from .faulty import fewest_passes
from .oracle import (
    exclusion_certificate, exact_min_time, exact_single_pile_min_passes,
)
from .profile import HumanProfile, ProfileError
from .proved import on_row, proved_lower, proved_plan
from . import two_halves
from .resting import plan_resting
from .full_piles import plan_full_piles
from .two_sided import plan_two_sided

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

    @property
    def backing(self) -> dict:
        """What the two bounds rest on: Lean, a paper proof with a computation, or a computation alone."""
        text = " ".join(self.notes)
        if self.incumbent_seconds is None:
            plan = "no plan"
        elif "paper proof" in text:
            plan = "paper proof" + text.split("paper proof", 1)[1].split(" (experiments")[0].split(", Lean")[0].split(";")[0] + "; not in Lean"
        elif self.exact_oracle or "exact TV" in text or "EXACT TV" in text or "exact single-pile" in text:
            plan = "the exact law, computed"
        elif text.startswith("Lean-proved"):
            plan = "Lean"
        else:
            plan = "paper proof + exact Python; not in Lean"
        source = self.lower_bound_source
        if self.exact_oracle or source.startswith("exhaustive"):
            bound = "search of every legal script, computed"
        elif self.lower_bound_seconds is None:
            bound = "no bound"
        elif source.startswith("Lean:"):
            bound = "Lean"
        elif source.startswith("surviving pairs"):
            bound = "Lean theorem for surviving pairs, combined with cut bounds by paper proof + exact Python"
        else:
            bound = "paper proof + exact Python"
        return {"plan": plan, "lower_bound": bound}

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
            "backing": self.backing,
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
    if n > profile.max_riffle_cards:
        return None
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


def plan_imperfect(profile: HumanProfile, n: int, eps: Fraction, *, fault: Fraction = Fraction(0),
                   stay: Optional[Fraction] = None) -> PlannerResult:
    """As :func:`plan` in the ideal model, for riffles that are not perfect.

    Either each pass fails with probability ``fault``: it moves nothing, costs full time and is not
    noticed.  Or riffles are clumpy: the next card comes from the same packet as the last one with
    probability ``stay``.  Clumpy plans use the exact law up to 7 cards and a coupling above (``clumpy.py``).
    """
    if not 0 <= fault < 1:
        raise ValueError("the probability of failure must be in [0, 1)")
    if stay is not None and not 0 < stay < 1:
        raise ValueError("the probability to stay in a packet must be in (0, 1)")
    if fault and stay is not None:
        raise ValueError("riffles that are clumpy and fail are not supported")
    options, notes = [], ()
    one_hand = n <= profile.max_riffle_cards
    if stay is None or stay == Fraction(1, 2):
        found = fewest_passes(n, eps, fault) if one_hand else None
        two = plan_two_sided(profile, n, eps, fault=fault)
        few = plan_resting(profile, n, eps, fault=fault, below=two and two[0])
        options += [x for x in (two, few) if x is not None]
        model = f"faulty riffles ({fault})" if stay is None else f"clumpy riffles ({stay})"
    else:
        found = clumpy.fewest_passes(n, eps, stay) if one_hand and n <= clumpy.MAX_N else None
        model = f"clumpy riffles ({stay})"
        if found is None:
            options += filter(None, [plan_clumpy(profile, n, eps, stay)])
            notes = ("no plan found: riffles this clumpy need more passes than the coupling was followed for",)
    if found is not None:
        acts = tuple(Action("riffle", (0, 1)) for _ in range(found[0]))
        options.append((interpret(profile, acts, n, model="ideal").total_seconds, found[1], acts,
                        (f"{found[0]} riffles of the whole deck, exact TV",)))
    low, source = B.charged_cuts_time_lower_bound(profile, n, eps, fault, stay)
    seconds, tv, acts, notes = min(options, key=lambda o: o[0], default=(None, None, (), notes))
    status = ("NO_PLAN_WITHIN_BUDGET" if seconds is None else
              "OPTIMAL" if low >= seconds else "BOUNDED")
    return PlannerResult(
        status=status, model=model, n=n, eps=eps,
        profile_name=profile.name, provenance=profile.provenance,
        incumbent_seconds=seconds, incumbent_seconds_float=None if seconds is None else float(seconds),
        tv_upper=tv, actions=acts, lower_bound_seconds=low, lower_bound_source=source, notes=notes)


def plan_proved(profile: HumanProfile, n: int, eps: Fraction) -> PlannerResult:
    """As :func:`plan`, but only with plans and lower bounds proved in Lean."""
    bound, best = proved_lower(profile, n, eps), proved_plan(profile, n, eps)
    return PlannerResult(
        status="NO_PLAN_WITHIN_BUDGET" if best is None else "BOUNDED", model="ideal", n=n, eps=eps,
        profile_name=profile.name, provenance=profile.provenance,
        incumbent_seconds=best and best.seconds, incumbent_seconds_float=best and float(best.seconds),
        tv_upper=best and best.eps, actions=best.actions if best else (),
        lower_bound_seconds=bound.seconds, lower_bound_source=bound.source,
        notes=(best.note if best else f"Lean has no plan for {n} cards within {eps} at riffles of at most {profile.max_riffle_cards} cards",))


def plan(profile: HumanProfile, n: int, eps: Fraction, *,
         model: str = "ideal",
         exact_max_n: int = DEFAULT_EXACT_MAX_N,
         r_max: int = 24,
         p_max: Optional[int] = None,
         all_pairs: bool = False,
         fault: Fraction = Fraction(0),
         stay: Optional[Fraction] = None,
         proved: bool = False) -> PlannerResult:
    """Produce the best available answer for (profile, n, eps, model).

    ``proved`` allows only what Lean has proved: :func:`plan_proved`.

    ``fault`` and ``stay`` (ideal model only) describe imperfect riffles: :func:`plan_imperfect`.

    ``all_pairs`` (ideal model only) certifies the routing family with the
    chain-free bound ``(1-q)^t`` instead of the proven chained
    ``(n-1)(1-q)^t``; see :func:`experiments.human_shuffle.routing
    .macro_tv_bound` for the empirical support and its measured caveat.
    """
    if eps <= 0 or eps > 1:
        raise ValueError("epsilon must be in (0, 1]")
    if model not in ("ideal", "randomized_counts"):
        raise ValueError(f"unknown model {model!r}")
    notes: List[str] = []

    if proved:
        if model != "ideal" or fault or stay is not None:
            raise ValueError("proved plans are for ideal riffles")
        return plan_proved(profile, n, eps)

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

    if fault or stay is not None:
        if model != "ideal":
            raise ValueError("imperfect riffles need the ideal model")
        return plan_imperfect(profile, n, eps, fault=fault, stay=stay)

    # --- exact small-deck oracle (ideal model only; never mixed) -----------
    if model == "ideal" and n <= exact_max_n:
        allow_swap = profile.has_cost("move_chunk")
        # A certified single-pile pass-count plan at cost C lets the oracle
        # run with horizon C: Dijkstra then decides EVERY script of cost
        # <= C, and a feasible plan at C exists, so the first feasible pop
        # is the global optimum.  (Without it the search is unbounded.)
        pc = _single_pile_pass_candidate(profile, n, eps)
        limit = pc[0] if pc is not None else None
        fast = small_decks.search(profile, n, eps, limit) if pc is not None else None
        if fast is not None:
            cost, path, actual, _ = fast
            if cost is None:
                cost, actual, actions, _ = pc
            else:
                actions = _oracle_path_to_actions(path, n)
            return PlannerResult(
                status="OPTIMAL", model=model, n=n, eps=eps,
                profile_name=profile.name, provenance=profile.provenance,
                incumbent_seconds=cost, incumbent_seconds_float=float(cost),
                tv_upper=actual, actions=actions,
                lower_bound_seconds=cost, lower_bound_source="exhaustive search",
                excluded=True, exact_oracle=True,
                notes=(f"every legal script below {float(limit):g}s was searched "
                       f"({fast.nodes} nodes, small_decks.c); "
                       + ("none reaches eps: the least TV met is "
                          f"{float(fast.tv):.6g}" if fast.cost is None else
                          "this is the cheapest that reaches eps"),))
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

    # --- exact single-pile pass-count incumbent (ideal model, one hand) ----
    pc = _single_pile_pass_candidate(profile, n, eps) if model == "ideal" else None

    # --- scalable family incumbents ----------------------------------------
    # Lean-proved deterministic two-pile family (A1).
    dex = RT.plan_deterministic_exchange(profile, n, eps, model=model)
    # General two-pile family for n <= 2*cap (A3, review priority 1).
    tpf = RT.plan_two_pile_family(profile, n, eps, model=model)
    # Routed family with the two-sided residual certificate (paper proof +
    # exact Python, Lean pending); its search ignores --r-max.
    two = plan_two_sided(profile, n, eps) if model == "ideal" else None
    rt_plan = None
    if model == "ideal":
        if two is None:         # the coupling family is far slower and weaker
            rt_plan = RT.plan_deterministic_routing(profile, n, eps,
                                                    r_max=r_max, p_max=p_max,
                                                    all_pairs=all_pairs)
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
    if two is not None:
        candidates.append(two)
    # --- One big pile and one or two resting cards, by degree ---------------
    few = (plan_resting(profile, n, eps, below=min((c[0] for c in candidates), default=None))
           if model == "ideal" else None)
    if few is not None:
        candidates.append(few)
    # --- Two full piles, by degree -------------------------------------------
    full = (plan_full_piles(profile, n, eps, below=min((c[0] for c in candidates), default=None))
            if model == "ideal" else None)
    if full is not None:
        candidates.append(full)

    lean = proved_plan(profile, n, eps) if model == "ideal" else None
    if lean is not None:
        candidates.append((lean.seconds, lean.eps, lean.actions, (lean.note,)))

    # The general search also returns tighter TV bounds than the Lean catalogue.
    if model == "ideal" and profile.max_riffle_cards < n:
        for generate, source in ((two_halves.packet_plan, "packet_moments"),
                                 (two_halves.damped_packet_plan, "packet_damping"),
                                 (two_halves.staggered_packet_plans, "packet_damping")):
            for p in generate(n, profile.max_riffle_cards, eps):
                acts = on_row(two_halves.script(p), n)
                try:
                    cost = interpret(profile, acts, n, model="ideal").total_seconds
                except (PlanError, ValueError):
                    continue
                candidates.append((cost, p.bound, acts, (
                    f"packet moment certificate, passes={p.riffles}; paper proof + exact Python, "
                    f"see experiments/human_shuffle/{source}.py",)))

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
    if lean is not None and lean.seconds > cost:
        extra += (f"the fastest plan that Lean has proved takes {float(lean.seconds):g} s (leave out --unproved)",)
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