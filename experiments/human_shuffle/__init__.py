"""Human-time-optimal physical shuffle planner (goal 2026-12-15).

Modules:
  * :mod:`~.profile` — versioned human capability/time profile schema;
  * :mod:`~.actions` — physical action grammar, layout state, plan interpreter;
  * :mod:`~.tv` — exact rational full-deck TV machinery (small N);
  * :mod:`~.oracle` — exact minimum-time search over the grammar (small N);
  * :mod:`~.routing` — scalable feasible families (fixed routing,
    randomized-count routing) with exact certificate arithmetic;
  * :mod:`~.bounds` — support/entropy/projection lower bounds and the
    interval TV verifier;
  * :mod:`~.projection` — certified single-card marginal TV exclusion for the
    riffle family (the exact-rational evaluator for the Lean
    ``ProjectionTVExclusion`` box);
  * :mod:`~.planner` — incumbent/lower-bound orchestration and result
    statuses (OPTIMAL / BOUNDED / INFEASIBLE / NO_PLAN_WITHIN_BUDGET).

All arithmetic is exact (`fractions.Fraction`); no floating threshold
decisions. Operation models (ideal vs randomized-counts) are strictly
separate; certificates never mix models.
"""