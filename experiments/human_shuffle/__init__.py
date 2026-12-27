"""Human-time-optimal physical shuffle planner (goal 2026-12-15).

Modules:
  * :mod:`~.probability` — GSR permutation masses, likelihoods and product bounds;
  * :mod:`~.observations` — uniform allocations and partial observation bounds;
  * :mod:`~.draws` and :mod:`~.output_piles` — ordered-prefix planners;
  * :mod:`~.packets` — conditional tests using complete recorded source words;
  * :mod:`~.schedule` — parallel timing for a validated script;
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
  * :mod:`~.projection_impact` — practical-impact evaluation of the
    single-/two-card projection boxes (increment 5): exact data-processing
    chain, order-1 vs order-2 strength, and the deck-size scaling trend;
  * :mod:`~.planner` — incumbent/lower-bound orchestration and result
    statuses (OPTIMAL / BOUNDED / INFEASIBLE / NO_PLAN_WITHIN_BUDGET).

Some searches use floating point to select candidates. Certificates state
their arithmetic and model. Fixed-script lower bounds do not apply to
randomized count tables.
"""
