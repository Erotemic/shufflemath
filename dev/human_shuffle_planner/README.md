# Operator reference scaffold for human-time-optimal shuffle planning

Read the active goal and companion proof guide:

- `docs/planning/goals/2026-12-15-human-time-optimal-shuffling.md`
- `docs/planning/proof-strategies/2026-12-15-human-time-planner.md`

Run from repository root:

```sh
python dev/human_shuffle_planner/check_reference.py
```

This is a deliberately independent stdlib-only prototype and oracle, not a
new production optimizer. It checks literal small forward GSR, exact tiny
cost search, one-card marginals, ideal pair coupling, finite GSR
minorization and randomized contingency-table routing on small decks. It
also computes exact rational upper certificates and elapsed cost bounds
for synthetic large-deck examples. The saved `reference-check.log` is
actual output from running the checker at overlay creation.

The two models are different. Fixed routing uses only riffle randomness;
randomized counts require a legal independently priced random table
source. The support lower bound is for fixed deterministic routing only.
Neither 500-card witness has a matching lower bound. The reference is
provided to help the agent implement and *improve* the actual planner, not
to establish completion or enforce its particular loose construction.

`profiles.synthetic.json` sketches size-dependent and constant-cost inputs;
production schema and CLI are still to be implemented. These are invented
illustrative timings, not human measurements or recommendations.
