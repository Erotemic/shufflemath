# Remaining closure proof assistance (e1d29f5)

Read `docs/planning/proof-strategies/2026-12-02-closure-after-e1d29f5.md`.
This guide supersedes earlier suggestions for already completed proofs; it
neither changes the active goal nor authorizes new scope exclusions.

From the repository root run:

```sh
python dev/inkling-hints/2026-12-02-closure/check_remaining_closure.py
```

The checker uses small finite state examples, exact rational arithmetic,
and existing compact Eulerian/Bernoulli-Laplace arithmetic. It does not
enumerate Deck 99. It tests the proposed constructions independently, not
Lean compilation or theorem validity in general. No production files are
changed by this additive overlay. Reconcile with live HEAD; skip completed
work and run canonical Lean verification locally.
