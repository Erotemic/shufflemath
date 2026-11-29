# Follow-up to the November 28 literature-informed goal

Read `docs/planning/proof-strategies/2026-11-28-followup-after-2a0b4d5.md` for the main handoff. It is an additive strategy document based on snapshot `2a0b4d53843e`; it does not replace the active goal or modify canonical code.

Run from the repository root:

```sh
python dev/inkling-hints/2026-11-28-followup/check_inverse_projection.py
```

The script depends only on Python's standard library and the existing sibling `2026-11-28-literature/check_new_math.py`. It verifies a finite inverse stable-sort prefix/suffix projection bound using small-deck exhaustive exact checks, and the bounded 99-card one-random-size-cut sufficient-bound optimization using compact exact scalar arithmetic. It does not enumerate `Deck 99`. The resulting 66-riffle witness is a proposed certificate pending the Lean operational and projection bridges; not a compiled theorem or a claim of actual-TV optimality.
