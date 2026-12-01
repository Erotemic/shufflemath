# Final distribution bridge checks (review of 2db17e2)

Read `docs/planning/proof-strategies/2026-12-01-final-bridges-after-2db17e2.md` first. This additive package proposes proof constructions for the remaining L5 and G5-G8 integration tasks, not a new goal or an authorization to defer core work.

From the repository root:

```sh
python dev/inkling-hints/2026-12-01-final-bridge/check_final_bridges.py
```

The checker uses only the Python standard library and exact rational weights. It checks pair marginal transport, the physical fixed-cut identities, random-size-cut mixture and finite terminal-shuffle comparisons, fair specializations, position/card transposition identities, and fixed-pair physical/allocation kernel rows. These examples enumerate small decks only. It also independently computes the 99-card scalar budgets using Eulerian descent counts, without enumerating permutations of 99 cards. These checks do not establish general Lean theorems or prove optimizer minimality. The proof sketches have not been compiled against the pinned Lean toolchain.

Expected output:

```
Pair marginal transports: 40; fixed-cut identities: 268; full physical mixture + terminal checks: 116; fair specializations: 58
Position/card transposition identities: 2775; kernel rows: 165; fixed-pair physical/alloc rows: 672
99-card grouped exact budgets: 68 riffles 0.000879077068289147; 66 riffles 0.000817193563441448
All exact checks passed (small finite models and grouped exact scalar arithmetic).
```
