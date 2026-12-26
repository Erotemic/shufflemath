# Human-time shuffle planner — worked example (H6)

Date: 2026-12-15. Goal: `docs/planning/goals/2026-12-15-human-time-optimal-shuffling.md`.

This report walks through the full user-facing workflow with **synthetic,
clearly labeled** data: timing store → derived profile → plan with exact
rational evidence. All outputs below were produced by the commands shown,
unmodified, on this date.

## Step 1 — timing store (input)

Raw observations live in the v1 timing store
(`experiments/timing_schema.py`, TSV/CSV). Example session (all rows carry
`SYNTHETIC EXAMPLE` notes — these are **not** real measurements):

- block 1 is a **warm-up block** (the estimator excludes `block_order = 1`),
- blocks 2–3 hold three `local` riffle attempts on a 50-card deck
  (6.0 s, 7.5 s, 6.5 s) and two `cut_resplit` attempts (2.5 s, 3.0 s),
- one failed attempt (`completed_count = 0`) that the estimator must ignore.

## Step 2 — derive a profile (H6 estimator)

```bash
python3 experiments/human_shuffle_profile_from_timing.py \
    --rows timing.tsv \
    --name example_human \
    --source-note "Synthetic example timing store (clearly labeled); warm-up block excluded" \
    --max-riffle-cards 50 --max-storage-piles 25 \
    --technique natural-table \
    --out profile.json
```

Derived profile (actual output):

```json
{
 "schema_version": 1,
 "name": "example_human",
 "provenance": "estimate",
 "provenance_notes": "timing source: Synthetic example timing store (clearly labeled); warm-up block excluded; riffle <- local: median of 3 attempts, measured deck sizes [50]; cut <- cut_resplit: median of 2 attempts, measured deck sizes [50]; estimates: median per-attempt seconds rounded up to 1/60 s; first block per session excluded as warm-up; successes only",
 "max_riffle_cards": 50,
 "max_storage_piles": 25,
 "max_stack_cards": null,
 "costs_constant": { "cut": "11/4", "riffle": "13/2" },
 "costs_formula": {},
 "objective": "fixed_seconds",
 "randomized_counts_enabled": false,
 "notes": ""
}
```

Reading the numbers: riffle median {6.0, 7.5, 6.5} = 6.5 s = `13/2`; cut
median {2.5, 3.0} = 2.75 s = `11/4`. The failed attempt and the warm-up
block are excluded; the mapping is the declared conservative one
(`local` → `riffle`, `cut_resplit` → `cut`); `uniform_swap`/`protocol`
rows are deliberately unmapped and would be rejected. Physical-capability
limits (`max_riffle_cards`, `max_storage_piles`) are **operator
declarations** — the timing store does not record them, so they are
required flags, never guessed.

## Step 3 — plan (H4 CLI)

Exact small-deck optimum (`--exact-max-n` defaults to 5, so n=4 is proved
OPTIMAL by Dijkstra over the full declared grammar):

```bash
python3 experiments/human_shuffle_plan.py --n 4 --epsilon 1/100 \
    --profile profile.json --output instructions
```

```text
status: OPTIMAL  (model=ideal, n=4, eps=1/100)
profile: example_human [estimate]
cost: 91/2 s (~45.500s)
TV upper bound: 9557/1048576 (~0.00911426544); threshold 1/100
lower bound: 91/2 s (exact oracle); gap 0
instructions:
    1. riffle(0, 1) [GSR x1 on pile of 4] (+6.5s; total 6.5s)
    2. riffle(0, 1) [GSR x1 on pile of 4] (+6.5s; total 13s)
    3. riffle(0, 1) [GSR x1 on pile of 4] (+6.5s; total 19.5s)
    4. riffle(0, 1) [GSR x1 on pile of 4] (+6.5s; total 26s)
    5. riffle(0, 1) [GSR x1 on pile of 4] (+6.5s; total 32.5s)
    6. riffle(0, 1) [GSR x1 on pile of 4] (+6.5s; total 39s)
    7. riffle(0, 1) [GSR x1 on pile of 4] (+6.5s; total 45.5s)
  Total: 45.5s (exact 91/2)
note: complete Dijkstra over the declared grammar; the first feasible pop is the global optimum
```

Exit code 0. Note the profile's slow riffle changes the answer: seven
single passes at 6.5 s beat one 13-pass round here because the price is
per pass, not per round.

Large deck (beyond the exact oracle — a BOUNDED incumbent, **not**
closure):

```bash
python3 experiments/human_shuffle_plan.py --n 50 --epsilon 1/100 \
    --profile profile.json --output instructions
```

```text
status: BOUNDED  (model=ideal, n=50, eps=1/100)
profile: example_human [estimate]
cost: 299/2 s (~149.500s)
TV upper bound: 7203/1000000 (~0.007203); threshold 1/100
lower bound: 65/2 s (support knapsack (ideal model)); gap 117
instructions:
    1. riffle(0, 23) [GSR x23 on pile of 50] (+149.5s; total 149.5s)
  Total: 149.5s (exact 299/2)
note: routing certificate: model=ideal sizes_p=1 r=23 macros=1 riffles=23 q=0.999853979
note: incumbent is a feasible upper bound; the gap to the lower bound is unresolved search, not closure
```

Exit code 1 (BOUNDED). The gap is reported honestly: the support-knapsack
lower bound only proves 32.5 s; nothing cheaper than 149.5 s has been
excluded.

The outputs above are from 2026-12-15. Since 2026-12-25 `--output instructions` also prints the time by kind of handling, X = U/L, what the
plan and the lower bound rest on (Lean, a paper proof with a computation, or a computation), and the steps in words. For 52 cards at 1/100
with `examples/profiles/reference_constant_time.json`:

```text
cost: 83 s (~83.000s)
time by kind: riffle 69 s (83%), cut 6 s (7%), stack 6 s (7%), carry 2 s (2%)
X = 2.77: no legal shuffle is more than X times faster
the plan rests on: paper proof + Python in doubles, padded; not in Lean
    2. Riffle pile 1 (50 cards) 6 times. (+18 s, 20 s so far)
    3. Redeal the piles in packets, without shuffling. (+5 s, 25 s so far)
         Pile 1, from the top: 48 to new pile 1, 2 to new pile 2.
```

## Reading the status vocabulary

- `OPTIMAL` (exit 0): feasible incumbent **and** an exclusion certificate
  for every cheaper legal plan in the declared grammar/model.
- `BOUNDED` (exit 1): feasible incumbent with an exact TV upper bound;
  cheaper plans are *not* excluded.
- `NO_PLAN_WITHIN_BUDGET` (exit 2): no plan in the searched domain
  certified; this is a statement about the grammar/search, not the model.

All costs and TV bounds are exact rationals; floats in parentheses are
convenience only. The two operation models (`ideal`, `randomized_counts`)
produce separate certificates and are never mixed.

## Riffles that fail (H5)

`--riffle-fault 1/20` plans for riffles that do nothing with probability 1/20, independently, still
take their time and are not noticed. The certificate is the one of the ideal planner with every pile's
law averaged over the passes that work (`experiments/human_shuffle/faulty.py`); probability 0 gives the
ideal plan. Lean: `Shufflemath/HumanTime/Faulty.lean`. If failures are noticed and repeated,
run the ideal plan; a riffle then costs `1 / (1 - fault)` times as much on average.

## Clumpy riffles

`--riffle-stay 7/10` plans for riffles in which the next card comes from the same packet as the last one with probability 7/10
(1/2 is a perfect riffle). Up to 7 cards the plan uses the exact law, above that a bound by coupling that is far from tight and takes up to
a few minutes (`experiments/human_shuffle/clumpy_plans.py`).

## Provenance discipline

Everything above is synthetic: the timing rows say so in their notes, and
the derived profile carries `provenance: estimate` with the full derivation
in `provenance_notes`. No human measurement is fabricated anywhere in this
repository; measured profiles must cite the timing store that produced
them.