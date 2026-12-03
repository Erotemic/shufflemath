# Timing study instructions (raw timing/session/protocol data)

The primary empirical objective is to measure **physical operation costs and
feasibility** for a time-optimal shuffling protocol. See
[experimental_plan.md](experimental_plan.md) for the full plan (phases A/B/C,
practice/fatigue controls, counterbalancing, stopping criteria). This document
is the operational quick-start for collecting and analyzing that data.

## Raw data format

One row per uninterrupted block or complete protocol. A session manifest
(deck/sleeve/surface/technique + notes) is recorded out-of-band. Columns are
defined in `experiments/timing_schema.py` (versioned as **schema v1**):

```
session_id,trial_index,block_order,action,technique,deck_config_id,N,pile_sizes,k,planned_count,completed_count,elapsed_s,success,retry_count,practice_before,break_before_s,protocol_id,notes
```

Validation is strict and loud: bad pile sums, negative fields, unknown actions,
and ambiguous rows (e.g. a `protocol` row without `protocol_id`) are rejected,
not silently coerced. See `experiments/timing_schema.py` for the validator.

## Keep raw and estimate separate

- **Raw observations** (`timing_*.tsv` / `.csv`): never edited after creation;
  these are the only evidence.
- **Derived estimates**: computed by `experiments/timing_analysis.py` (Markdown
  report / JSON) from the raw rows. Never edit the derived numbers by hand.

## Synthetic fixture (NOT a real measurement)

A clearly labeled synthetic fixture is available for tests and examples:

```bash
python3 -m experiments.timing_schema --write-synthetic synthetic_timing_example.tsv
python3 -m experiments.timing_analysis synthetic_timing_example.tsv --report
```

Every synthetic row's `notes` field carries the marker
`SYNTHETIC FIXTURE — not a real measurement`. Do not present these numbers as
real data.

## Input path for real data

1. Create a raw TSV (see schema above); validate before analysis:

   ```bash
   python3 -m experiments.timing_analysis timing_real_example.tsv
   ```

2. Inspect the report (per-action cost, session roll-ups, protocol-level
   prediction, feasibility flags, uncertainty bounds):

   ```bash
   python3 -m experiments.timing_analysis timing_real_example.tsv --report
   python3 -m experiments.timing_analysis timing_real_example.tsv --json
   ```

3. Keep the raw TSV in version control only if it contains no personal data;
   otherwise keep it local. Do not publish hand-authored estimates as raw.

## Validation rules (enforced)

- Pile sizes must be positive and sum to `N`.
- `completed_count ≤ planned_count`, `retry_count ≥ 0`, `elapsed_s ≥ 0`.
- `k` is required for `cut_resplit`/`block_swap`/`uniform_swap` (and must be
  `≥ 1` and `≤ min(pile_sizes)`), and is forbidden for `local`/`setup`/
  `finish`/`protocol`.
- `protocol_id` is required for `protocol` rows; otherwise the record is
  ambiguous and rejected.

## Known limitation

No human measurements are fabricated in this repository. All `timing_*.tsv`
files produced here are synthetic fixtures used for tests until real data is
collected; the optimizer's cost model must be fed hypothetical cost inputs
(and labeled as such) until a real study is done.
