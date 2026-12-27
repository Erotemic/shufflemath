# The documents: what is current, what is history

**Read these.** For what the theorems say, open [`Shufflemath/Definitions.lean`](../Shufflemath/Definitions.lean) and [`Shufflemath/MainResults.lean`](../Shufflemath/MainResults.lean).

| Document | What |
|---|---|
| [GOAL.md](GOAL.md) | what the project is after and when it is done |
| [how-to-shuffle.md](how-to-shuffle.md) | the advice for players, on one page |
| [big-piles.md](big-piles.md) | the same for piles of up to 1000 cards |
| [results.md](results.md) | the theorems, what was known, what goes further |
| [planning/human-time-planner-ledger.md](planning/human-time-planner-ledger.md) | all numbers, the milestones, the open tasks |
| [literature.md](literature.md), [related_work/](related_work/) | the sources |
| [problem.md](problem.md) | the problem statement |
| [measurement.md](measurement.md), [experimental_plan.md](experimental_plan.md), [timing_study.md](timing_study.md) | how to measure real people; nothing has been measured yet |
| [study_course.md](study_course.md), [popular_communication.md](popular_communication.md) | explaining it |
| [standards/](standards/) | rules for agents working here |

**Proofs on paper behind the planner's plans and the Lean files** are in `planning/proof-strategies/`, the files dated 2026-12-22 to 2026-12-27 that the ledger links to.

**Everything else is history**: dated plans, reviews and hand-offs from earlier campaigns, kept as a record. Names of Lean files in them were updated when
the earlier library moved to `Earlier/`; the rest was not. If one of them disagrees with GOAL.md or the ledger, it is out of date.

## Scripts

| Path | State |
|---|---|
| `experiments/human_shuffle_plan.py`, `experiments/human_shuffle/` | current: the planner |
| `python3 -m experiments.human_shuffle.draws` | [short ordered draws](big-piles.md#if-you-only-need-a-few-cards), paper proof and exact Python |
| `experiments/human_shuffle_profile_from_timing.py`, `experiments/timing_*.py`, `experiments/quality_data.py` | current: from measurements to a price profile |
| `dev/human_shuffle_planner/*_numbers.py`, `headline_table.py`, `export_catalogue.lean` | current: the numbers Lean checks and the tables |
| the other files in `dev/human_shuffle_planner/` | probes and evidence for the paper proofs |
| the other files in `experiments/` | earlier campaigns; their tests still run in the gate |
| `dev/*-hints/`, `dev/acceptance*`, `dev/operator_acceptance*` | history |
