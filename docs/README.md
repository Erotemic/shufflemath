# The documents: what is current, what is history

**Read these.** For what the theorems say, open [`Shufflemath/Definitions.lean`](../Shufflemath/Definitions.lean) and [`Shufflemath/MainResults.lean`](../Shufflemath/MainResults.lean).

| Document | What |
|---|---|
| [GOAL.md](GOAL.md) | what the project is after and when it is done |
| [how-to-shuffle.md](how-to-shuffle.md) | the advice for players, on one page |
| [big-piles.md](big-piles.md) | whole piles up to 1000 cards and short draws from any size |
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
| `python3 -m experiments.human_shuffle.even_piles` | [101 to 1000 cards without fillers](big-piles.md#without-fillers), paper proof and exact Python |
| `python3 -m experiments.human_shuffle.output_piles` | [several ordered outputs and parallel play](big-piles.md#if-you-need-100-cards-from-500), paper proof and Python |
| `python3 -m experiments.human_shuffle.packets` | [Complete source words](planning/proof-strategies/2026-12-27-packets.md), independent replay and held-out tests of whole runs |
| `python3 -m experiments.human_shuffle.draws` | [short ordered draws](big-piles.md#if-you-only-need-a-few-cards) and [recursive pools](big-piles.md#seven-or-25-draws-from-any-size-pile), paper proof and exact Python |
| `experiments/human_shuffle_profile_from_timing.py`, `experiments/timing_*.py`, `experiments/quality_data.py` | current: from measurements to a price profile |
| `dev/human_shuffle_planner/*_numbers.py`, `headline_table.py`, `export_catalogue.lean` | current: the numbers Lean checks and the tables |
| the other files in `dev/human_shuffle_planner/` | probes and evidence for the paper proofs |
| the other files in `experiments/` | earlier campaigns; their tests still run in the gate |
| `dev/*-hints/`, `dev/acceptance*`, `dev/operator_acceptance*` | history |

## Using the mathematics without running a search

In Lean, import `Shufflemath.Observation` for TV of mapped distributions.
For two observed marginals, `Shufflemath.Marginals` gives a lower bound
by intersections and a way to construct another law with the same marginals.
`Shufflemath.HumanTime.Sampling` gives uniform sample counts. Use
`Script.Plays.tv_ge_of_draw_count` in `Shufflemath.HumanTime.FewCuts`
to turn any forced count event into a TV lower bound.
`Shufflemath.HumanTime.Overlap` proves the exchange identity and bounds a
given script. Only `Shufflemath.HumanTime.AnswerOverlap` adds the numerical
witnesses for the planner and the cost check. For a different physical
deal, `PilePlans.Fits.reaches_of_powers` in `Shufflemath.HumanTime.RatedDeal`
accepts a mixing bound on the table and checks independent counts of
cuts, stacks and carries. See [results](results.md).

For error estimates through a final batch, `HumanTime.MomentTensor`
combines squared norm bounds for independent kernels with correlated
inputs. `HumanTime.MomentTransport` applies such a bound to tests
after a change of packet order. The Commander application is
`HumanTime.DampedSwaps` in the same `Shufflemath` library.

The Python modules below are in [experiments/human_shuffle](../experiments/human_shuffle/).

| Task | API |
|---|---|
| Compute the mass of an order from its inverse descent count | `probability.gsr_weights`, `probability.likelihoods` |
| Follow one named card through any number of passes | `probability.position_counts` |
| Bound repeated deals with equal row and column margins [in rational arithmetic](planning/proof-strategies/2026-12-27-repeated-routes.md) | `repeated_routes.repeated_chi2` |
| Bound the first one or two output piles [jointly](planning/proof-strategies/2026-12-27-colored-draws.md) | `colored_draws.draw_certificate` |
| Search fixed packet sizes and compile the steps | `output_piles.balanced_outputs`, `output_piles.balanced_actions` |
| Bound independent errors after an observation | `probability.independent_chi2`, `observations.common_pass_bound` |
| [Bound the middle error after the last riffles](planning/proof-strategies/2026-12-27-packet-damping.md) | `packet_damping.middle_error`, `two_halves.damped_packet_plan` |
| [Count prefix hits after any number of riffles](planning/proof-strategies/2026-12-27-two-swap-floor.md#how-many-cards-return-to-a) | `probability.prefix_hits` |
| [Count prefix hits and a named card's position jointly](planning/proof-strategies/2026-12-27-two-swap-floor.md#choosing-a-card-after-counting-returns) | `prefix_positions.prefix_position_counts` |
| [Check for bias in repeated complete runs](planning/proof-strategies/2026-12-27-packets.md#test-a-whole-routine-on-fresh-runs) | `packets.run_orders`, `holdout.held_out`, `probability.neighbour_tail` |
| [Retain the order sent to one pile](planning/proof-strategies/2026-12-27-packet-damping.md#keeping-the-order-in-just-one-destination) | `packet_moments.packet_moment(..., ordered=True)`, `packet_damping.marginal_middle_error` |
| [Count paired orders by descents and packet membership](planning/proof-strategies/2026-12-27-packet-moments.md) | `packet_moments.packet_pair_counts`, `packet_moments.packet_moment` |
| Compute or sample joint source counts with given margins | `observations.table_probability`, `observations.sample_table` |
| Compile counts into handling steps and check capacity and cost | `actions.packet_actions`, `actions.interpret` |
| Drop irrelevant riffles and try merging reserves | `actions.prefix_actions`, `output_piles.project_prefix` |
| [Bound cuts](planning/proof-strategies/2026-12-27-cut-obstructions.md) for any ordered draws or the whole deck | `cut_obstructions.allocation_cuts` |
| Test two cuts with a pass budget or four cuts with arbitrary mixing | `cut_obstructions.two_cut_pass_floor`, `cut_obstructions.four_cut_tv_floor` |
| Exclude a pass budget under a batch limit | `bounds.interaction_tv_floor`, `bounds.interaction_passes` |
| Assign independent piles between handling steps and check a proposed schedule | `schedule.schedule`, `lean_check.check(..., parallel=..., handoff=...)` |

For example, `gsr_weights(50, 11)[d]` gives the number of orders in class d and
the numerator of the probability of **each** such order, with denominator
2⁵⁵⁰. `likelihoods(50, 11)[d]` replaces the numerator with its exact likelihood
ratio to a uniform order. These functions take neither timing profiles nor
physical scripts. Existing imports from `routing` for arithmetic helpers remain valid.
