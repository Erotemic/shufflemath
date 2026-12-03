# Measuring a human shuffle

Last updated: 2026-11-28. See [the literature review](literature.md) for
prior empirical studies, mathematical models, and the novelty boundary.

## Priority decision (2026-11-28)

The primary empirical objective is to measure **physical operation costs
and feasibility** for a time-optimal shuffling protocol, using existing
shuffle models rather than developing a new personal model from scratch.
Follow [experimental_plan.md](experimental_plan.md) for the active
stopwatch-based experiment, operation definitions, practice controls,
optimization pipeline, and criteria for stopping data collection. No card
markers, photography, or new shuffle-quality dataset are required for that
experiment.

The detailed order-capture and fitting protocol below is preserved as
**optional follow-on research**. Only activate it if prior models or data
are inadequate for a consequential decision, or if a new empirical study
is explicitly desired. Use section 5 for background on timing, but prefer
the active experimental plan's lighter collection schedule. None of these
sections reports measurements already made or establishes an empirical
full-deck TV guarantee.

The [deep literature record](related_work/2026-11-28-deep-literature-notes.md) and [finite model implications](related_work/2026-11-28-finite-model-implications.md) retain the expanded bibliography and provide model-specific finite bounds or explicitly identified limitations. They also derive a randomized-size cross-pile cut candidate. In the timing-first study record its random-size selection, counting/handling overhead, failures and total duration; no card-ID capture is needed. Practice and fatigue should still be recorded as described below, and the optional photography apparatus remains available only if warranted by a later modeling decision.

## 1. Optional: collect complete card orders with photographs

Young (2025), sections 3.1--3.3, demonstrates a useful precedent: unique
ArUco markers attached to cards, a fixed overhead camera, a known grid
layout, and OpenCV extraction of the permutation. Our proposed adaptation
uses removable face markers on sleeved cards and tests overlapping rows.

### Physical setup

- Give every physical card a unique ID, including copies with identical
  faces. For the Commander example use IDs 0--98 for the shuffled 99 cards;
  keep the commander separate. The procedure itself is parameterized by N.
- Print a small high-contrast marker on thin, matte paper and place it on
  the face side inside each opaque sleeve. Avoid adhesives on valuable
  cards, exposed marks on backs, or differences in inserts that make cards
  distinguishable during shuffling. Record the sleeve type and insert stock;
  the inserts may change thickness, friction, or flexibility.
- Pilot ten cards before making the full set. Start with a 20--25 mm marker
  and adjust to the camera resolution, lighting, and available space. This
  is a starting design choice, not a validated minimum marker size.
- Mount the phone or camera above a well-lit, matte surface. Put row and
  column guides on the playmat. Start with a non-overlapping grid. If space
  is limiting, test overlapping rows with each marker at the exposed edge;
  preserve the entire black border and surrounding white margin. Do not
  sacrifice recognition reliability for a compact layout.
- Fix the order convention: first row left-to-right, second row left-to-right,
  and so on. Mark the first slot and row boundaries. A 99-card layout can
  have a short final row. Record the actual occupied slots, not merely the
  set of marker IDs. Multiple photographs with explicit row IDs are fine.
- Use the normal physical shuffling surface and technique. Do not infer
  results for unmarked cards until the effects of inserts and sleeves have
  been checked, at least qualitatively and with paired timing trials.

### Shuffle, spread, photograph, repeat

1. Record the initial top-to-bottom order. It need not be sorted.
2. Shuffle face-down, naturally. Do not deliberately aim at a target
   interleaving statistic. Record the active operation time separately.
3. Lay the cards face-up in the prescribed order, dealing from the top.
4. Photograph and decode all expected IDs. Require exactly one observation
   per expected ID and slot. Review a numbered overlay; a complete ID set
   alone does not guarantee a correct order.
5. Retake the photo if recognition or slot assignment fails. Preserve
   the original image and failure record. Do not reshuffle simply to get a
   more successful-looking permutation.
6. Restore the exact photographed order: pick up the last slot first,
   turning that card face-down onto an empty stack, then collect the
   preceding cards in reverse slot order, face-down on top of that stack.
   Validate this reassembly procedure in the pilot. The next shuffle must
   start from the recorded order, not its reversal.
7. Repeat. Previous photographs already establish the initial permutation
   for each following single-shuffle trial. There is no need to restore the
   sorted deck between trials. Scan again before a shuffle if order may
   have changed during handling, resetting, or transfer.

A separate calibration run should compare repeated captures of the same
layout and known deliberately arranged orders. Missing, duplicate, unknown,
misread, rotated, or ambiguous markers and row-assignment errors are
measurement failures, not evidence of physical mixing. Keep failure rates
and human corrections. Video of a few representative trials can validate
both the order convention and cut inference.

For many observations, save raw images locally and perform recognition in
batches, provided failed scans can be corrected before the deck is collected.
A live completeness/ordering check is useful; detailed shuffle-quality
feedback should remain hidden during baseline collection.

## 2. Recover a single shuffle from consecutive photographs

Use zero-based positions and top-to-bottom orders. Let `B` and `A` be the
before and after ID lists, both permutations of the same `n` distinct cards.
Define

```
q[j] = position in A of B[j]       # old position -> new position
wpos[i] = position in B of A[i]   # new position -> old position
```

The functions `q` and `wpos` are inverses. A forward, order-preserving
riffle with a contiguous initial cut after `k` cards preserves the order of
old positions `[0,k)` and `[k,n)` separately. Therefore `q` can descend
only at the cut boundary. For `0 < k < n`:

- Exactly one descent `q[j] > q[j+1]`: the only compatible cut is
  `k = j+1`. Check compatibility explicitly, then decode the source word
  in new-position order by `wpos[i] < k` (top packet) versus `>= k`
  (bottom packet).
- No descents: the permutation is the identity. Every cut is compatible,
  including degenerate cuts if allowed. The cut and source word are not
  identifiable without additional observations; retain this ambiguity.
- More than one descent: no single ordinary two-packet riffle produces
  this permutation. Flag for review. A deliberate rotation, extra cut,
  reversal, handling error, or a non-order-preserving mash might explain
  it; do not silently drop it or force a best-fit cut.

A known observed cut is preferable to inference and can detect errors. In
particular, the inference uses **descents of the inverse of the after-order
list**, not descents of the list itself. For example, with old positions
`0..5` and after-order `[0,3,1,4,2,5]`, the inverse is
`[0,2,4,1,3,5]`, so the unique cut is `k=3` and the source word is `LRLRLR`.
Record which original packet was in which hand if physical hand asymmetry
matters; top/bottom labels alone cannot identify handedness.

For a continuous run of several shuffles, the before/after pair gives only
the composite relative permutation, not its intermediate cuts or words.
Do not apply the single-riffle inverse test to a composite run.

## 3. Measurements and derived statistics

| Measurement | How to record or derive it | Purpose |
|---|---|---|
| Cut size/ratio | Observed cut or uniquely inferred cut; retain ambiguity | Separate cut imbalance from interleaving behavior |
| Full source word | Decode from a compatible single-shuffle relative permutation | Fit clumpy/dealer models, test dependence |
| Run lengths, switches | Derive from source word | Quantify clumping and fine alternation |
| Prefix/suffix and untouched cards | Record leading/trailing source runs, exact position retention, and persistent identity retention separately | Find systematic endpoint defects |
| Out-of-model events | Keep all valid permutations, including ones incompatible with a two-packet riffle; annotate physical errors | Estimate how often simple kernels miss real operations |
| Relative permutation | Preserve every observed old-to-new or new-to-old map with explicit convention | Reanalysis, position transitions, mixing diagnostics |
| Adjacent pair survival | Fraction of previous-order neighbors still adjacent, defining oriented versus unordered adjacency explicitly | Local order retention |
| Descents/rising sequences | Specify permutation versus inverse convention, compare with simulations in the same convention | Compare with classical riffle theory |
| Timing | Start/end of actual physical action; exclude photography and transcription | Operation-specific cost model |
| Cumulative practice | Total prior shuffles (including unmeasured practice, if known), session/trial number, technique changes | Learning and fatigue |

A terminal run of a single packet source is not necessarily a sequence of
cards that remained at their original positions. Distinguish packet
exhaustion, position retention, and physically observed untouched regions.
Also distinguish cut imbalance from clumping.

For a uniform interleaving **conditional on cut size** `k`, the expected
number of switches is `2*k*(n-k)/n` (for `n>=2`). This follows by computing
the probability of opposite labels at each adjacent pair of positions.
For the unconditional fair GSR source word, the mean is `(n-1)/2`.
Use the conditional baseline if packet sizes are fixed by the experiment.

For a uniform permutation with `n>=2`, any two specified cards have
probability `2/n` of unordered adjacency, or `1/n` of adjacency in a
specified orientation. Normalize by the number of original neighbor
pairs, and compare to the appropriate definition. Use a uniform-permutation
simulation when diagnostics are more complicated than these simple means.

## 4. Separate collection modes and practice effects

Use different modes; an instrumented shuffle with a pause for scanning may
not have the same law or elapsed time as continuous natural shuffling.

| Mode | Procedure | Use |
|---|---|---|
| Single-shuffle | Photograph before and after every shuffle | Local kernel, cut and word models |
| Continuous | Photograph before and after a block of 5--10 natural riffles | Cumulative effects, realistic speed, validation of model composition |
| Practice | Deliberate technique exercises, logged separately | Learning curves and intentional changes |
| Protocol | Execute the full multi-pile operation sequence | End-to-end cost and practical feasibility |
| Calibration | Known orders, reassembly tests, paired insert/sleeve tests | Instrument error and apparatus effects |

### Proposed pilot (not a powered final study)

First test the camera with ten marked cards; then attempt ten natural
single shuffles at a comfortable size. Measure time spent capturing the
order as well as active shuffle time, to decide whether the apparatus is
worth scaling up.

For a baseline personal dataset, try working pile sizes 30, 50, and 75
(or replace an uncomfortable size before committing to the design). A
balanced six-session block order is:

| Session | Block 1 | Block 2 | Block 3 |
|---|---:|---:|---:|
| 1 | 30 | 50 | 75 |
| 2 | 75 | 30 | 50 |
| 3 | 50 | 75 | 30 |
| 4 | 75 | 50 | 30 |
| 5 | 30 | 75 | 50 |
| 6 | 50 | 30 | 75 |

Four measured single shuffles per block yield 72 observations, 24 at each
size; this is a pilot, not a sufficient sample for proving a human TV
bound. Randomize the assignment of these six orders to session dates if
practical. Record warm-ups and practice outside the experiment as well.
Keep technique and apparatus fixed within a condition and record changes.
Add continuous-run observations at representative sizes, interleaved or
counterbalanced with the instrumented blocks. Only test 99 cards as one
working pile if that is physically feasible. The project should measure
the constraint, not force a deck size beyond the user's comfort.

The practice effect is not removable by randomization alone in a personal
longitudinal study. Counterbalancing reduces confounding with pile size
and within-session order. Track experience, day/session, breaks, fatigue,
prior block, and whether technique or feedback changed. Model these as
covariates or stratify early versus late sessions. Avoid causal claims
about practice without a suitable design; progress may be confounded with
fatigue, card wear, or changes in technique. If later studying feedback,
separate that intervention from baseline observations and predefine its
start; do not silently pool the two regimes.

## 5. Measure costs independently of the recognition overhead

Start timing with a squared deck/piles and stop with the required squared
output, using the same definition each time. Exclude photo/scan time; report
that separately as experiment overhead. A phone video or timestamped start
and stop input can provide duration. For multi-step protocols include
setup, recombination, cuts, selecting cards, squaring, and transitions
between operations. Retain failures and retries, including their cost.

Suggested timing pilot:

- 20 natural local shuffles at each feasible size (may reuse the timed
  single/continuous trials where the time definitions agree).
- 10 large-deck splits and 20 recombine/cut/resplit operations.
- 20 deterministic contiguous-block exchanges and 10 independently
  uniform subset exchanges, recording how the latter's randomness is
  actually obtained (including any auxiliary randomization or sorting).
- 10 complete runs of a candidate protocol, preserving operation sequence
  and pile sizes.

A deterministic cut and resplit is not the uniform subset-exchange kernel
in our terminal-only theorem. Keep these as separate operations in both the
cost table and model. Do not treat a uniform selection as a zero-cost
oracle or use a certificate for it to claim a deterministic cut mixes
identically. Report time distributions, not just the best run. Compare
costs under compatible accuracy targets and actual feasible operations.

## 6. Fit the model, not an empirical full-deck TV score

Begin with fair GSR as a reference, then consider biased independent words,
a symmetric geometric source-word model, asymmetric or position-dependent
transitions, and explicit tails or non-riffle failures. Use the forward
word convention in [literature.md](literature.md).

For the symmetric geometric model with fair initial source and unconditional
cut derived from the word, write `alpha` for the probability of switching
sources (`p = 1-alpha` in Jonasson--Morris). The log-likelihood for independent
complete words depends on the total switches and non-switches; the MLE is

```
alpha_hat = total_switches / total_adjacent_pairs
```

for positive denominator. The number of switches has a binomial law under
this model; use the complete raw words to test assumptions beyond switch
counts. If the cut is fixed or independently sampled and then conditioned
upon, normalize the Markov-word probability over words with the observed
label counts; do not use the unconditional likelihood or MLE blindly.
A dynamic program over counts and last source can compute the normalization.
For ambiguous cuts or unobserved words, use the sum of probabilities of
all compatible explanations or report a separate unresolved stratum.

Compare predictions against held-out sessions or complete trajectories
with the same starting orders, pile sizes, cut rules, sample sizes, and
capture convention. Examine switch counts, run length histograms, early/late
behavior, lag correlations, identity retention, and distributions of
permutation statistics. A single fitted parameter is not automatically
adequate. A parametric bootstrap for goodness-of-fit should simulate whole
words/trajectories and repeat the fitting procedure; a naive chi-square
reference with sparse cells and fitted parameters can mislead. Report
out-of-model and missing-observation rates. Do not assume thousands of card
positions in a few trials constitute thousands of independent shuffles;
use session/trajectory-level resampling or dependence-aware analysis and
report limitations when too few independent sessions exist.

### Distinguish marginal diagnostics from full-deck mixing

Let `P` be the law on `S_n`, `U` uniform there, and `P_j` the marginal law
of the position of card `j`. Then by TV contraction under projection,

```
max_j TV(P_j, UniformPositions) <= TV(P, U).
```

The average marginal TV is also a lower bound for the population full-deck
TV, not an upper bound. Uniform marginals do not imply a uniform permutation:
choose a cyclic rotation of a fixed deck uniformly. Every card's position
is uniform, but the distribution has only `n` outcomes and full-deck TV is
`1 - n/n!` (for `n>=1`).

For `R` observed positions of one card, the empirical law has support at
most `min(R,n)`, so its TV from uniform is at least
`1 - min(R,n)/n`. The corresponding empirical full-deck support bound is
`1 - min(R,n!)/n!`. Subtracting such a floor, as in a normalized marginal
score, does not give a TV estimate for the population law. Even an iid
uniform sample may repeat positions and fail to attain the floor. Compare
empirical scores to simulations under the same sample size, label them as
diagnostics, and do not infer a full-deck upper bound from them or from
non-rejection of a statistical test.

### Uncertainty and mathematical certificates

Retain the original policy of starting with uncertainty intervals, rather
than overfitting a small sample. The following numbers are illustrative
only, not measurements:

```
working size: 45--50
same-source transition probability: 0.55--0.65
untouched tail: 0--4 cards with high probability
local shuffle time: 0.9--1.2 s
repartition time: 3.5--4.5 s
```

Compute a robust bound over the whole plausible parameter region (not just
its endpoints unless justified) and distinguish the coverage of a fitted
interval from a deterministic bound under the model. If an explicit
row-TV discrepancy bound between the physical and modeled kernel is
available, the existing perturbation machinery can propagate it through
a schedule. Fitted parameter uncertainty and held-out summary agreement
alone do not establish that discrepancy bound. Correlations across
shuffles can invalidate independent composition; use a suitable conditional
or augmented-state model or conditional error bounds instead.

## 7. Deferred tooling and data schema (optional permutation study)

**Status update (December 2026 — task 7 landed):** the timing/session schema
is now landed and implemented — `experiments/timing_schema.py` (versioned
schema v1 + strict validator + TSV/CSV round-trip + clearly-labeled synthetic
fixtures) and `experiments/timing_analysis.py` (per-action cost, session
roll-up, protocol-level predictions, feasibility flags, uncertainty bounds,
Markdown/JSON report + `--report`/`--json` CLI), plus `docs/timing_study.md`
(instructions + input path for real data). Tests:
`tests/test_timing_schema.py` (20), `tests/test_timing_analysis.py` (7).
The data-collection itself remains an external human input — the validator is
wired and ready for it; no real timing data is fabricated.

**Optional permutation study (deferred, not the production path):** these are
proposed implementation tasks for the optional permutation study,
not prerequisites for the timing experiment and not existing tools. If the
optional study is activated, keep its deliverables small and independently
testable:

- A printable unique-marker generator with ID manifest, known dimensions,
  quiet margins, and an optional overlapping-layout guide. Use a supported
  OpenCV dictionary and pin the library version.
- A photo-to-order CLI: locate markers, assign to calibrated slots, validate
  exact ID/slot sets, overlay the detected order, allow explicit corrections,
  and export the order. Do not sort globally by raw `y` then `x` without
  row grouping/rectification; mild camera tilt can scramble rows. Test
  perspective, partial occlusion, glare, shuffled layouts, missing markers,
  duplicated IDs, and deliberate order reversals.
- An analysis CLI for relative permutations, cut inference, source words,
  diagnostics, simulation baselines, model fitting, and cost summaries.
  Keep raw capture separate from derived data, with versioned transforms.

A proposed JSONL trial record (schematic, not an observation):

```
{
  "schema_version": 1,
  "participant_id": "self",
  "session_id": "session-001",
  "trial_index": 1,
  "mode": "single_shuffle",
  "technique": "sleeved_mash",
  "deck_config_id": "deck-config-001",
  "n": 50,
  "operation_count": 1,
  "cumulative_practice_count": null,
  "elapsed_operation_s": null,
  "elapsed_capture_s": null,
  "before_ids": null,
  "after_ids": null,
  "observed_cut": null,
  "inferred_cut": null,
  "source_word": null,
  "capture_status": "pending",
  "image_paths": [],
  "notes": []
}
```

Actual accepted trials must include complete before/after ID orders for the
captured state, with explicit nulls for unknown optional fields. `n` is the
working size; a deck configuration manifest should record the full set of
IDs, card/sleeve/insert details, and layout. Multi-pile runs require a
sequence of operation records including pile capacities, split/concatenation
order, timing, and known/random selection mechanism. Distinguish observed
from inferred fields, physical outcomes from capture failures, and
unmeasured practice from zero practice. Retain the raw order and image
links even when a derived word is invalid or ambiguous. Add reproducible
simulation seeds and analysis versions to derived reports.

## 8. Data ethics / public tool

For self-measurement, prefer local storage and crop out unnecessary personal
information. Use opaque sleeves and remove identifying markers before using
cards in ordinary play if they change handling or make cards distinguishable.
If observations are collected from other players, make upload opt-in,
minimize identifying information, obtain explicit consent for retaining or
sharing images/video, allow withdrawal according to the stated protocol,
and publish the measurement methods and metadata schema. Do not redistribute
prior datasets without checking reuse terms. Search for Cope's raw source
words and other existing data before asking people to repeat old studies.

The objective is reproducible evidence for the physical kernel and cost
models. No empirical observations are claimed by this document, and no
model-derived mixing bound should be labeled a measured human guarantee.
