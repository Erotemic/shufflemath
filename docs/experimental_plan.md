# Experimental plan: time-optimal physical deck shuffling

Decision date: 2026-11-28. Proposed protocol; no personal measurements have
been collected yet. This is the primary empirical plan. The more ambitious
permutation-capture and model-fitting protocol in [measurement.md](measurement.md)
is retained as optional research. See [literature.md](literature.md) for the
existing mathematical and empirical shuffle models.

## 1. Research objective and scope

Find the fastest feasible physical protocol for shuffling a deck of N cards
subject to a specified terminal randomness tolerance. The motivating instance
is a sleeved Commander deck with N=99 (commander set aside); the framework
should also handle other deck sizes, including large working collections.
We want to measure a person's *cost of performing operations*, not require
that person to build a new empirical model of how riffles randomize cards.

Separate three inputs:

1. **Operation semantics and mixing:** established shuffle models, finite
   bounds, and the Lean/Python results in this repository.
2. **Personal cost and feasibility:** elapsed times, feasible pile sizes,
   and practical failures or discomfort. These are the essential new data.
3. **Model uncertainty:** published alternative kernels and explicitly
   labeled hypothetical parameters. Personal permutation data are optional,
   and only worth collecting if existing models are insufficient for a
   decision we actually need to make.

For a protocol s with operations a_1,...,a_L, a first objective is

```
min_s E[elapsed_seconds(s)]
subject to B_M(s) <= epsilon, and s is physically feasible.
```

Here B_M is a certified upper bound on full-deck TV under a specified model M.
For uncertainty about the kernel, report results separately for different
models and, where computable, minimize time subject to the maximum bound over
a specified model family. If no meaningful finite bound is available for a
model, mark that scenario unqualified rather than calling the candidate
infeasible or passing it on the basis of simulation.

Report epsilon = 0.01 and 0.001 initially (also 0.05 as a sensitivity case).
Do not claim that these tolerances are objectively required for Magic, or
that the GSR certificate is an unconditional guarantee for a human. Optimize
within an explicitly stated family of operations/schedules, and distinguish
minimum *sufficient-bound* cost from the true minimum cost for actual TV.
The final deck must be one squared, playable stack, with no unaccounted
setup, auxiliary cards or cleanup.

## 2. Use the literature instead of repeating the human-shuffle studies

| Model | Intended use | Evidence / limitations |
|---|---|---|
| Fair GSR (forward ordinary riffle, or inverse label sort in the corresponding convention) | Primary finite benchmark and first time-optimal schedules | Bayer--Diaconis gives exact finite TV; existing repo collision bound is conservative and formalized for relevant laws. |
| Biased independent labels | Sensitivity to unequal packet proportions | Fulman; Assaf--Diaconis--Soundararajan. An independent-label collision bound can be evaluated for arbitrary finite sizes. |
| Symmetric geometric (clumpy/dealer) riffle | Sensitivity to fine or coarse interleaving | Drouillard, Lee et al., Jonasson--Morris. Known asymptotic mixing results; no tight general finite-50-card bound identified here. |
| Perfect-local reset plus deterministic repartition | Ideal cross-pile benchmark | Nestoridi--White. Must account for the cost/error of approximating each reset. |
| Measured personal permutation law | Deferred | Not a prerequisite for a timing-based result conditional on the mathematical models. |

Priorities for the literature work:

- Use Bayer and Diaconis's exact descent formula for finite GSR calculations
  rather than the popular fixed seven-shuffle rule. Compare exact local
  product TV to the union bound, and preserve their different certificate
  status (exact arithmetic vs compiled Lean theorem).
- Reuse the geometric shuffle family from Lee, Lewandoski and Refior
  (2014, sections 2.3 and 3.1) and Jonasson and Morris (2015). Cope's study
  reportedly gathered approximately 50 source words from each of 45 people.
  The 2014 report does not establish universal validity of the model. Seek
  the primary data/parameter summaries and reuse permission before doing
  an independent participant study. The raw data are not currently located.
- Adopt published parameter estimates when suitable and available, recording
  population, deck size, physical technique, definition and uncertainty.
  Do not transplant an ordinary riffle study's parameters to sleeved mash
  shuffling as if they were known facts about this participant. If empirical
  ranges are unavailable, label parameter grids as hypothetical sensitivity
  cases (for example, switch probabilities 0.35, 0.50, 0.65, 0.80).
- Read the mathematical sources for finite, computable bounds before
  attempting a novel sharp clumpy-shuffle proof. Jonasson--Morris's
  O(log^4 n) result for fixed parameter is an asymptotic mixing bound, not
  a numerical finite-99-card recommendation. Palomares (2025) is a student
  research report investigating neatness and mixing, not an empirical
  calibration or a finished arbitrary-size comparison theorem.
- If the model family does not admit a useful finite certificate, publish
  the ideal-model optimization and explicitly identify the open finite
  mathematical bound. Simulation of position/rising-sequence statistics
  can inform sensitivity, but cannot provide a full-permutation TV upper
  bound at these sizes.

Useful finite bridge for the sensitivity analysis (proposed theorem, not
an empirical claim): with n cards and symmetric source switching probability
alpha, start the Markov source word with a fair bit; cut at the number of
zeros; interleave in word order. The word law depends only on its switch
count. The exact TV between that word law and the fair GSR word law is

```
d_word(n, alpha) = 1/2 * sum_{j=0}^{n-1} choose(n-1,j) *
     abs(alpha^j * (1-alpha)^(n-1-j) - 2^(-(n-1))).
```

This is also the TV between the two binomial switch-count laws. Forward
interleaving is a deterministic map from the words to permutations, so
one-step permutation TV is at most d_word. The existing kernel perturbation
machinery bounds t successive local shuffles by
`min(1, GSR_TV(n,t) + t*d_word(n,alpha))`, with the corresponding uniform
conditional row assumptions. This bound may be very loose, especially
away from alpha=0.5; failure to meet a tolerance is not proof of slow mixing.
For fixed cut sizes, instead condition both word laws on the cut and use the
appropriate normalization. Do not apply the independent-card label-history
collision argument to correlated geometric words: even if label histories
are distinct, their ranks need not be uniformly distributed. For biased but
independent per-card labels with independent successive rounds, the
collision bound is applicable with pair collision probability
`prod_l (p_l^2+(1-p_l)^2)`. Keep bias and clumping separate.

References (already in [literature.md](literature.md) and `references.bib`):
Bayer--Diaconis (1992), DOI 10.1214/aoap/1177005705;
Nestoridi--White (2019), DOI 10.1007/s10959-018-0807-3;
Jonasson--Morris (2015), DOI 10.1214/ECP.v20-3682;
[Lee et al. (2014)](https://lsa.umich.edu/content/dam/math-assets/math-document/reu-documents/Lee_Lewandoski_Refior%20REU%202014.pdf);
[Palomares (2025)](https://lsa.umich.edu/content/dam/math-assets/reu-su22/2025/REU_Report_Final_Mateo_Palomares.pdf).

## 3. What physical operations should be timed?

Use normal opaque sleeves, normal surface, and a regular deck (no IDs or
inserts required). Separate different techniques (e.g., mash versus table
riffle) rather than pool them. Begin at comfortable sizes and stop testing
sizes that are impractical or risk damaging cards. The working-set limit is
an input to the optimizer, not a challenge to be overcome for the experiment.

| ID | Action and exact start/end | Why it matters |
|---|---|---|
| `local` | One complete local riffle/mash on a squared n-card pile, including its own split/interleave/square, ending squared. | Cost depends on size and repetition; do not count its internal split again. |
| `setup` | One squared 99-card deck to squared working piles with specified capacities. | Cost of preparing the workspace, including counting if needed. |
| `finish` | Squared working piles to one squared, playable stack, fixed concatenation order. | End-to-end accounting. |
| `cut_resplit` | Two squared piles, concatenate in defined order, rotate by k cards, split at m, square both. | Deterministic cross-pile exchange; no entropy from this operation. |
| `block_swap` | Select predetermined k-position blocks (e.g. top k of each pile), exchange, square. | Potentially faster alternative deterministic permutation. Track separately from cut/resplit. |
| `uniform_swap` | Independently uniformly sample k indices without replacement from each current pile, execute exchange, square. | Matches the uniform-subset model, if actually performed correctly. Include sampling/reading/counting/sorting costs. |
| `protocol` | Whole executable candidate, from single squared input to single squared output. | Validate cost predictions and transition overheads. |

For deterministic cut/resplit with left size m and right size N-m,
concatenate left then right, rotate the first k cards to the end, and split
after m. For 0<=k<=min(m,N-m), this transfers k positions in each direction.
Track the actual deterministic position permutation and any deviations; the
block swap and rotation can have the same membership effect after an ideal
local reset but need not have the same finite law. Record a different action
if the physical cut has a different rule or counts are only approximate.

An implementable uniform-subset exchange: generate two independent uniform
k-subsets of index positions (phone or computer RNG; sorted indices on a
screen); count through each pile face-down, setting the selected cards aside;
exchange those sets and square. Record which ranks are indexed and how the
cards are reassembled. Use a fresh independent draw each time; never choose
cards by visible identities. Account for generating/reading the choices,
handling errors, and preparation if it is part of the workflow. Pre-generating
a list is fine as a separately timed variant with preparation cost allocated
and fresh independent lists. This is not the same as grabbing roughly half
a pile or taking the top k. If the independent selection procedure is too
burdensome, drop it from the feasible practical family; do not assign its
mathematical bound to a cheaper deterministic operation.

## 4. Pilot: minimal data collection, no card photographs

Start with an unmarked deck and a phone timer or continuous video. Video is
optional; if used, frame the hands/work surface and extract elapsed times
from start/end frames. Do not need to see individual card identities. A
stopwatch is sufficient when timing batches rather than single fast actions.
The timer handling and recording intervals are excluded from active time,
while ordinary squaring, counting, and necessary action preparation are
included. Note any observer/timer overhead separately. Do not subtract a
guessed overhead from a timed run.

### Phase A: cost and feasibility screening

- Test local piles of roughly 30, 40 and 50 cards, using a comfortable natural
  technique. Check 49/50 specifically for the two-pile reference protocol;
  include a larger size (e.g. 60 or 75) only if comfortable. Check whether a
  full-deck local riffle is feasible rather than assuming it is not.
- For each size, time a batch of five consecutive natural local shuffles
  without pauses between them. The block begins and ends squared. Log total
  time and completed count. Keep the raw block total; seconds per riffle is a
  derived average, not five independent measurements.
- Try the three cross-pile operations at 50/49, k=25, and time each separately.
  Initially use 3--5 repetitions of each, plus setup and finish. Do not spend
  much time on uniform selection if the pilot shows it is impractical.
- Record failed or incomplete shuffles, dropped cards, recovery, required
  counting, and unacceptable sizes. Do not silently replace an awkward run
  with its successful retry. Record either the total time through completion
  with a retry flag or failed attempt and separately linked retry, without
  double counting.
- Use the pilot costs to evaluate the first candidate schedules before
  deciding which additional measurements to collect.

### Phase B: repeat across sessions, with practice accounted for

For the initial benchmark, use six short sessions on different days or
with meaningful breaks. At each, perform a consistent brief warm-up (e.g.
three local shuffles of a fixed comfortable size, log but do not count them
as measured trials), then one 5-shuffle block for each size. If testing three
sizes A/B/C, assign the six orders ABC, ACB, BAC, BCA, CAB, CBA to session
dates in randomized order. This yields 30 measured local shuffles at each
size, but only six independent session-level blocks at that size. A, B, C
can be changed after the pilot, before freezing the benchmark plan.

In each session also time 1--3 repetitions of the relevant cross operations
and setup/finish. Rotate or randomize their order; avoid always measuring
uniform subset selection only after a long tiring riffle sequence. Keep
session length and planned breaks reasonably comparable. For timing a long
protocol, use a separate continuous run instead of pausing to record every
operation.

Practice is expected, not a nuisance that can be entirely randomized away.
Record cumulative practice count (including measured trials and warm-up,
other practice when known), session/date, technique/configuration, block
position, and rests. Unknown practice counts are null, not zero. Label
deliberate technique changes and avoid showing comparative performance
feedback mid-baseline, unless feedback is the experiment. This is a
within-person longitudinal cost study, not a randomized estimate of the
causal effect of practice. Counterbalancing addresses time/order confounding
between pile sizes but not all learning or fatigue effects.

Define which cost estimate the optimizer uses: current skill (recent sessions),
early skill, or an explicitly time-varying learning curve. Plot seconds per
action against cumulative practice/session and compare early/late medians.
If timings are still improving, recompute schedules for early and recent
costs and report the difference; don't keep collecting indefinitely in hopes
of measuring a permanently stationary shuffler. Avoid a complicated
regression with only a few sessions. Optionally repeat a small benchmark
later to see if the recommendation changes. Do not infer mixing quality
from speed improvements.

### Phase C: time the finalists and stop when the decision is stable

Once the optimizer produces two or three competitive, executable protocols,
time each in 3--5 paired/interleaved complete runs initially; alternate order
and spread across sessions. Include all actions from the squared full-deck
input to squared full-deck output. Include failures and ordinary recovery.
Compare predicted elapsed time with observed time and inspect whether the
additive operation model needs a fixed startup term, block-length term, or
transition-specific costs. A long continuous sequence of riffles may have a
different cost per operation than the first isolated riffle. When relevant,
time the actual lengths used by the final protocols, not just batches of five.

For a pilot, medians, means, ranges, and session-paired differences are more
informative than overly precise confidence intervals. If needed, resample
whole sessions, not individual cards or five pseudo-independent shuffles.
Use a predeclared practical decision margin, e.g. 10% of elapsed time, or a
user-chosen number of seconds. If rankings are stable across plausible costs,
stop. If near a break-even, spend more trials on the uncertain operation or
the finalists. If a model is unavailable for actual human mixing, more
stopwatch observations cannot fill that mathematical gap.

## 5. A deliberately small raw data format

A plain TSV/CSV or paper sheet is sufficient. No scanning application is on
this critical path. Record one row per uninterrupted block or complete
protocol, with a session manifest for deck/sleeve/surface/technique and notes.
Suggested columns (examples below are a schema, not fabricated observations):

```
session_id,trial_index,block_order,action,technique,deck_config_id,N,pile_sizes,k,planned_count,completed_count,elapsed_s,success,retry_count,practice_before,break_before_s,protocol_id,notes
```

- `pile_sizes` e.g. `50+49`; for a local-only block record the local size;
  `N` is total cards in the experiment. Set `k` empty if not applicable.
- For `protocol`, use `protocol_id` to link to an exact action list with
  pile sizes, k, repetitions, directions, selection mechanism, and model.
- Record start/end frame numbers or times if video is used, and optional
  raw file path. If the block is interrupted for an experimental reason,
  flag it; do not silently treat it as continuous or omit physical mistakes.
- Retain raw times, operation counts, and failures; produce derived costs
  in a separate table with the analysis version and session IDs.
- Personal data can stay local. Other participants are not required; if
  recruited later, consent and data-retention procedures apply.

## 6. Cost comparisons the optimizer must make

For N=99, m=50, k=25, let q_t be exact TV of the original-pile count chain
after t uniform subset exchanges, starting from a deterministic deck with
its original piles as categories. Existing two-pile results give
q_2 ~= 0.00248418 and q_3 ~= 0.0000257597. Under uniform subset exchange,
local resetting is only required at the end; under fixed position exchange,
perfect local resets before each exchange are needed for the oracle identity
(and a terminal reset for full ordered-deck uniformity).

For independently uniform selection S and local finite GSR F, use the
terminal-only theorem and the collision bound

```
S^3 F_(rL,rR): B = q_3 + 1225/2^rL + 1176/2^rR.
```

For fixed deterministic D, the ideal schedule has four local reset phases
H D H D H D H. Replacing H by finite GSR and applying the telescope gives

```
F_0 D F_1 D F_2 D F_3:
B <= q_3 + sum_{phase=0..3}(1225/2^rL[phase] + 1176/2^rR[phase]).
```

The second inequality assumes the deterministic-cut bridge to the ideal
allocation kernel for the actual position action — the R1 kernel-level bridge
(`H;D;H;D;H;D;H = L^3` via the observation-square route) has since landed as
`deterministic99IdealList_apply_eq_run` in `Shufflemath/FiniteDeck/DeterministicCutCertificate.lean`,
and is compiled and consumed by the immutable acceptance gate; the
cost+TV certificate `deterministic99MinimalList_cost_and_tv` assembles this
with the physical-vs-ideal telescope and q3. The arithmetic in the table is
still a model-level (exact rational) derivation, not a measured or
compiled-kernel claim beyond those compiled theorems.
The two costs are different even at the same k. Example feasible *model*
candidates at epsilon=0.001 (not observed human performance):

| Operation family | Riffle allocation | Total pile riffles | Bound |
|---|---|---:|---:|
| Uniform subsets | terminal 22+21 | 43 | 0.00087858293 |
| Deterministic fixed-position cuts | (24+23), (24+23), (24+23), (23+23) | 187 | 0.00095159862 |
| Deterministic fixed-position cuts | (24+23) at each phase | 188 | 0.00087858293 |

The 187-riffle schedule improves the earlier 188 example by one riffle and
is minimal for this particular four-phase collision-sum bound with equal
cost per pile riffle. This is a finite arithmetic observation, not a general
physical optimum. Derivation: each additional riffle cuts its term in half;
for equal costs the best next increment is the largest available reduction.
Each term has a nonincreasing sequence of reductions, so the largest B
reductions can be taken in prefix order. At 186 riffles the best possible
sum bound exceeds 0.001; at 187 it is below. Check exact fractions, not
floating-point rounding at the threshold. The 43-riffle theorem is already
in the snapshot for the terminal sufficient-bound class; the table does
not replace any theorem about actual protocol costs.

Example break-even (illustrative algebra, not a measurement): suppose the
49- and 50-card riffles both take r seconds, setup/finish costs match, and
cross costs are constant at u (uniform selection) and d (deterministic cut).
The estimated times are `43*r + 3*u + common_overhead` versus
`187*r + 3*d + common_overhead`. The former wins if `u-d < 48*r`. Thus even
fairly expensive uniform subset selection could be competitive under this
conservative bound. Use actual measured costs and tighter mixing bounds
before making a recommendation. With size-dependent costs, use the weighted
sum of counts at each size; don't multiply the total by one average if the
two pile times differ materially. Exact descent-based local product TV can
reduce both counts; compare the same bound quality for all protocols.

This comparison is why timing matters. A protocol with more shuffle actions
is not necessarily slower, and a uniform subset oracle is not a free action.
Test a whole-deck local shuffle as an alternative if feasible; include its
own GSR certificate and measured cost, without cross-pile overhead. Also
allow other two-pile splits and later multi-pile partitions, provided all
local sizes are feasible and the model for their exact actions is available.

### Add randomized exchange sizes to the timing comparison (deep literature follow-up)

The [finite-model implications note](related_work/2026-11-28-finite-model-implications.md) derives a new exact allocation-reset law. For a 50/49 split, choose k with probabilities `choose(50,k)*choose(49,k)/choose(99,50)`. A uniformly selected k-subset exchange then makes allocation uniform in a single step. Alternatively, uniformly randomize each pile, make a contiguous cut exchanging exactly k positions, and uniformly randomize the new piles. The latter uses a single cheap cross-pile operation with an independent integer sampler. Both are different operation classes from three fixed 25-card exchanges.

Time **one randomized-size cut/repartition**, including drawing the integer, counting the cards, resplitting, and recovering from mistakes; record k and actual duration. Compare it to fixed-size cuts and subset selection. The target law of k is concentrated near 25, but has nonzero probability throughout its legal support; do not silently truncate it. If a size is infeasible, either exclude that action class or account for its omitted probability in the model. Include 99-card full-deck riffles as a separate baseline only if feasible. With exact GSR local-product TV, 17+17 riffles in both pre- and post-cut phases (68 pile riffles total) suffice for the proposed randomized-size cut bound below 0.001; the simpler collision proof gives 89. These are model-based candidates requiring operational Lean integration, not measured times. Compare all candidate families with the same quality of local bound.

For optional robustness analysis, first implement Fulman's finite biased-label bound, then the derived finite fixed-composition uniform-interleaving bound. The published dealer/clumpy Markov-word model is not iid label composition; treat it as a separate scenario and distinguish computable finite comparison bounds from unknown practical guarantees. See the new literature note for the exact model, citations and limitations. This does not create a new empirical-data prerequisite.

## 7. Numerical and Lean integration tasks

1. Start from `experiments/bernoulli_laplace.py`,
   `experiments/commander_pair_search.py`, and the exact local GSR calculation
   in `visualizations/shuffleviz/model.py`. The earlier
   `experiments/oracle_gsr_budget.py` is a two-exchange, three-reset,
   constant-cost prototype; do not mistake it for the final time optimizer.
2. Generate bounded candidate schedules for a fixed feasible split and
   action class first: legal k sequences, exchange counts, terminal-only
   versus pre-cut/reset families, unequal local riffle allocations. Use the
   actual kernel semantics, exact q values, and local finite bounds. For
   multi-pile schedules use the general original-pile histogram reduction
   when its hypotheses are established. Always state the search domain;
   don't infer global optimality from a bounded search.
3. Compute a Pareto frontier of (action count vector, certified TV bound).
   With unequal operation times, a single total riffle count is insufficient.
   Store size-specific counts, setup/finish, cross counts by k and rule,
   and any schedule-transition overhead. Exact local-product GSR TV can
   be computed using Eulerian multiplicities rather than enumerating deck
   permutations. For every numerical bound record whether the complete
   physical theorem is compiled, is conditional, or is only a computation.
4. For a fixed ideal exchange schedule and collision bound, allocate riffles
   by marginal error reductions when costs are equal. For unequal costs
   use a finite integer dynamic program/Pareto enumeration (or exact
   search), not an unproved greedy reduction-per-second claim. Avoid
   prematurely discarding a more expensive action vector if it is cheaper
   for another plausible participant cost table. Verify selected optima
   against exhaustive small cases, then formalize the finite certificates.
5. Map the frontier to measured seconds, including uncertainty and feasibility.
   Report the fastest certified schedule for each tolerance/model and
   the next best candidates, break-even regions in cost-ratio space, and
   what timing/model uncertainty could change the recommendation. Do not
   label unsupported models certified or treat `unknown` as a passing TV
   value. Compare cost forecasts with Phase C data.
6. Align the operational costed Lean schedule with real actions rather than
   placeholder kernels. Preserve the distinction between numerical cost
   inputs, model-conditional bounds, and mathematical theorem verification.
   The November 28 entire-campaign plan contains the relevant C/R gates;
   this document prioritizes timing-based optimization, without cancelling
   the reusable mathematical research into imperfect shuffles.

Outputs: versioned raw timing observations, configuration/protocol manifests,
operation-cost summaries, candidate and Pareto tables, model/scenario
identifiers, reproducible scripts, and model-conditional recommendations
expressed in ordinary steps and seconds. Add tests for schedule semantics,
exact arithmetic at tolerances, and cost accounting (no double counting).

## 8. When to consider a shuffle-quality experiment

Only revisit the full photograph-based experiment if it would materially
change a decision or support an explicitly desired new research objective.
For example: published models fail to cover a clearly different mash
technique; candidate rankings strongly depend on an unknown interleaving
parameter and a useful finite certificate exists for that parameter; or
we need to investigate a specific observed failure of the modeling
assumptions. First search for existing datasets/estimates. A small
predeclared spot check (if necessary) is preferable to a full personal
permutation dataset. Use the optional `measurement.md` design if full
capture is eventually justified. It includes the confounding/measurement
caveats and exact permutation-recovery convention.

No personal calibration means the optimizer cannot claim to know this
person's shuffle law, even if it knows their timings exactly. It can still
answer the primary question: the fastest feasible protocol **under an
explicit model and prescribed tolerance**, and how that recommendation
changes under credible alternative assumptions. If we need a defensible
unconditional empirical guarantee for a particular human, that is a distinct,
substantially harder research objective. Do not hold up the cost optimization
for it.
