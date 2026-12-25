# Active goal: human-time-optimal large-deck shuffling

> **Changed 2026-12-25:** [`docs/GOAL.md`](../../GOAL.md) no longer requires exact optimality for large decks, but a proven factor X.
> Use this file for the model and profiles; where it demands gap 0, `docs/GOAL.md` replaces it.

> This is the **detailed specification** of the canonical project goal in [`docs/GOAL.md`](../../GOAL.md), which also holds the definition of done and the rules against early stopping. Status: **NOT COMPLETE**.

Operator direction, 2026-12-15. Baseline: `55face78f7e7` (accepted mathematical
foundation). This is the original application objective in `docs/problem.md`
§5, not another formalization-closure campaign. The previously accepted
2026-12-03 contract and all evidence remain historical, valid foundation
milestones. Do not reopen their completed proofs merely to change task status.
The project is not finished until the actual physical planner is delivered.

## 1. The user's question is the acceptance specification

Given **any specified positive integer deck size N**, a person-specific
physical capability and time profile P, and a threshold epsilon in (0,1),
return a legal, executable plan for one human to transform a single ordered
stack into a single ordered stack. Minimize total elapsed human time subject
to full named-card total variation from uniform on S_N being <= epsilon.
The planner must support different maximum riffle sizes, split costs,
recombination costs, counting/handling costs and size-dependent times. A
large stack need not be riffleable. Cards Against Humanity-sized decks are
central deliverables, not extrapolations of a two-pile toy.

First solve the ideal physical-operation model (ordinary finite GSR, not an
instant uniform reset). Then implement the stronger per-operation defect
model, with mathematically justified uncertainty/quality bounds and the same
time objective. The profile is given; estimating it is a separate input
workflow. Do not fabricate measurements.

Read the companion mathematical guide at
`docs/planning/proof-strategies/2026-12-15-human-time-planner.md` and run
`python dev/human_shuffle_planner/check_reference.py` before implementation.
It contains independently executed reference calculations, not Lean theorems
or a production planner.

## 2. Non-negotiable semantic distinctions

* The constraint is **actual full-deck TV**, not an upper bound B substituted
  into the objective. An upper bound can certify feasibility. A lower bound
  can certify exclusion. B > epsilon is not evidence of infeasibility.
* `OPTIMAL` means a legal plan of cost C is feasible and every cheaper plan
  in the disclosed operation model is infeasible. Prove both directions.
  A minimum over only certified feasible candidates is a different status.
* `BOUNDED` means a feasible plan of cost U and a valid lower bound L on
  the true optimum in the same model. Publish [L,U], U-L, U/L if L>0, and
  unresolved search. A nonzero gap is honest interim progress, NOT goal closure.
* `INFEASIBLE` requires a proof for the declared model; otherwise report
  `NO_PLAN_WITHIN_BUDGET` or `UNKNOWN` with the exact searched domain.
* Optimize the actual physical plan, including initial handling, all cuts,
  stacks, moves, counting, setup/finish and retries if applicable. Serial time
  for one person; no parallel pile shuffling or free oracle resets.
* Default model has deterministic positional split/stack/repartition and
  GSR-only randomness. An independently randomized choice of cut sizes or
  uniform subsets is a **separate opt-in priced operation model**, not a
  synonym for a deterministic cut. Never compare an upper bound in one model
  to a lower bound in another and label the gap optimality evidence.
* A finite action grammar is essential to the word optimal. Declare it in the
  profile and in the result. Within it, do not impose an arbitrary exchange
  count, fixed two-pile topology, fixed final riffle pattern, or hidden cost
  cutoff. Derive finite search horizons from an incumbent and positive times.
  If capabilities make an action impossible, exclude it and say why.
* General results must be typed over the actual executable profile, plan,
  semantics, objective and threshold. A theorem conditional on an unverified
  externally supplied bound or a witness-only selector is not sufficient.

## 3. Ordered work packages (implement, measure progress, integrate)

H0. Physical action/profile/result schema and plan interpreter. Freeze a
    small explicit, useful grammar; extend existing timing tools rather than
    creating incompatible measurement stores. Include validation of all sizes,
    costs, conservation, final layout, threshold, and randomness source.
H1. Exact small-deck oracle and exact minimum-time search over the full
    grammar. Prove soundness of state deduplication, positive-cost horizon,
    equality at epsilon, and exclusion of cheaper plans. Validate on literal
    forward GSR, not the same implementation twice. Use the supplied tiny
    crossover and empty/no-riffle controls.
H2. Scalable ideal feasible incumbents: existing Commander families, arbitrary
    pile protocols, deterministic overlap routing with the new pair-coupling
    bound, and optional priced randomized-count routing. Prove the structural
    upper bounds; implement a compact certificate verifier. The loose witness
    in the guide is a starting point, not a recommended final protocol.
H3. Scalable exclusion and anytime **actual-TV** optimizer: support/entropy,
    marginal/projection and connectivity lower bounds, rational/interval
    mass bounds, cost-bounded search with admissible pruning, candidate-specific
    verification. Reuse two-pile spectral and fiber tools only under their
    hypotheses. Improve bounds or search until the optimality certificates
    close. Publish incumbents and lower bounds during the work.
H4. Usable CLI/API with runnable ordered human instructions, seconds breakdown,
    TV threshold and bounds, model/provenance, exact optimum or explicit gap,
    and replayable certificates. Run the large-deck matrix in §4. Do not stop
    at a theorem inventory, a 6-card optimizer, or a new planning ledger.
H5. Defects, after H0-H4 ideal pipeline works: conditional error envelopes,
    mixtures, stationary minorization/contraction, wrong-count/layout faults
    with explicit recovery semantics, robust time model and robust optimizer.
    Reuse BiasedHistories, CorrelatedCutFirst, ImperfectMixture, RobustControl,
    PositiveMinorization. Test defect=0 reduction and nontrivial failure cases.
H6. Profile input/measurement and human-facing examples: synthetic profiles
    explicitly tagged, real data when available, cost sensitivity and robust
    estimates. Run a reproducible end-to-end report and document limitations.
    Preserve old operator fixtures and canonical Lean build. Targeted new
    acceptance checks and final audit, not repeated broad verification chores.

## 4. Required end-to-end results

Use epsilon = 1/100 and 1/1000 (including exact <= boundary behavior), N =
1, 2, 3, 4, 6 (exact oracle), 52, 99, 100, 200, 500, 1000, and at least one
uneven capacity example (e.g. N=503, cap=47). Include N<=cap and cap=1;
capacity may constrain only riffles, or separately handling/storage/table
space. Benchmark at least two materially different declared synthetic
profiles (slow riffles / slow handling); add a size-dependent profile and
show a cost-regime change. Both deterministic-only and explicitly opt-in
randomized-count models should be evaluated, with separate certificates.

For the large-deck matrix, actually produce legal timed plans and bounds or
proofs of infeasibility; do not allocate N! states or assume all full
histograms fit. The 500-card case is a headline result. The ideal-model
completion criterion is an **actual-TV minimum-time proof** for the declared
operation model, including a substantive 500-card instance, and a general
exact algorithm with certified pruning for arbitrary finite profiles. Do not
rename a merely bounded large-deck result as an optimum. If computation or
mathematics prevents closure, show precisely which cheaper domain remains
unexcluded, maintain the gap, and keep the ideal optimality task open. The
mathematical goal is intentionally stronger than the prior certified-budget
optimizer. A computationally expensive case is not a justification for
silently restricting the action grammar. H5 adds robust optimality relative
to a declared uncertainty set and time objective; gaps remain visible there
too. No unconditional claim that every arbitrary profile can be solved
quickly is required or justified.

The reference scripts include one exact small cost crossover and scalable
feasible witnesses with conservative bounds. They are not the final large
optimality result. In particular, the 500-card randomized-count witness has
an upper bound <0.001, not a matching lower bound. Do not finish on it alone.

## 5. Completion and workflow

Maintain a concise implementation ledger with H0-H6 and actual executable
examples/results, including unresolved lower-bound gaps. Keep the accepted
December 3 ledger/evidence untouched except historical cross-references.
Build runnable functionality early; formalize general verifier lemmas in
small patches. Do not launch an isolated omnibus theorem-closure project.
Use the existing source, pinned toolchain, Tau Ceti dependency, normal
commit attribution and quiet build discipline. No new dependency on remote
publication. Ordinary pushes of committed work are authorized by the
operator (do not push secrets or unrelated work). Continue autonomously;
when a proposed lemma is false, exhibit the counterexample and repair the
model rather than weaken the user's objective. At handoff, give actual
commands, plans, costs, proof status, and any remaining gaps.
