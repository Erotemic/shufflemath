# Shufflemath: final repository completion contract

> **HISTORICAL — superseded.** This was a goal for an earlier campaign (the mathematical foundation, accepted at `55face78f7e7`). Its "completion" is not completion of the project. The project goal is [`docs/GOAL.md`](../../GOAL.md) (provably time-optimal shuffling planner; NOT COMPLETE).

Baseline reviewed: `23fd87663217` (2026-12-03). This is the overarching
finish line, not a milestone, tranche, first release, or five-item closure
campaign. Activate one run-to-done goal that refers to this document. The
operator's new direction supersedes earlier narrow goal boundaries and the
old ProfileCount/A1.2 deferral. Preserve completed work, historical records,
and any recoverable WIP. Never manually edit the harness's internal state.

## Objective

Finish Shufflemath as a complete, reproducible finite-deck mathematics,
formalization, protocol-optimization, experimentation, and communication
repository, implementing the full actionable research and software program
already described in the repository. Continue autonomously until the entire
contract is satisfied. A completed theorem, gate, milestone, task list, or
previously approved bounded goal is intermediate evidence, never an exit
criterion for this goal.

Deliver a coherent arbitrary-finite-deck Lean library with actual physical
kernel semantics, exact executable reduced-state calculations, a sound
bounded weighted protocol optimizer, finite imperfect-shuffle and robust
models, a usable timing-data and recommendation pipeline, reproducible
numerical artifacts, accurate public documentation, and the existing study
course/visualization project in a finished, verified state.

## 1. Scope authority and inventory (first action, not a finish line)

Use these sources, in addition to actual HEAD and all prior verification
records, as the baseline of intended work:

- `docs/problem.md`, especially sections 2, 5, 7 and 8.
- `docs/planning/proof-strategies/2026-11-28-master-completion-plan.md`:
  C0-C8 **and** R1-R5; companions A/B/C.
- `docs/planning/roadmaps/2026-11-15-arbitrary-finite-deck-generalization.md`:
  G0-G8 and concrete finite research targets in G9.
- `docs/planning/proof-strategies/2026-11-28-literature-proof-handoff.md`:
  L0-L6; companions D/E/F; the literature-informed priorities and crosswalk.
- `docs/lean_plan.md`, `docs/formalization_next_phase.md`, the original
  theorem gates and outstanding proof-engineering reviews.
- `docs/experimental_plan.md`, `docs/measurement.md`, `docs/findings.md`,
  `docs/literature.md`, `docs/popular_communication.md`, `docs/study_course.md`,
  `docs/visualization_roadmap.md`, `visualizations/README.md` and the actual
  source/test/build surfaces.
- The December 2 closure and bounded-closure proof guides, existing checkers,
  and both previous goals' acceptance records.

Inventory the repository, including tracked source not reachable from the
aggregator, optional targets, executable experiments, tests, visualization
sources, tooling, and current or historic unfinished work. Search for
TODO/FIXME, sorries, admitted/custom axioms, draft/unimplemented claims,
conditional bridges, stale status labels and broken instructions. Do not
mistake references to old failures in dated historical documents for new tasks.

Create `docs/planning/final-repository-acceptance.md` as the single living
completion ledger. Each substantive baseline obligation has a stable ID,
source locator, precise acceptance criterion, dependencies, status, and
actual evidence (canonical theorem/implementation, quantified hypotheses,
build/test command/result, and reviewed revision). Cross-reference duplicates
rather than dropping them. Keep a frozen list of the baseline obligations so
later self-authored plans cannot narrow it. Add genuine newly discovered
correctness defects or missing integration work. Do not repeatedly rewrite the
roadmap to avoid work. Use `docs/agent_handoff.md` and `AGENTS.md` to point to
this final contract and the living ledger; preserve their valuable workflow
rules and prior dated evidence.

Allowed statuses: OPEN, IN_PROGRESS, BLOCKED, VERIFIED, SUPERSEDED_WITH_EVIDENCE,
REFUTED_WITH_EVIDENCE, EXTERNAL_INPUT_ONLY. The last three require the exact
replacement theorem/implementation, reproducible counterexample and valid
replacement, or finished input interface and precise unavailable real-world
input respectively. They are not generic deferral statuses. No new agent-
authored exclusions, parked core obligations, or arbitrary scope reductions.
A successful goal completion requires zero open, in-progress, or blocked
in-scope implementation/proof obligations. If a document proposes a false
statement, correct the mathematics, not the user's objective.

## 2. Core mathematics and semantics: all F/G/C/L obligations

Verify the actual F1-F5, G0-G8, C0-C8, L0-L6 deliverables, including all
formerly nondeferred work. Reuse compiled results; do not reconstruct known
proofs. Read theorem statements and dependencies rather than relying on prior
completion prose. The following are minimum acceptance checks, not an
exhaustive substitute for the ledger.

- Finite decks and arbitrary pile layouts; allocation and histogram fibers,
  feasible margins, normalized transition laws, stationarity/reversibility,
  exact quotient semantics, mixing bounds for arbitrary appropriate initial
  laws, and correct treatment of empty piles, zero decks/zero operations and
  legal capacities. No inference of mixing from stationarity alone.
- **Reopen ProfileCount/A1.2 and C1.** Prove the general selected-color profile
  count, transport along `mapPickEquiv`, and identify the actual arbitrary-pile,
  arbitrary-color fixed-pair histogram quotient mass with the guarded
  product-of-binomial sum. For legal outgoing profiles a,b the numerator is
  `prod_h choose(H_i,h,a_h)*choose(H_j,h,b_h)`; sum all profiles giving the
  destination table and divide by `choose(n_i,k)*choose(n_j,k)`. Impossible
  profiles have zero mass. Use the existing finite-set family, signed update,
  marginal and stationary-mass machinery. Complete the executable reduced
  histogram evaluator and its semantic correspondence; test 3+ piles/3+
  colors, zero categories, k=0, and the existing two-pile BL specialization.
  Recover the previous WIP if available (not present as a canonical module in
  the reviewed snapshot); otherwise use the A companion and ProfileCountSeeds.
  A standalone Python formula or a structural quotient square is insufficient.
- Physical local shuffle kernels (pullback and forward semantics where claimed),
  literal fixed-pair position exchanges, ideal fiber resets, exact allocation
  observation squares, heterogeneous runs, generic terminal-error theorems,
  ordered capacity-changing transfers, and conditional transfer/reference laws.
  Verify the twelve-card ordered example and six-card three-pile costed witness.
  Ensure all general results have appropriate arbitrary-start hypotheses and
  do not confuse a fiber-uniform input with an arbitrary ordered-deck input.
- Exact label-fiber counts, semantic Eulerian recurrence and exact product TV;
  operational 43-, 32-, 66-local-riffle and 17-full-deck-riffle witnesses.
  Verify the full quantifiers, actual action list and cost, strict TV criterion,
  orientation, and proof dependencies. No placeholder kernels, unproved
  membership hypotheses, or 99! enumeration.
- L2/R1 deterministic cut/resplit, not only random subset swaps or random-size
  cuts: finish actual finite ordered-deck execution, exact ideal reset/cut law,
  finite pre/post and repeated-cut comparison, projection lower bounds, legal
  multi-phase composition, and an explicit costed 99-card deterministic
  fixed-size protocol with a useful bound. See B section 5 and the 187/188
  local-riffle examples in `experimental_plan.md`; choose and verify a valid
  witness (or a stronger one). Ideal resets appear only in reference kernels,
  not hidden in the actual schedule. The already proved coarse full-order
  telescope is an acceptable comparison technique; do not demand a false
  projection-only estimate in a structure that does not support it.
- For the optional legacy pair target, prove/verify the actual variable-k
  semantics, run `dev/verify_next_phase.sh --pair` or its pinned equivalent,
  and document its exact finite-domain result. It need not become a default
  expensive build target.

## 3. Finish the actual optimizer (C7/F5/L4/R1/R2)

The current fixed-three-exchange `(r,s)` optimizer is accepted at its scope;
not a substitute for this deliverable. At `23fd876`, `optimizer_search.py`
fixes k=25 and count=3, `Optimizer.lean` uses pair candidates, and commit
`5342832` adds a four-witness report and mixed-k arithmetic tests. Those
changes alone do not certify or implement the requested mixed-family search.
Use the December 2 bounded-closure guide and `check_mixed_exchange.py` as
constructive references; do not simply rename them as the production proof.

- Represent actual legal candidate schedules with ordered lists of exchange
  pairs/sizes, variable exchange counts, local riffles, and distinct operation
  classes, with costs and feasibility constraints. Keep finite declared search
  limits and explicit legal ranges. The generic API must support arbitrary
  finite N/pile configurations, not only the 50/49 split.
- Implement state-carrying exact reduced-chain propagation for mixed k; reuse
  `g4MacroIntertwining` in two piles and the C1 histogram quotient generally.
  Prove row numerators, denominator, normalization, composition and the exact
  TV to the appropriate stationary law. For deterministic starts, use
  original-owner categories and proved uniformity in the relevant fibers;
  distinguish general initial-law bounds where exact reduction is unavailable.
  Do not restart the reduced state between exchanges. Keep the computation on
  finite count vectors/tables; no full-deck enumeration at production sizes.
- Connect the computed allocation TV and terminal finite shuffle bound to
  the actual physical list via the now-existing exchange observation and
  generic terminal certificate. Each accepted candidate must have an
  operational soundness theorem covering cost and error. A symbolic upper
  bound is acceptable; exact mixed-schedule TV is not required.
- Generalize the verified finite selection fold to the actual candidate type.
  Prove enumeration coverage, feasibility of a selected candidate, no
  feasible candidate if selection is empty, and minimum certified cost over
  the entire declared domain. Verify Pareto membership and non-domination;
  use complete search or justified pruning. For unequal costs, do not assume
  greedy benefit/cost is optimal. Do not prune partial schedules using only
  current TV. Prove selected exact rational certificates on compact arithmetic.
- Integrate the actual mixed-family evaluator into maintained production
  experiments/CLI, not just hint scripts. Use the guide's example domain
  k=24,25,26; 0..4 exchanges; 16..23 local counts (7,744 candidates), or a
  comparably nontrivial finite domain with different feasible exchange sizes
  and counts. Demonstrate at least two cost scenarios that change the
  preferred candidate. Include mixed-k lists and non-Commander examples.
- Provide a fair comparison of the four existing Commander witnesses, the
  deterministic fixed-cut witness, alternative feasible splits, and the mixed
  family. Include independently sampled subsets, fixed positional cuts,
  randomized-size cuts and full-deck GSR as separate actions. Use the actual
  external randomness policy, permitted working sizes, setup/finish and
  transition overhead, size-specific costs, and declared epsilon. For random
  branches state expected vs worst-case cost. Provide Pareto tables and cost
  ratio/break-even regions at 0.01, 0.001, and 0.05. Report no-certificate cases
  honestly. Optimize certified cost, not globally optimal actual TV.

## 4. Finish the finite model research (R2/R3 and concrete research backlog)

Do not stop at the fair IID model or the already proved biased projected
prefix/suffix bound. Complete the concrete finite mathematics and executable
model tasks in C sections 5-7, the literature crosswalk and experimental plan.

- Exact descent-based tables at N=52, 49, 50, 99, and representative other
  sizes; cross-check the visualization model and actual operational laws.
  Reconcile inverse/forward convention and provide the classical benchmark.
- Biased IID categorical labels: normalized physical laws, independent-round
  label-history composition, distinct-label coupling and the finite collision
  bound `min(1, choose(n,2)*prod_t sum_j p_t(j)^2)`. Include zero-probability
  labels, p=0/1, unequal/varying passes, and interval bounds. Reuse existing
  tie-rank and projected-bound results. Do not attempt the refuted full-rank
  n*pmax/4 conjecture.
- General cut-size law with uniform conditional interleaving: normalized
  finite word law, exact cut-law TV identity and pushforward comparison.
  Fixed-composition and arbitrary cut distributions are not automatically IID.
- Clumpy/dealer/correlated source-word models: actual normalized history-
  conditional or Markov word generator, legal order-preserving interleaving,
  forced packet exhaustion when cut first, explicit orientation, finite
  discrepancy bound (switch-count sum for the symmetric example, or the
  general prefix telescope). Model untouched-tail behavior explicitly. Prove
  at least the conservative perturbation guarantee; implement the positive-
  component/minorization convergence route in companion C section 7 under
  its stated assumptions, including degenerate cases. No unjustified IID
  collision proof for correlated words or claim of numerical 99-card bounds
  from asymptotic literature.
- Robust finite protocol bounds for parameter sets and mixtures; conservative
  uncertainty propagation, cost intervals, safe failure/unknown outcomes.
  Synthetic sensitivity grids and small exact examples, including pathological
  models and full-deck recovery. Selected robust operational certificates in
  Lean, not only conditional statements with an unproved error premise.
- Revisit G9 and the spectral/first-mode, lower-bound and mixing diagnostics
  already identified in the roadmap. Complete concrete finite theorem and
  numerical targets that have specified assumptions, including first-mode
  lower bounds and reproducible finite higher-mode/spectral or coupling
  comparisons where applicable. Attribute established mathematics. Turn
  genuinely open-ended extensions into precisely stated research questions
  with known results, not placeholder theorems. Do not invent a requirement
  to solve unrestricted actual-TV optimality or new sharp asymptotics.

## 5. Finish measurement, experiments, and the usable product (R4/R5)

Follow the active timing-first experimental plan; no fabrication of measured
observations. Complete the software that can be executed without a human
experiment, then accept actual valid data when it exists.

- Versioned raw timing/session/protocol schema from `experimental_plan.md`
  sections 3-5; record action, technique, deck size, layout, k, operation
  counts, elapsed units, failures/retries, practice/fatigue, setup, finish,
  random-size selection and handling. Templates and validators; reject invalid
  or ambiguous records; retain raw observations separately from estimates.
- Reproducible analysis of size/action costs, feasibility, session/practice
  effects, uncertainty, failed trials and protocol-level predictions. Provide
  synthetic labeled fixtures, tests, timing-study instructions, and an input
  path for real data. Do not report seconds as measured if inputs are assumed.
- Implement the already planned optional-quality-data interface (cut/source
  word or runs/tails, validity and missingness, normalized fitted model or
  supplied parameter intervals, uncertainty and diagnostics). Support useful
  robust analysis even with no actual photographs or personal measurements.
  Actual data collection, acquiring missing historical datasets, and any
  physical apparatus are external-input tasks; deliver usable templates,
  validation, analysis and instructions, not fake datasets or promises.
- Finish the user-facing command-line / interactive recommendation tool
  described by the communication and master plans, using the same verified
  computation engine as the experiments. Inputs include N, legal pile sizes,
  operations, cost table, feasible working size, model/parameter set, epsilon,
  search limits, RNG policy and uncertainty. Outputs include ordered physical
  steps, final recombination, costs, model, exact vs upper-bound vs empirical
  status, comparison and Pareto choices, and precise caveats. Support the
  40/52/60/99 examples and arbitrary valid configurations; no silently ignored
  unsupported configuration. A simple local interactive interface is fine;
  no new hosted service required. Provide machine-readable report export,
  reproducible commands, and end-to-end tests using example timing data and
  hypothetical cost inputs.
- Reconcile and update `README.md`, problem/findings/measurement/experimental
  docs, literature/bibliography/crosswalk, popular communication, study course
  and model definitions. Correct stale claims of missing physical theorems as
  well as stale claims of complete mathematics. Provide useful recommendations
  for constrained working sets and multiple tolerances, not universal human
  shuffle prescriptions. Keep previous dated reviews as history.

## 6. Finish the repository and education artifacts

- Bring the existing visualization/study project to its documented finished
  state. Use `visualizations/uv.lock`, its Makefile and README. Run tests and
  lint/preflight, render the full study course in the documented draft quality,
  inspect the slides and correct numerical, notation, layout, or render issues;
  verify documented normal release render/export and handout paths, including
  the intended light/dark variants where specified. Keep generated media out
  of Git if the repository's convention requires it; record reproducible
  artifacts/commands. Source/preflight alone is not evidence of a successful
  full render. Keep the existing scope, no unnecessary new course chapters.
- Inspect proof engineering and repo hygiene. Consolidate competing active
  handoffs and obsolete instructions, remove duplication that has a genuine
  generic replacement without breaking public APIs, update stale scripts and
  examples, and keep historical probes/seeds clearly outside production
  surfaces. Do not delete unrecoverable user work. Classify each tracked
  optional/probe target intentionally; broken exploratory artifacts must not
  masquerade as supported library modules. Fix relevant build/performance
  problems and document known expensive optional verification.
- Verify current provisioning utilities and their tests where included in
  this repo; record observed supported versions, preserve additive LeanCTX,
  Context Mode, GLLA, native tools and Lean LSP configuration. No unrequested
  global upgrades, credentials changes, provider proxy, or external installs
  unrelated to completion. Respect pinned Lean/Mathlib and repository policy.

## 7. Autonomy and recovery (binding throughout the goal)

Continue run-to-done across sessions and compaction. All tasks above are
intermediate items under this single overarching goal. Do not create another
milestone goal after finishing an item, and do not call complete_goal because
an old goal, tranche, proof, matrix subset, or test run is green.

The operator delegates routine mathematical, architectural, implementation,
modeling, finite-domain, presentation, test and proof-strategy decisions.
Do not ask the operator to choose defaults, representations, theorem names,
search caps, or recovery strategies. Choose reasonable bounds and document
assumptions. If a conjecture is false, exhibit the exact counterexample,
correct its mathematical scope and pursue a valid route; do not narrow the
end goal. A failed tactic is not a mathematical impossibility. A failed
certificate is not a lower bound. Use Lean LSP exact state/diagnostic tools,
targeted builds and the prior constructive guides. When stalled, record the
minimal goal and attempts, change representation or work on another open
row, then return. No unchanged repetitive reasoning turns or indefinitely
repeated audit/document-only commits. Respect explicit holds and mandatory
harness approval; never bypass them. Escalate only a genuine external
constraint or material user-level change that cannot be resolved otherwise,
and exhaust independent work first. Do not request routine scope decisions.

## 8. Single final completion gate

All of the following are necessary, not alternative exit criteria:

1. Full baseline inventory and acceptance ledger with every in-scope concrete
   obligation satisfied. No hidden open/partial/parked rows, no silent agent
   exclusions. Cross-check the original source documents, not just the newest
   handoff. A user-supplied external input not yet collected is explicitly
   labeled; its complete software and protocol are still required. An open
   research conjecture is not represented as a proved theorem.
2. All supported canonical Lean declarations compile with the pinned toolchain;
   canonical aggregator, targeted verification gate, optional intended targets
   (including pair), and affected reverse importers. No sorries, admitted
   results, placeholder kernels or undocumented axioms on the supported proof
   surface. Audit full quantified statements and transitive axiom dependencies
   of every headline certificate and optimizer theorem, including permitted
   closed-scalar `native_decide` dependencies and their exact scope. Avoid
   huge full-deck decision computations. Keep build and audit evidence durable.
3. All intended Python tests, exact independent regressions, optimizer/report
   and timing-input end-to-end smoke tests, tooling tests, visualization tests
   and documented build/render/export checks pass at the final revision.
   Demonstrate actual output artifacts and reproducible commands. Resolve
   defects uncovered by verification before requesting completion.
4. User-facing examples, documentation, attribution, final acceptance matrix,
   semantic audit, and final state of source agree. Clean tracked working tree;
   necessary retained historical or generated files explicitly identified.
   Commit completed work per repository coauthor policy.
5. Auditor checks the **entire final repository contract**, including original
   inventory coverage, not just the latest task list or its last completed
   batch. Require concrete evidence for each row and reject premature closure.
   Only then call the normal harness completion mechanism. An auditor rejection
   means continue implementation and repair the cited gaps, not create a new
   narrower goal.

### Boundary of the end state

This is completion of the existing repository's actionable program, not a
claim to solve all future mathematics of card shuffling. No fabricated human
measurements, no proof of refuted statements, no unrestricted infinite search,
and no promise of unknown sharp asymptotic/global actual-TV results. Those
limits do not exclude any specified finite software or theorem deliverable,
including the formerly parked ProfileCount work, robust models, measurement
software and educational artifacts. The operator wants one complete repository
handoff, not a succession of allegedly final milestones.
