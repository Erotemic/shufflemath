# The goal of this repository

**This is the one canonical statement of what shufflemath is for.** Every other
goal, contract, campaign, ledger and handoff in this repository is either a
detailed specification of this goal or a historical milestone on the way to
it. If any document seems to disagree with this one, this one wins. The
detailed specification is
[`docs/planning/goals/2026-12-15-human-time-optimal-shuffling.md`](planning/goals/2026-12-15-human-time-optimal-shuffling.md).

## The question

> A person wants to shuffle a deck of **N** cards (any positive integer).
> They have a physical **profile**: how long it takes them to cut/split,
> riffle (possibly depending on pile size), stack, move or count cards, and
> the **largest pile they can riffle**. Given a randomness threshold
> **epsilon**, what sequence of physical operations makes the deck's full
> total variation distance from uniform at most epsilon in the **least total
> elapsed time**, and **why is no faster sequence possible?**

The answer must be an **optimal strategy** (any one, if there are ties) **plus
a proof that it is optimal**. That means a proof that it achieves the threshold
*and* that every cheaper legal strategy fails. Ideal finite GSR riffles and
deterministic handling come first. Per-operation human defects (biased cuts,
clumps, miscounts) come second, under the same time objective.

## Definition of done

The project is complete only when **all** of the following hold, each backed
by executable evidence in this repository:

1. **Declared model.** A finite operation grammar, a cost-profile schema
   (split/riffle/stack/move/count costs, possibly size-dependent, max riffle
   size, other capacities) and an actual full-deck TV objective. All three are
   frozen, documented, and implemented by the plan interpreter.
2. **General optimal planner.** For *every* N, profile and epsilon in the
   model, the planner returns a legal executable plan with its exact time and an
   **optimality certificate**. The certificate has a feasibility proof
   (TV <= epsilon) and a matching exclusion proof (every cheaper plan has
   TV > epsilon). The status is `OPTIMAL`, gap 0. Either route is acceptable:
   - a **structural theorem** that characterizes optimal strategies for all N
     and profiles (for example "an optimal plan has form F with parameters
     solving finite problem P") together with a solver for P; or
   - an **exact algorithm with proven-sound pruning** that terminates with
     L = U on every input.

   It must be practical: it has to actually produce `OPTIMAL` on the
   headline instances below in reasonable time. A correct but astronomically
   slow brute force does not meet this item.
3. **Headline instances solved to optimality**, with plans and certificates
   committed. The instances are N = 52, 99 (Commander), 100, 200, **500 (Cards
   Against Humanity scale)**, 1000 and an uneven case such as N=503 with cap
   47. Use epsilon = 1/100 and 1/1000. Use at least two materially different
   profiles, plus one size-dependent profile that shows a regime change.
4. **Machine-checked proofs against production semantics.** The theorems
   that justify feasibility and exclusion are proved in Lean (or checked by a
   certificate verifier whose soundness is proved in Lean). They must be stated
   over the *same* operations, kernels and costs the planner executes, not over
   an abstract stand-in. They may not be conditional on an externally supplied
   bound (such as an `hpair`-style hypothesis). Python computations are
   evidence and tests, not proofs.
5. **Defect model.** The same as items 2–4 for a declared per-operation defect
   / uncertainty model (robust optimality), with defect = 0 reducing exactly
   to the ideal case.
6. **Usable.** A CLI/API takes (N, profile, epsilon) and prints ordered human
   instructions, a time breakdown, the TV certificate and the optimality
   status. A reproducible end-to-end report covers the instances above.

## What is NOT done (do not stop here)

None of the following completes the project, however much documentation
accompanies it:

- A `BOUNDED` result [L, U] with L < U, at any headline size, however honest
  its documentation. A fallback reporting clause records status. It is not
  completion.
- `OPTIMAL` only for tiny decks (N <= 6) or only for one profile.
- An optimum over a restricted family of protocols (for example "best overlap
  routing with p <= 64") rather than over the whole declared grammar.
- Upper bounds alone, lower bounds alone, or conjectural/calibration-scale
  certificates.
- Lean theorems that are not connected to the planner's production
  semantics, or that take the hard step as a hypothesis.
- A theorem inventory, a new ledger, a scoping note, or a completed
  milestone of an older campaign (the accepted 2026-12-03 foundation is a
  foundation, not the finish line).

## Working rules that follow from the goal

- **Never declare the project complete, and never stop working, while any
  item of the definition of done is open.** A handoff or status report is
  fine. It must say **NOT COMPLETE**, give the current [L, U] and U/L for each
  headline instance, and name the next step.
- **The primary progress metric is the optimality gap** U/L (and U − L) at
  the headline instances, above all N = 500. Prefer work that shrinks it on
  *both* sides. Before starting a task, say which bound it should move and
  roughly by how much. A large gap on one side (currently the upper bound) is
  where effort pays most.
- **Reuse what is already proved.** Before building a new certificate, check
  the accepted foundation (two-pile Bernoulli–Laplace, the Commander
  certificates, telescopes, projections). Planner families should consume
  existing Lean results rather than re-derive weaker ones.
- **Prefer structural mathematics to brute force.** A general theorem that
  explains *why* a strategy is optimal is worth more than a larger search or
  another numerical pin.
- **When stuck, change approach, not goal.** If a route stalls, write down
  exactly what is blocking it and switch to the next highest-value lever.
  Refute false conjectures with counterexamples and keep going (see
  [`docs/standards/autonomous-goal-execution.md`](standards/autonomous-goal-execution.md)).
- **Only the operator can narrow this goal.** If you come to believe some
  part is unattainable, give a mathematical argument. Then carry on with the
  remaining open work and raise it with the operator. Do not quietly redefine
  "done".

## Where to look next

- Current status, numbers and gaps: [`docs/planning/human-time-planner-ledger.md`](planning/human-time-planner-ledger.md)
- Prioritized next steps: "Next steps" in the
  [ledger](planning/human-time-planner-ledger.md). Last review:
  [`2026-12-23-progress-review.md`](planning/reviews/2026-12-23-progress-review.md)
  (follows the [2026-12-18 acceptance audit](planning/reviews/2026-12-18-acceptance-audit.md))
- Mathematical scaffold: [`docs/planning/proof-strategies/2026-12-15-human-time-planner.md`](planning/proof-strategies/2026-12-15-human-time-planner.md)
- Original problem statement: [`docs/problem.md`](problem.md)
