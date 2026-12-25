# Standing operator direction: autonomous mathematical work to completion

Applies to the project goal in [`docs/GOAL.md`](../GOAL.md) (a proven
shuffle for any deck, within a proven factor X of the fastest) and to any campaign serving it. It was
originally written for the L0–L6 / G0–G8 foundation campaign, which is now
historical. This supplements the goal; it does not replace the goal or
authorize unrelated actions. Where this text says "contract" or "acceptance
rows", read the definition of done in `docs/GOAL.md`. The operator's intent is
that routine mathematical and proof-engineering decisions are delegated to
the agent, including decisions about how to correct false intermediate
conjectures. Do not interrupt the operator for a routine decision.

## Correct a claim, do not negotiate away the goal

An intermediate conjecture in an agent-authored proof plan or hint is not
an immutable acceptance criterion. If a conjecture is false:

1. Produce a small exact counterexample with explicit types, comparison
   law, projection, orientation, assumptions, and rational values. Check
   whether the counterexample actually addresses the required statement.
2. Find the strongest useful corrected statement you can justify. A
   counterexample to a full-state bound does not refute a projected bound.
3. Record the failed conjecture, counterexample, corrected statement, and
   any consequences in the relevant proof document / manifest. Preserve
   existing correct proofs. Refute the false assertion in Lean where
   practical; an explicitly labelled exact counterexample is better than
   pretending a false theorem has a proof.
4. Continue the corrected route. If it cannot meet the intended target,
   try a different construction. In parallel, work on other open rows.
5. For a genuinely optional research strengthening, record a defensible
   negative result rather than pursuing a false statement indefinitely.
   This does NOT authorize abandoning a nondeferred core obligation.

The goal is operational certification and completion of the mathematical
library, not proving arbitrary sentences in a draft proof strategy. In
particular, L5 calls for a useful projected pre-cut bound and an improved
bounded-family certificate (or an investigated, documented no-improvement
outcome). It does not require a false unprojected bound on permutation TV.

## Default decisions (no approval request)

- Choose proof representations, equivalent theorem formulations, imports,
  helper lemmas, tactic strategies, task order, and conservative model
  assumptions that faithfully implement the contract.
- When a proposed lemma is refuted, autonomously correct it at the right
  abstraction level. Record the change and continue. Do not propose a
  goal tweak solely because a proof hint was incorrect.
- If one branch stalls, checkpoint its exact goal, hypotheses, diagnostics,
  and attempted strategies; pick a different independently useful row.
  Revisit open core rows after their dependencies or your representation
  improve. A blocked row is not an excluded or completed row.
- If context becomes repetitive, make a small tool call immediately:
  inspect the actual Lean state, edit a scratch lemma, run a targeted
  compiler command, or switch to an independent task. Do not repeatedly
  narrate a known diagnostic. Preserve durable progress across context resets.
- Use the documented risk-tiered verification process. Record material
  modeling choices, exact checks, and build evidence rather than asking the
  operator to choose a proof method. Do not rerun expensive full audits
  after every lemma; reserve the final audit for the completed contract.

## Escalation is exceptional

Respect explicit operator holds, hard stops, safety boundaries, and the
harness's approval requirements. Never bypass the harness or manually edit
its internal goal state. Do not claim permission to take unrelated or
irreversible actions. A genuinely material unresolved change to the *user's
end goal* (not a correction to a mathematical conjecture) may require a
human decision. Exhaust useful independent authorized work first; when
possible consolidate such decisions into one closure review with evidence
and a recommended choice. Do not pause the whole campaign for a single
proof difficulty while other nondeferred work remains.

If a harness itself requires an operator decision, report that as a harness
constraint; choose the autonomous/continue route when the current grant and
available controls permit it. This policy is not a command to falsify an
auditor result or suppress an obligatory approval.

## Completion

Continue until all nondeferred acceptance rows have the intended semantics,
canonical theorem evidence, and the required verification. Preserve the
explicit exclusions (including ProfileCount/A1.2). A newly discovered false
optional strengthening is a documented mathematical result, not grounds to
relax unrelated obligations. Never turn an agent-authored deferral, a test
count, or a proof milestone into successful goal completion. Present the
final acceptance matrix and audit together; only use the normal harness
completion mechanism after the full contract has been satisfied.

### Early stopping is the main failure mode to avoid

- Finishing a work package, a ledger row, a probe, a Lean module or a
  sub-campaign is **not** finishing the project. After each one, update the
  ledger's [L, U] numbers and pick the next highest-value open lever. Do not
  write a "final" handoff.
- Since 2026-12-25 a proven gap within the targets of `docs/GOAL.md` **is** completion of
  that milestone. A gap above its target is good reporting, not a completed requirement. "Documented limitation", "deferred",
  "out of scope for this increment" and "fallback status" must never appear
  as reasons the goal is done.
- If every lever you can think of looks blocked, the project is still open.
  Write down precisely what is blocking each one, try a materially different
  mathematical approach (see the latest review in
  `docs/planning/reviews/`), and work on independent open items such as the
  defect model, other headline sizes or Lean links to production semantics.
  Only the operator can declare the goal unattainable or narrow it.
