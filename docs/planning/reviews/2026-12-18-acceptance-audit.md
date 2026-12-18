# Independent acceptance audit — human-time planner, HEAD `23e3143` (2026-12-18)

Auditor: Claude Opus 5.5 (independent of the agent that did the work).
Scope: the human-time-optimal goal ([`docs/GOAL.md`](../../GOAL.md), detailed
spec `docs/planning/goals/2026-12-15-human-time-optimal-shuffling.md`).
Method: a cheap screen first, then a stop at the first decisive failure,
then a targeted mathematical assessment. Not rerun: `lake build`, the full
Python test suite, the interpreter/oracle internals, and the robust optimizer.
Rerun: `python3 dev/human_shuffle_planner/check_reference.py` (all PASS).

## Verdict: NOT COMPLETE

The decisive failure is that the goal requires an actual-TV minimum-time proof that
includes a substantive 500-card instance. At this HEAD the certified 500-card
interval (eps = 1/1000, reference profile) is **[228, 230496] s**, a gap of
about 1011x. H3 and H5 are `IN_PROGRESS`. The N = 6 exact-oracle rows are
`BOUNDED` [9, 24] / [9, 33].

| Category | Items |
|---|---|
| Done, independently checked | Reference controls; 228 s support knapsack arithmetic; 121476 s correctly demoted to conjectural (`91c7a66`) |
| Done, not independently checked | H0 interpreter, H1 oracle (N <= 4 OPTIMAL), test suite, Lean builds |
| Incomplete | 500-card (and every N >= 6) optimality; H3; H5; general optimal planner |
| Overstated | H2 "DONE": the goal lists "existing Commander families", and the planner reuses none (see below). The "proven" 230496 s rests on a paper derivation (scaffold §D1–D2) plus Python arithmetic. No Lean statement models `route_fixed` or the multi-pile macro, and `UniformAveraging.tv_run_pointMass_le_of_pair_le` takes the pair bound as a hypothesis. |
| Genuine research blocker | A mixing-*rate* lower bound valid for every plan in the grammar (needed to close any gap from below) |

## Main findings

### 1. The upper bounds are far too loose (avoidable, highest value)

The routing certificate is a pair coupling that coalesces only when two
discrepant cards land in the same pile. That gives q ~ 1/p per macro and a
bound (N-1)(1-q)^t. With uniform piles and the dense balanced 10x50 table, the
two-card "same pile?" chain has P(same|same) = 0.0816 and P(same|diff) = 0.100.
Its degree-2 contraction is therefore about **0.018 per round, compared with
1-q ~ 0.92**. The ledger's own exact measurements agree: TV reaches 1/100 at
t = 3 where the certificate needs t = 33–187. The same looseness inflates
small decks: the §4 matrix shows N = 52 at [15, 2656] s and N = 99 at
[33, 3892] s for eps = 1/1000.

### 2. Existing proved results are not used by the planner

`Shufflemath/FiniteDeck/DeterministicCutCertificate.lean`
(`deterministic99MinimalList_cost_and_tv`, line 841) already proves a
**deterministic-cut** 99-card plan in Lean: 187 riffles plus 3 size-25 cuts,
TV < 1/1000 from every start. The proof goes via the ideal q3 residual and a
physical-vs-ideal telescope. At the reference profile that is about 561 s plus
cut handling, against the planner's 3892 s. A quick recomputation with exact
repo functions (`fixed_exchange_tv`, `single_tv`) and the bound
TV <= q_X + (X+1)(d50(r) + d49(r)) suggests that about 152 riffles (X = 3, r = 19)
also certify eps = 1/1000. That figure is an auditor estimate, not run through
the interpreter.

### 3. The N = 500 analogue is the main open mathematical step

Qwen already verified that the deck law reduces to the overlap-table
(double-coset) chain. What is missing is an L^2 bound on that chain: exact
degree-k contraction from the k-card pile chains, plus a rigorous bound on the
high-degree tail. Combined with a batch telescope using exact d50(r), a rough
estimate is 3–4 routing rounds, or about 1 h of shuffling, against 64 h now.
That estimate is heuristic until the tail bound is proved.

### 4. Lower bounds

The 228 s support knapsack and the candidate 246 s (cut-tree handling) are
information bounds. A stronger, still easy, combination is available:
TV(deck) >= TV(one card's position), so every card needs at least r_min riffle
participations, the minimum that spreads one card's position eps-uniformly
across N positions using cap-sized piles and free deterministic moves. That
gives at least N * r_min / cap riffles, to which the forced cut time can be
added (separate resources). The ingredients already exist:
`ProjectionTVExclusion.lean`, `PositionKernel.lean`, `SingleRiffleMarginal.lean`.
Closing the gap fully requires a rate lower bound robust to cheap deterministic
rearrangement. That is a genuine research problem, and it is the long-term
heart of the project.

### 5. Effort allocation

Recent work (2026-12-17/18) went to lower-bound increments worth about +18 s
on 228 s, Lean ceiling arithmetic (`chunkCount`), and a deferred two-card
evaluator. Meanwhile the upper bound, off by about 1000x, received no
structural work. The promising directions are not exhausted.

## Prioritized next steps

1. **P1 — wire existing proved certificates into the planner.** Add the
   deterministic two-pile Bernoulli–Laplace family (generalizing
   `deterministic99MinimalList`: any two-pile split, any exchange count X,
   per-round riffle counts optimized against exact d_s(r)) as a planner
   family, interpreter-verified, citing the Lean theorem. Expected effect at
   N = 99, eps = 1/1000: U from 3892 s to about 500 s or less.
2. **P2 — N = 500 upper bound by an L^2 bound on the multi-pile overlap
   chain** (finding 3). Optimize per-round riffle counts: only the final round
   needs full within-pile uniformity, and earlier rounds need only the
   set-partition projection. Report the result as conjectural until the tail
   bound is proved, then formalize it.
3. **P3 — per-card marginal incidence lower bound** (finding 4), combined
   additively with forced handling time, then formalized.
4. **P4 — production semantics in Lean.** Define `route_fixed` and the batch
   kernel as `permutationActionKernel` of the production permutations, so that
   every certificate in the planner is a statement about what the planner
   executes.
5. **Then:** the rate lower bound (the real research core), the N = 6 exact
   rows, H5 robust optimality.

Deprioritize: more Lean arithmetic of `chunkCount` type, the two-card
power-sum evaluator, larger exhaustive searches, and probes that move neither
U nor L.
