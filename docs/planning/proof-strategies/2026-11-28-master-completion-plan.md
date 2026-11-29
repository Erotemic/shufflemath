# Master completion plan: finish the finite-deck campaign and the repository

> Reconciled at ba7ae4a: this is the original mathematical/acceptance reference, not the active queue. Read [current closure handoff](2026-11-29-current-closure-after-ba7ae4a.md) and [acceptance matrix](../2026-11-29-closure-acceptance-matrix.md). Landed L0–L3 results and fold work should not be repeated; the current matrix identifies their remaining operational bridges. ProfileCount/A1.2 is explicitly parked, while all other nondeferred core G0–G8 obligations remain required. The current goal takes precedence over obsolete execution order and optional research.


Target source `05ddae6140b9`, November 28, 2026. Supersedes execution ordering in earlier hints, not historical facts. Read the review once. This is intentionally broader than G8: `docs/problem.md` and the README's research objective include physical cost, more realistic shuffles, and communication/experiments. No requirement to solve all open research in probability. Use three companion guides, one active section at a time. Suggested names in guides are targets, not existing compiled declarations, unless explicitly identified. Source-grounded mathematical proofs are supplied; seed Lean files have not been compiled by the reviewer.

## 0. Operating rule: close interfaces, not lemma counts

At the start of each batch: read only current gate and its dependencies; locate the exact already-exported declarations using the source/leanq. Do not rebuild all history on every turn. Complete one missing bridge, check it, integrate it, and update the resume pointer. A failed strategy is not a goal to keep pursuing. If two focused attempts fail for the same elaboration reason, use the specified alternative representation; if still blocked, record exact smallest goal and advance an independent gate. Never leave a 99!-dependent WHNF check running to exhaustion. Prefer `Eq.subst`, term-level `exact`, explicit `calc`, `simp only`, and generic Type variables. Avoid global limit increases, unbounded `native_decide`, `lake update`, new worktrees, or changing the pinned toolchain.

Preserve repo policy. For a fresh checkout use the submodule and cache instructions in AGENTS.md. New files use Lean 4.34 module convention; imports narrow. Run a targeted build and changed reverse importers, then `./dev/verify_next_phase.sh` at a gate boundary. Include new canonical modules in `Shufflemath.lean` and the targeted list as appropriate. Compile seed files using `lake env lean dev/inkling-hints/2026-11-28/<file>.lean`; migrate only successful code. Report actual diagnostics. Do not add routine axiom-print scans or count placeholders as a new gate. No speculative production code. Tests are independent regressions. Preserve previous theorem names where practical and historical reviews unchanged. Commit small named batches with the *executing* model's coauthor trailer from `docs/standards/commit-co-author.md`.

## 1. Core finish line (all G0–G8 / F1–F5)

These are the remaining gates, not a mandate to redo the completed G1–G4 theory. Mark each done only with theorem name, scope, and build evidence. If a stronger equivalent existing theorem is found, cite it and check its hypotheses; skip redundant proof.

| Gate | Start from | Required deliverable | Guide |
|---|---|---|---|
| C0 status hygiene | source + this review | one current short manifest with old F/G/M gates mapped to public names, resume pointer and acceptance status; preserve historical notes | this file §4 |
| C1 explicit histogram law | `fixedPairQuotient_at`, `uniformMap_mass_card`, `mapPickEquiv`, `fixedPairOwner_filter_*`, `allocPi_card` | actual quotient mass equals guarded product-of-binomial sum for **any** finite p,c, legal i,j,k. Feasible margin tables reachable; actual stationary mass factorial law. Two-pile general-c and BL bridges; 3-pile example | A §1–4 |
| C2 arbitrary local shuffles | `glueBlocks`, `multiPile_equivFiber`, `obsAlloc`, `BinaryStableSort.powConv_pullLaw`, `gsrPermutationLaw_tv_bound` | single-pile embedded binary/large-alphabet laws; arbitrary-pile schedule; row TV bound sum choose(n_i,2)/2^t_i; zero piles and zero riffles; uniform local orbit = fiberLaw | A §5–6 |
| C3 generic physical swaps + schedules | C1,C2, `fixedPairKernelK` | literal position swap law independent of ordering; exact square with allocation Q; generic reset deletion (varying pairs/k and arbitrary preserving locals); exact ideal TV = allocation TV, finite bound with only terminal error. Deterministic or arbitrary initial law | A §7–8 |
| C4 operational 99-card cost certificate | `terminal_22_21_anyDeck`, `_22_21_eq_perPilePowConv`, `CostCertificate` | explicit list of 3 S, 22 left binary R, 21 right binary R with true distinct kernels; cost + TV together from all starts; include ordinary forward GSR variant; no dummy common kernel | B §1; C §1 |
| C5 general mixing projection | `MixingBound.positionSwapKernel_tv_run_uniform_of_law`, `uniformDeck_pushforward_eq_uniformAlloc` | position-transposition run projects to exact allocation/histogram swap kernels and inherits bound for all allocation initial laws; finite-N non-Commander example | B §2 |
| C6 ordered changing capacity | `indexedRun`, `indexedTransfer_reference`, `jointHand_conditional_mass`, `tuple_uniform_law` | unified ordered draw/deal/return/recycle operations with capacity conservation; uniform ordered reference law, projection to unordered transfer on conditionally uniform inputs, heterogeneous run and perturbation; 12-card 6/2/2/2 example | B §3–4 |
| C7 bounded optimizer | `terminalBudget_min_riffle_count`, `general_schedule_tv_gt_thousandth`, C3/C4 | exact finite search over declared schedule class, selected candidate feasibility theorem and minimum **certified cost** theorem; varying costs, k and exchange counts; no claim of global actual-TV optimum | C §2–4 |
| C8 synthesis | all | README/findings current; examples, docs, independent tests, verification and performance/refactor follow-through | §4–5 |

Recommended next batch C1a profile-count lemma (not more two-color arithmetic). C4 is a valuable independent small closure: land it if C1 hits a wall. C2 then unlocks C3 and C5. C6 is independent of most of C1. C7 can start exact arithmetic experiments in parallel. End C8 with a final manifest that states all remaining limitations. This covers the actionable G0–G8 and original finite-cost ideal/GSR objectives.

## 2. Complete the wider research program to the extent possible

Do **not** declare the whole research project completed merely because C8 passes. These stages implement the broader `docs/problem.md` §8 and `docs/measurement.md` objectives. They are after C0–C8 to avoid infinite scope creep. Conditional mathematical statements can be completed without human data. The user decides whether to collect data and whether to pursue speculative sharper mathematics.

| Gate | Deliverable | Acceptance |
|---|---|---|
| R1 | deterministic cut/resplit protocol, original practical operation | prove exact ideal reset-before-cut allocation law; finite local perturbation; compare to independently uniform subset exchange; derive a nontrivial concrete guarantee and actual cost | B §5 |
| R2 | exact descent-based GSR TV | prove single-permutation inverse/forward formula and Eulerian recurrence or provide certified finite alternative; exact tables for N=52, sizes 49/50 and several other n; compare 43 vs proposed 32 riffles | C §5 |
| R3 | biased independent labels, cut distributions, correlated/clumpy and tail models | explicit normalized distributions / position kernels, conservative bound and model separation; prove IID bias collision bound and robust perturbation/positive-component bound; demonstrate synthetic parameters with labeled scope | C §6–7 |
| R4 | measurement and reproducible optimizer | versioned schema for packet lengths, source labels, tail/cost, fitting + uncertainty policy; exact/Monte Carlo computations clearly separated; robust certificates conditional on supplied valid intervals | C §8 |
| R5 | literature and public-facing numerical artifact | reconcile citations in `references.bib` and `docs/literature.md`; README examples and caveats; CLI outputs model, parameters, sequence, cost, exact/upper-bound/empirical status; update existing study course without expanding it unnecessarily | §5 |

Higher spectral modes, optimal arbitrary human policies, sharp mixing asymptotics, tournament rules, adversarial game behavior, and global actual-cost optimality are research backlog (G9). Write precise conjectures and known counterexamples, not an artificial completed box. No data-dependent empirical conclusions without real observations. R2 may be substantial; a complete first release may document the exact mathematical derivation and reference computation as not yet formally verified. R1 is especially important because the original physical problem is about cuts as well as random subset swaps.

## 3. Deliverable theorem shape (use as regression for scope)

For fixed positions partition P, capacity n, color map c, deterministic start d, legal list of independently uniform subset exchanges E, and terminal per-pile binary counts r, with `Q_E` their actual allocation kernels, prove:

```
TV(runDeck(E ++ localBinary(r), delta(d)), UniformDeck)
 <= TV(runAlloc(Q_E, delta(obsAlloc d)), UniformAlloc)
    + sum_i choose(n_i,2)/2^r_i.
```

Use min(1, rhs) where useful. For arbitrary initial law replace delta with mu and observation pushforward. No hypothesis that the initial deck is uniform in its allocation fiber. No assumed unproved `hMembershipExchange`, no constant-row kernel, no supplied discrepancy on a specific concrete protocol. For efficient evaluation in two piles, use the starting card membership as category, and prove the allocation law is fiber-uniform over the resulting histogram by symmetry. Then plug the BL chain from segregation. For multi-piles, choose category = initial owner; it identifies the starting allocation exactly, so arbitrary schedules of symmetric, strongly lumpable allocation exchanges preserve uniform within each histogram fiber. This gives an exact macro TV reduction for **any** fixed pile capacities and chosen pair-exchange list, not merely two colors. See A §8. This is the main generalizable result of the whole campaign.

## 4. Status and proof quality cleanup

- Update a short current status page linked at the top of `docs/lean_plan.md` and `docs/agent_handoff.md`, and fix stale pointers in AGENTS.md/README in a separate commit on the host. Keep historical sections and dates as historical. Do not copy old claims into the new manifest. Source snapshot has several future-dated session notes; use commit IDs for order, not date text.
- Existing duplicate APIs: general vs Commander fiber counts, specialized `HistogramFiber` / general-c scalar normalization, fixedPairHistKernel vs fixedPairQuotient wrappers, rank vs pullback convention, obsolete constant-row probes. Do not delete them prematurely. Once general replacement compiles, prove equivalence for existing exported statements and migrate callers. Keep genuinely useful computational formulas; remove independent duplicate probability proofs after compatibility. Dist remains the distribution authority. A raw scalar matrix is a computational view.
- Audit optional/probe imports with source tooling; do not advertise `lake build` as proof that every scratch file compiles. Do not put unfinished probes on default import path. Preserve historical review documents; move obsolete scratch only if safe and useful. Benchmark affected targets cold/warm before claiming compile-time savings. Record peak RSS/timing and exact target, not an invented speedup.
- Build acceptance for every new public module: targeted `lake build Shufflemath.FiniteDeck.<Name>`, affected importers; `./dev/verify_next_phase.sh` at gate; independent Python tests. `--pair` separately opt-in if evaluating variable-exchange two-step global optimum. End-of-formalization transitive axiom review is separate and only if requested by operator (AGENTS.md).

## 5. Entire-repo final outputs

1. Canonical Lean public theorems, small examples for N=0/1, empty piles/colors, k=0, full exchange, 3 unequal piles, 52-card and 99-card examples, 12-card toy dealing. Named theorem manifest with quantified assumptions and proven/conditional/exact-computation labels.
2. Exact Python protocol evaluator, bounded search, reproducible regression fixtures and CLI. Include seed script's math tests as reference if useful; extend normal tests only after appropriate review. Exact rational final comparisons, do not use floats to assert optimality.
3. Updated `docs/findings.md`, `README.md`, `docs/problem.md` (model distinctions), `docs/measurement.md`, literature references. Include explicit costs, forward/inverse convention, selection randomness cost, uniform-vs-measured assumptions, and limitation of sufficient-bound optimization. The original Commander and Cards Against Humanity cases should be examples of arbitrary finite math, not independent libraries.
4. `docs/popular_communication.md`: explain TV as maximum probability discrepancy and equal-prior distinguishing accuracy (1+TV)/2. Seven riffles not optimal/perfect; show validated model-specific tables, no universal human guarantee. Public tool outputs cost/bound/status and feasible-operation assumptions; if no candidate in bound, say so. Start with CLI and static data, not a new heavy web framework.
5. `visualizations/` is a separate authored 155-scene study course. Preserve semantic colors and teaching contract. Update only material affected by new results (terminal reset, deterministic cuts, arbitrary piles, cost and TV distinction), run documented preflight and relevant render targets locally; no claim full presentation rendered without actual output. Do not block mathematical completion on render time or create new slides unnecessarily.
6. Final handoff: what is proved, what is conditional/model dependent, which research tasks remain (G9 and genuine empirical work), exact commands to reproduce. Do not replace the project's goal with a narrow remaining proof by accident.
