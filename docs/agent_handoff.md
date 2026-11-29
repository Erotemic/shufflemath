# Active agent handoff — goal remains open

Current review baseline: `ba7ae4a2f2f5`. Goal `20261128183707-6129jh` is the operator-confirmed L0–L6 campaign, including completion of remaining nondeferred G0–G8. The operator rejected the completion checkpoint. Do not create a replacement goal, park additional obligations, or change harness state. Reconcile with live HEAD; completed work must be reused.

**Read next:** [current closure guide](planning/proof-strategies/2026-11-29-current-closure-after-ba7ae4a.md) §0, then [acceptance matrix](planning/2026-11-29-closure-acceptance-matrix.md). These are the current queue and status checklist. Start with unequal-alphabet actual-kernel soundness; if already landed, use the next open row. Read only the relevant guide sections each batch. The [literature manifest](planning/2026-11-28-literature-informed-manifest.md) records earlier results; it is not a current finish line. `lean_plan.md` and older dated handoffs retain historical details, not competing resume instructions. The previous contents of this handoff can be recovered with `git show ba7ae4a2f2f5:docs/agent_handoff.md`.

## Checkpoint — 2026-11-29 (goal 20261128183707-6129jh)

- HEAD: `f3ea033` (LLM resource tally; 3-file weighted-fold commit `1dde7e0`).
- Fresh `./dev/verify_next_phase.sh`: **green** (70 tests OK, ~11.5 s).
- This batch landed guide §2.1 (weighted-cost fold + Pareto frontier):
  `candBetterCost` / `pickCost` / `foldBestCost` / `bestCandidateCost` /
  `foldBestCost_spec` / `bestCandidateCost_feas_le` / `bestCandidateCost_16_16`
  and `paretoDominates` / `paretoFrontierCond` / `paretoFrontier` with
  `paretoFrontier_mem` / `mem_paretoFrontier` / `paretoFrontier_sublist` /
  `paretoFrontier_iff` in `Shufflemath/FiniteDeck/Optimizer.lean`. Weighted-cost
  comparison (exact + collision), (16,16) selection over `boundedFamily T`, and
  the compiled non-domination frontier are proven; old equal-cost selection
  theorems unchanged. No new axioms; no sorries. Full evaluation of the
  frontier at production sizes stays with the Python evaluator (impractical in
  Lean: each comparison costs an exact product-TV evaluation).
- Matrix/status: L4 selection, L4 cost/frontier, L3c/D direct baseline, L2a/L2b/L3a/L3b/L4 every-candidate/L5 structural landed. Still open/partial: L2c, L2d (finite pre/post + multi-round), L4 Pareto/report, L5 quantitative (66-riffle witness), L5 bias (partial), L6 core (G5/G6 partial; G7 open/not excluded), L6 audit (partial).
- Next pick (per guide §2.1 and §0): Pareto frontier + compiled report — filter candidates not strictly dominated via `List.mem_filter`/`List.any`, prove membership; wire the direct-baseline candidate in (`DirectBaseline`) and emit the 99-card report over the explicit finite family. Do not claim completion; open rows remain.
- Ignore: ProfileCount/A1.2 (operator-excluded), G9, spectral theory, empirical fitting.

## Checkpoint — 2026-11-29 (goal 20261128183707-6129jh, second pass)

- HEAD: `e55e7a4`. Fresh `./dev/verify_next_phase.sh`: **green** (70 tests, ~11.4 s).
- This pass landed guide §2.1 (compiled Pareto frontier): `paretoDominates` /
  `paretoFrontierCond` / `paretoFrontier` with `paretoFrontier_mem` /
  `mem_paretoFrontier` / `paretoFrontier_sublist` / `paretoFrontier_iff` in
  `Shufflemath/FiniteDeck/Optimizer.lean`. The frontier is exactly the
  non-dominated part of `boundedFamily T`; membership via `List.mem_filter` +
  `List.any_iff_exists_prop`; budgets are upper bounds (not exact TV). Full
  evaluation at T=32/45 is impractical in Lean (each comparison costs an exact
  product-TV evaluation) — executable frontier stays with
  `experiments/optimizer_report.py` (exact Python, 70 tests OK).
- L5 follow-up exact checks (Python): projection bound `min(1, n/4a)` holds
  (175 fair/biased laws, 88555 weighted words, 505570 deletion-event identities);
  66-riffle witness (pre 16+16, post 17+17) beats the 43-riffle certificate:
  0.000817157911249 vs the simple-sum 0.000817193563441.
- Matrix standing: L0/L1/L2a/L2b/L3a/L3b/L3c/L3c direct/L4 every-candidate/L4
  selection/L4 Pareto-structural/L5 structural landed. Open: L2c, L2d (finite
  pre/post + multi-round actual telescope), L5 quantitative Lean theorem,
  L5 bias (partial), L6 core (G5/G6 partial; G7 open), L6 audit (partial).
- Next pick: L2d actual finite pre/post (and backward telescope §3.3) for the
  actual schedule — the §3 "no fictitious ideal resets" piece. Not started.
- Excluded: ProfileCount/A1.2 (WIP preserved), G9, spectral theory, empirical
  fitting, global actual-TV optimality.

## Standing execution rules

Continue run-to-done under the existing operator authorization. After compaction, recover the live goal and next open matrix row, current HEAD and smallest outstanding lemma; do not restart the campaign. Work in small compiling batches with a named target module, preserve all user/WIP changes, no new worktrees or resets, no broad staging. If blocked twice on the same representation, use the guide's alternate construction, checkpoint the smallest obstruction and advance independent work, then revisit. Do not misclassify blocked tasks as authorized exclusions. Explicit operator holds, infrastructure recovery and hard stops remain authoritative. Report unresolved blockers if no independent work remains rather than propose completion. The final completion checkpoint requires the full acceptance matrix and audit, not one test or milestone.

Use the pinned toolchain. Targeted `lake build Shufflemath.<Module>` and reverse-importers; run `./dev/verify_next_phase.sh` at gate boundaries. Follow AGENTS.md for module conventions, quiet diagnostics, separate end-of-campaign semantic/axiom audit, and model-specific coauthor trailer. New Lean files start with `module`, use `public import` for exposed dependencies and `@[expose] public section`; if using `native_decide`, use the project's dual public/meta import pattern; avoid `private` within exposed sections. Do not unfold concrete 99! carriers or enumerate Deck 99. Independent Python checks are regression evidence, not compiled theorems. Preserve the parked ProfileCount/A1.2 WIP and the original explicitly excluded research.
