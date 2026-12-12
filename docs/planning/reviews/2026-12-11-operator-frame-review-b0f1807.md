# Operator review supplement at b0f1807bcf42

## Preserve the progress

The candidate-dependent histogram evaluator, exact rational budget, LIST-to-quotient correspondence, and six-card pins are valuable. Do not restart them. At this revision the operational soundness and selection theorems are still missing. The five other repair consumers remain pending. The existing C1–C6/P1–P5 checks and O1–O5 checks stay frozen.

## 1. A false statement if feasibility is left unguarded

The current `genFeasible` in `GeneralOptimizer.lean` (around line 796) accepts arbitrary `GenConfig`/`t0` pairs on the basis of length, riffle counts and a quotient TV budget. Yet C4 in `dev/acceptance_20261210/consumers/optimizer_repair.lean` asks for full-deck TV soundness from **every deterministic start**, conditional only on this predicate.

This is not provable with the present predicate. With two singleton piles, one color, table `((1,), (1,))`, no exchanges and no riffles, the histogram has one state: budget = 0. The physical kernel is the identity on two permutations: TV = 1/2, not < 1/4. With two piles of two, two colors of size two, start table all ones, no exchanges, and four local riffles per pile, quotient TV = 1/3 and terminal telescope = 1/8, so budget = 11/24 < 1/2. However membership is fixed, hence actual deck TV >= 1 - 1/6 = 5/6. Merely requiring matching margins or the same number of colors and piles does not fix the issue.

Both examples are reproduced by `dev/operator_acceptance_20261211/check_frames.py`. They are valid histogram calculations but not upper bounds on a deterministic start's allocation law. TV under projection is generally a lower bound; equality needs the uniform conditional lift. `ArbitraryPileLift.ownerColor_pointMass_eq_fiberLaw` and `allocTV_eq_histTV` supply that for the original-owner frame.

### Fix by construction, without weakening the old consumer

The new `GenFrame` (line ~1121) already captures the right conditions: c=p, owner-color counts equal capacities, and the diagonal start table. **Keep the original C4 signatures.** Do not ask the operator to relax them and do not just add an unverified external hypothesis to the theorem. Make the public feasibility predicate enforce the frame, or equivalently have the certified public configuration construct the owner counts and diagonal table. The existing `GenConfig`/`t0` API can be preserved by making `GenFrame` a conjunct of `genFeasible` (move it before Budget; it depends on `genColorCount`, not on the physical proof). Implement a decidable frame check, e.g. `if h : cfg.c = cfg.p then` decide the two finite universally quantified equations else false, and prove it iff `GenFrame`. This needs no domain scan. Feasibility implies the frame, and the soundness proof can extract it. The optimizer must still support arbitrary N and pile capacities, including empty piles and zero cards; original-owner coloring is a derived coordinate system, not a restriction to 3 piles or a particular named start deck. Preserve arbitrary-color quotient evaluation as a separate general mathematical API, and only use arbitrary non-owner colors for a full allocation upper bound when the initial distribution is proved fiber-uniform (existing `fiberUniform_run_tv_eq`).

For the proof, use the existing diagonal bridge and `gen_listSum_carrier_eq`. Instantiate the physical certificate with the owner coloring of `obsAlloc d0`, then substitute the capacity equalities and frame's color-count equalities. Histograms and stationary formula depend only on those counts, not on card labels. The already-proved list evaluator correspondence and normalized stationary law identify the exact histogram term. No need to assume the actual owner coloring equals `cfg.color` pointwise for every d0. Use `gen_execTableLaw_congr_cap`, `gen_histObserve_obsAlloc`, `genDiagTable_feas`, `genStatMass_eq_stationaryForm` and `genTelescope_eq`. The six-card frame can be checked computationally.

## 2. Public legality and cutoff checks

At b0f1807 the parameter `_maxK` is ignored in `genFeasible`, and illegal steps are silently dropped by `genTableSteps` and `genExecTableLaw`, while cost still counts them. Membership in `genDomain` prevents this during the fold, but C4 is about **every feasible candidate**, and the binding contract requires legal ranges. Add a finite per-step predicate `forall t in c.seq, genStepLegal cfg.n t = true and t.2.2 <= maxK` to feasibility. This is O(length), not a domain scan. It also prevents disagreement with Python `histogram_protocol.propagate`, which raises on illegal steps. Keep k=0 on distinct piles legal (or explicitly exclude it from a positive-operation search domain with proof); do not silently alter the requested schedule. Ensure physical cost is exactly the declared cost for legal candidates, using `arbitraryPile_protocol_cost`.

`FrameContract.lean` exercises two frame counterexamples, three illegal/cutoff examples and two positive controls. The previous typed consumer is unchanged. Compile it as an additional gate. It uses the current public API and `native_decide` for tiny closed scalars, not as a substitute for a general proof. Lean is unavailable in the review environment; syntax/elaboration and actual fail-first evidence must be checked on the host. If a syntax-only adjustment is needed, preserve the statements and all positive and negative controls.

## 3. Finish the general selection and executable optimizer

The existing C5 consumer uses `genDomain cfg ...` with explicit cfg, but current `genDomain` declares cfg implicit. Align the public binder (do not weaken the type of the consumer). Prove the generic domain coverage iff local bounds/legality, use `gFolds_spec`/`gBest_eq_none_iff`, and prove selected-candidate soundness and nonempty given an accepted member. Prove cost correspondence; the binding contract also requires weighted costs and Pareto guarantees, not just unit cost on the generic domain and weights on Commander. Reuse MixedSelection's rational-cost framework. Demonstrate an executable selected result on a genuinely nontrivial manageable non-Commander domain, not only an existential result about a huge list.

The current alphabet at (p=3, maxK=1, all capacities=2) is 12 ordered triples, including zero steps, so the raw domain (maxLen=12,maxR=14) has `3375*sum(12^j,j=0..12) = 32827460741305875` candidates. Do not run this as a flat list. Its symbolic selection theorem is useful but does not show practical execution. Reuse/carry each prefix's histogram law and compute its TV once per sequence, not once per terminal vector. First choose manageable small cutoffs for end-to-end tests. Symmetry of pair orientation, removing zero-exchange steps under nonnegative costs, merging exact equal laws with sound cost bookkeeping, and terminal allocation of riffle counts are potential proven search reductions. Do not prune merely because a prefix's current TV is too large. No requirement to solve the astronomical raw six-card domain by brute force.

## 4. Retire the old unsafe selector; finish the other obligations

`WitnessSelection.lean` remains unchanged and the legacy shared-budget selector still exists. Do not expose it as an operational optimizer or use it for recommendations. Retire or explicitly quarantine it as historical conditional arithmetic, preserving fail-first evidence. The old `driver_current` branch in `check_witness_optimizer.py` treats retired API as non-gating, but currently checks for the OLD defect if it still compiles. Keep its historical evidence; do not engineer the new implementation to satisfy a demand that the old defect still occur. Any change of that historical driver path needs a documented explanation and preserved evidence. The repaired C1–C6/P1–P5 checks must pass.

Then finish O1–O5 using the existing typed consumers and prior proof guide, including real physical correlated cut-first forced-tail semantics, positive-component minorization, robust operational controls, and periodic negative/positive control. Those are still binding, not new research. Rerun the complete final gate and regenerate the evidence at the actual candidate revision only after all remaining obligations are verified. No need to regenerate render artifacts on every intermediate proof commit.

## Running the supplement

```bash
python dev/operator_acceptance_20261211/check_frames.py
# This reproduces the independent rational counterexamples; it does not test Lean.
python dev/operator_acceptance_20261211/check_frames.py --lean
# This additionally elaborates the production predicate consumer and must pass after repair.
```

The original three operator packs, the December 10 consumer and its fail-first evidence are unmodified by this overlay. The supplemental test does not alter production source. Review findings apply to b0f1807bcf42; adapt only syntax if later commits change interfaces, with no loss of semantic checks.
