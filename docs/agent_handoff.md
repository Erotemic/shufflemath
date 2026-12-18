# HISTORICAL — this handoff is not the current goal

> **Read [`docs/GOAL.md`](GOAL.md) instead.** Everything below records the
> December 2026 *foundation* campaign (contracts of 2026-12-03 / 2026-12-07),
> which was accepted as a milestone at `55face78f7e7`. That campaign's
> "completion" is **not** completion of the project. The project goal is the
> provably time-optimal shuffling planner in `docs/GOAL.md`, which is NOT
> COMPLETE. Current status lives in
> `docs/planning/human-time-planner-ledger.md`.

# (Historical) Agent handoff — final repository completion

**Contract:** `docs/planning/goals/2026-12-03-repository-final-completion.md` — the binding
verification contract for the active run-to-done goal (goal `20261203162023-wiz03m`). It
supersedes all earlier narrow goal boundaries and the old ProfileCount/A1.2 operator
exclusion. **Do not create a replacement goal**, park obligations, or narrow scope.

**Living ledger:** `docs/planning/final-repository-acceptance.md` — the single canonical
completion ledger (stable IDs, dependencies, acceptance criteria, statuses, evidence).
Update it as rows close; do not edit it to hide work.

**Current state at `b397cde` (refreshed 2026-12-05; R1 deterministic-cut certificate landed):** the final-completion contract is under active
execution. Since the e593650 baseline, landed:

- **Task 3.2 / R1 — the deterministic-cut certificate (2026-12-05, `7f6fee4`):**
  `deterministic99MinimalList_cost_and_tv` now proves, for EVERY deterministic start deck
  `d` and all nonnegative costs `c`, `cCut`, that the canonical 187-riffle list (three
  (24,23) phases + one (23,23), three size-25 cuts interleaved) HAS cost
  `95 * c 0 + 92 * c 1 + 3 * cCut` AND TV strictly below `1/1000` (physical-vs-ideal
  telescope `deterministic99MinimalList_physical_vs_ideal_tv_le` at `f247aea` + the ideal
  q3 residual `deterministic99IdealList_tv_le_q3` via the landed observation-square identity
  `deterministic99IdealList_apply_eq_run` — no new mixing theorem, no q4, no full-deck
  enumeration). The immutable operator consumer `dev/operator_acceptance/DeterministicContract.lean`
  compiles all three theorems (`deterministic_list_spec` trio-only; `deterministic_cost_tv`
  standard + documented `native_decide`; `fixed_position_cut_square` trio-only);
  `bash dev/operator_acceptance/run.sh` is green (9106-job aggregator, 258 Python tests, 31
  visualization tests). The deeper deck-level identity `U D_i H = Q_i U` (deterministic cut
  vs uniform subset exchange — C2-orbit / HandSecrecy transport) remains genuinely open and is
  recorded as research residue. The extra obligations (spec, square, cost, TV) match the
  independent operator contract exactly; no `sorry`, no weakened propositions.

Landed this tranche:

- **Task 5 (finite imperfect/robust models, R2/R3):** (5.1) exact descent-based tables
  at N=52/49/50/99 + visualization-model cross-check + 43-vs-32 certificate comparison
  (`experiments/exact_tables.py` + `tests/test_exact_tables.py`); (5.2) biased IID
  categorical-label model — zero-probability labels (p=0 fibers), p=0/1/degenerate edges,
  exact identity-mass check (sum = 1), varying-pass conservative upper bound, certified
  parameter-ball interval bound TV(p) + n*delta/2 (`experiments/biased_labels.py` +
  `tests/test_biased_labels.py`, 10 tests); (5.3) general cut-size law — normalized finite
  word law (Vandermonde identity, exact for N in {4,7,10,20,50,99}), exact Fubini/TV
  identity (direct wK pushforward = wK-mixture of per-k laws), pushforward comparison
  (TV wK vs uniform-k at N=5,m=2 = 0.266667) (`experiments/cut_size_law.py` +
  `tests/test_cut_size_law.py`, 8 tests); (5.4) clumpy/dealer/correlated source-word model —
  history-conditional Markov generator (q=1 deterministic, q=0 anti-correlated),
  order-preserving interleaving (both piles preserve internal order), finite discrepancy
  bound (TV clumped vs IID, exact), conservative perturbation guarantee (composed TV ≤ source
  δ, exact) (`experiments/clumped_sources.py` + `tests/test_clumped_sources.py`, 10 tests);
  (5.5) robust finite protocol bounds — parameter sets + mixtures + cost/bound intervals +
  certified/failure/unknown status + synthetic sensitivity grid (`experiments/robust_bounds.py`
  + `tests/test_robust_bounds.py`, 12 tests). All exact-rational; not Lean theorems.
- **Task 6 (G9 spectral / first-mode / lower-bound diagnostics):** (6.1) first-mode lower
  bounds for arbitrary pile configs — closed-form first-mode factor verified exactly for
  arbitrary (N,m,k); exact minimizing-exchange count (Commander pin k=25 reproduced; even
  splits give k = N/4 with λ₁ = 0 exactly; N=50,m=25 → k=12) (`experiments/spectral_first_mode.py`
  + `tests/test_spectral_first_mode.py`, 7 tests); (6.2) exact first-mode eigenfunction
  identity verified at every admissible state (small N=6,9 + the Commander specialization
  N=99,m=50,r=49,k=25, λ₁ = -1/98), finite spectral comparison (row-stochasticity, weights
  nonnegative), synchronous-coupling comparison (marginal TV converges geometrically at the
  first-mode rate) (`experiments/spectral_higher_mode.py` + `tests/test_spectral_higher_mode.py`,
  8 tests); (6.3) full attribution — `docs/planning/research-questions-g9.md` — established
  first-mode identity (compiled) vs genuinely open higher-mode/spectral-gap/mixing-time items
  stated as research questions, not placeholders.
- **Task 3.2 companion:** deterministic fixed-size cut laws (involution TV=0, uniform-law
  preservation TV=0, pre/post membership TV=1, different-k TV=1) —
  `experiments/deterministic_cut_laws.py` + `tests/test_deterministic_cut_laws.py` (7 tests).
  **Task 3.2 LANDED (2026-12-03):** `Shufflemath/FiniteDeck/IdealResetCut.lean` — the exact
  ideal reset-before-cut law `U D_i H = U` (composition: cut preserves the uniform law, then
  the reset leaves it uniform) plus the exact allocation-preservation identity, the fiber-card
  mass identity, kernel idempotency, uniform-stationarity, and the repeated-composition law.
  The deeper identity `U D_i H = Q_i U` (deterministic cut vs uniform subset exchange —
  needs the C2-orbit / HandSecrecy transport) remains genuinely open (R1).
- **Task 10 (docs refresh):** README (final-system status), findings.md (December 2026
  spectral-attribution section), problem.md (first-mode spectral statement now proved in
  Lean), measurement.md (task 7 status), literature.md (clumped-model companion),
  popular_communication.md (task 8 CLI status), study_course.md (task 9 render status),
  crosswalk (December 2026 attribution note).

Open: Task 3.2-remainder (uniform subset exchange after ideal reset vs deterministic cut — genuinely open Lean work, C2-orbit / HandSecrecy transport), Task 12 (final gates + acceptance-matrix closure + final audit). Hygiene (11), measurement (7), recommendation CLI (8), visualizations (9), docs refresh (10) all complete. R1 kernel-level certificate LANDED 2026-12-05 (see above).

The 2026-11-29 closure matrix below is history, not the current queue.

**Standing operator direction:** read `docs/standards/autonomous-goal-execution.md`. Resolve
false intermediate conjectures autonomously, continue independent open tasks instead of
requesting routine decisions, preserve the actual acceptance contract. This does not
override explicit holds, hard stops, or harness approval requirements. Do not alter `.pi-glla`
from these docs.

---

# Historical handoff (pre-final-contract; history, not queue)

# Active agent handoff — goal remains open

Current review baseline: `ba7ae4a2f2f5`. Goal `20261128183707-6129jh` is the operator-confirmed L0–L6 campaign, including completion of remaining nondeferred G0–G8. The operator rejected the completion checkpoint. Do not create a replacement goal, park additional obligations, or change harness state. Reconcile with live HEAD; completed work must be reused.

**Read next:** [current closure guide](planning/proof-strategies/2026-11-29-current-closure-after-ba7ae4a.md) §0, then [acceptance matrix](planning/2026-11-29-closure-acceptance-matrix.md). These are the current queue and status checklist. Start with unequal-alphabet actual-kernel soundness; if already landed, use the next open row. Read only the relevant guide sections each batch. The [literature manifest](planning/2026-11-28-literature-informed-manifest.md) records earlier results; it is not a current finish line. `lean_plan.md` and older dated handoffs retain historical details, not competing resume instructions. The previous contents of this handoff can be recovered with `git show ba7ae4a2f2f5:docs/agent_handoff.md`.

## Checkpoint — 2026-12-02 (L6 audit addendum + matrix refresh + docs refresh)

- **Landed: 2026-12-02 L6 axiom-audit addendum** (`docs/planning/reviews/
  2026-11-29-headline-certificates-axiom-audit.md`): re-ran `#print axioms` at HEAD
  `fba2a79` (after 68271a1, 986255f, 9dc951b, a947aaf — byte-identical) over the
  post-f7e8efb headline layer — PhysicalProtocol surface, the G6
  composite `pileActualProtocol_tv_pointMass_uniform_le_telescopeBound`, the
  RandomCutSchedule/CommanderBridge unconditional 66-riffle certificate,
  PositionSwapCommute commuting square, ToySchedule, fiber-lift identities,
  TieRankEquiv mass preservation, TwoPileComposition allocation-valued bounds,
  ConditionalTV. Result: everything is trio-only except the three
  unconditional-witness theorems (trio + one documented closed-scalar
  `native_decide` axiom, `projectedPreError_simple_scalar_99_50_49`) — no `sorryAx`,
  no custom axioms, no new family.
- **Matrix refresh (G0/C0 + L6 audit)**: gate-green evidence recorded — gate re-run
  green at HEAD `fba2a79` (full build of the canonical target list incl. PhysicalProtocol
  + TwoPileHist + 79 Python tests OK); the headline-certificate axiom audit was re-run
  at `fba2a79` (fourth re-run, byte-identical to the recorded table: zero `sorryAx`,
  zero errors, 28 declarations, trio-only except the three unconditional-witness
  theorems + one documented closed-scalar `native_decide` axiom).
- **README.md refresh**: "Where work stands" records the compiled L0–L6 state (not
  the stale October 21 fiber-identity-still-open framing) and points the docs map
  at the closure matrix and guide.
- **Handoff correction**: the stale "Next pick" directed "prove the per-pile rank-law
  bound TV(biasedRankLaw p, gsrPermutationLaw n) ≤ n·pmax/4 (TRUE, numerically
  verified)" — that bound is NOT TRUE in general (exact-computation pin: fails for
  the degenerate point-mass case at n=3, a≥7; TV = 1 − C(a+n−1,n)/a^n exceeds
  n·pmax/4; e.g. a=7: 0.755102 > 0.750000). Corrected to the honest L6-closure
  next pick; stale preamble claims fixed.
- **New G6 composite theorem** (committed `7151d12`):
  `pileActualProtocol_tv_pointMass_uniform_le_telescopeBound` — the honest
  deterministic-start full-chain bound `TV(actual@d, uniform) ≤ pileTelescopeBound p n a + TV(ideal@d, uniform)`,
  via the triangle + the pointMass telescope bound. The ideal side is carried
  (it is genuinely nonzero at a deterministic start); the per-pile
  `pileIdealKernel_tv_pointMass` / `pileFiniteKernel_tv_pointMass` identities remain
  the building bricks for it.
- **Current open items**: final clean-HEAD re-run of the headline-certificate axiom
  closure + the docs/exports/tests refresh recorded. Final closure evidence at HEAD
  `fba2a79`: gate green (full build + 79 Python tests), axiom audit byte-identical
  (zero `sorryAx`), aggregator `lake build Shufflemath` clean (9090 jobs) — see the
  G0/C0, G0/C0-AGG and L6-audit rows in the matrix. §4.4 per-pile rank-law bound is
  documented-blocked (not TRUE in general — see the L5 row and the pin). Toy closure,
  per-pile telescope, PhysicalProtocol, the unconditional 66-riffle certificate, the
  G5 feasible-table construction, and the aggregator surface record all landed this
  session's lineage.

## Checkpoint — 2026-12-02 (§5.4 feasible-table allocation construction)

- **Landed: the §5.4 feasible-table allocation construction** in new canonical module
  `Shufflemath/FiniteDeck/FeasibleTable.lean` (wired into `Shufflemath.lean` and
  `dev/verify_next_phase.sh` after `HistogramCounts`; standard axioms only —
  `propext` / `Classical.choice` / `Quot.sound`; no `sorry`, no `native_decide`, no
  `Fin p × Fin c`-dependent-sigma owner construction).
- **Recipe** — for a feasible table `T : Fin p → Fin c → Nat` (column sums = color
  counts `hC`, row sums = pile capacities `hT`):
  - `feasibleFiberEquiv color j : {x // color x = j} ≃ Fin (colorPartition color j).card` —
    the color-`j` fiber is equivalent to `Fin` of its size (`Fintype.equivOfCardEq`).
  - `feasibleCell color T i j` — the cards of color `j` in pile `i`: the positional
    block partition `blockCap (colorPartition color j).card p (T · j) i` transported along
    `feasibleFiberEquiv color j` back to the deck.
  - `feasibleCell_card` — the cell holds exactly `T i j` cards (`card_image_of_injective`
    + `blockCap_card`).
  - `feasiblePile color T i` — the union over colors of the pile-`i` cell;
    `feasiblePile_isPartition` proves it is a genuine `IsPartition` (cover via
    `blockCover` on the fiber color of each card; disjointness via
    `blockUnique` on the per-color fiber).
  - `feasiblePile_card` — pile `i` holds exactly `∑ j, T i j` cards (pairwise-disjoint
    color cells, `card_biUnion`, then `feasibleCell_card`).
  - `feasibleAlloc color T hC hT : Allocation N p n` — the allocation with pile
    capacities `n i = ∑ j, T i j`, realized as `Allocation.ofPartition` on
    `feasiblePile`, capped along the `funext fun i => (feasiblePile_card …).trans (hT i)`
    capacity equality (the same `heq ▸` pattern as `blockCap`/`nonemptyOfSumCapacities`).
  - `feasibleAlloc_ownerCell` — the exact allocation-level identity
    `univ.filter (owner x = i ∧ color x = j) = feasibleCell color T i j` — the cell of
    the realized allocation is exactly `T i j` cards.
- **Why it matters** — the §5.4 feasible-table allocation construction is the positive
  direction of G5/C3: the marginal identities establish that any allocation's cells have
  column sums = color counts and row sums = capacities; the new module establishes the
  converse (a feasible table is realized by a genuine allocation) with the exact
  per-cell finset identity. Standard axioms only, no `native_decide`, no 99!
  enumeration.
- **Extended (this session, §C1c): reachability of every feasible table + stationary
  mass link.** `FeasibleTable.lean` gains a §C1c section — `feasibleAlloc_ownerHist`
  (the realized allocation's histogram cell at `(i,j)` is exactly `T i j`),
  `feasibleAlloc_cellSet_card` (cell finset cardinality per cell),
  `feasibleTable_reachable` (every feasible table is realized by a genuine
  allocation), `feasibleAlloc_signedHist` (the signed-histogram representative is the
  table `T` in signed coordinates), `feasibleTable_reachableHist` (the
  reachable-quotient inhabitant — the natural representative for the histogram-kernel
  API), and `feasibleTable_stationary_mass` (the composed factorial stationary margin
  for the realized allocation: `(∏ n_i! · ∏ r_j!) / (N! · ∏ H(i,j)!)` with `H(i,j) = T i j`,
  via `histogram_stationary_mass` composed with the cell-card identity — standard
  axioms only). The G5 "stationary mass link" remaining item is now landed.
- **Remaining explicitly open (not parked):** L6 closure — final clean-HEAD re-run of
  the headline-certificate axiom audit at campaign end + docs/exports/tests/manifest
  refresh. Toy closure (2026-12-02) and the §4.4 bound are recorded in the matrix; §4.4
  per-pile rank-law bound is documented-blocked (not TRUE in general).

## Checkpoint — 2026-12-30 (G5 histogram marginals + compiled 3-pile example)

- **Landed (this session): histogram marginal identities** in `HistogramCounts.lean`,
  after `categoryCount`:
  - `histogramColumnSum` — for fixed color `j`, the sum of per-pile cell counts
    `ownerHist color A (i, j)` over all piles equals the number of cards of color `j`
    (`(colorPartition color j).card`). Proof: per-cell filter-by-`ownerCell` expansion,
    `filter_filter`, then `sum_card_fiberwise_eq_card_filter`.
  - `histogramRowSum` — the dual identity for fixed pile `i`: the sum over colors of
    `ownerHist color A (i, j)` equals the number of cards in pile `i`.
  - `histogramRowSumCapacity` — the row sum in capacity form: `∑ j, ownerHist color A (i, j) = n i`.
  - `histogramColumnSumCategory` — the column sum in category form: `∑ i, ownerHist color A (i, j) = categoryCount color j`.
  These are the two reachable-histogram marginal identities (row capacities / column
  totals) in capacity and category form, standard axioms only (`propext` /
  `Classical.choice` / `Quot.sound`). Consequence: for any allocation, the cell table's
  column sums are the color counts and the row sums are the pile capacities — the
  reachable-marginal content of G5.
- **Landed (this session): compiled 3-pile example** in new canonical module
  `Shufflemath/FiniteDeck/ThreePileExample.lean` (wired into `dev/verify_next_phase.sh`
  after `HistogramCounts`). Concrete `N = 6`, `p = 3`, `c = 2` deck: capacities
  `(2, 2, 2)`, card `i` colored `i % 2`, owner `i // 2`. Verified by `decide`: valid
  allocation (`A3_pAlloc`), column marginals (`A3_col_card_0/1`), row marginals
  (`A3_row_sum` — via `histogramRowSumCapacity`), column marginals (`A3_col_sum` —
  via `histogramColumnSumCategory`), and the exact per-cell counts (`A3_cells` —
  1 card per `(i, j)` cell). No dependent-sigma machinery, no `native_decide`.
- **Landed (2026-12-02, see checkpoint below): feasible-table allocation construction**
  — the §5.4 positive construction, in new canonical module
  `Shufflemath/FiniteDeck/FeasibleTable.lean`. See the 2026-12-02 checkpoint below for
  the full recipe and the per-step theorems.
- **Matrix update:** `2026-11-29-closure-acceptance-matrix.md` G5 row records the
  marginal identities + the compiled 3-pile example + the feasible-table allocation
  construction; stationary-mass link remains.
- Toy closure (2026-12-02) unchanged; L2d/L5/L6-audit remain open.

## Checkpoint — 2026-12-30 (G7 transfer bridge; law side)

- **G7 conditional transfer bridge — law side landed** in new canonical module
  `Shufflemath/FiniteDeck/TransferUniformLaw.lean` (added to the aggregator and the
  targeted verify gate; standard axioms only — `propext`, `Classical.choice`,
  `Quot.sound`; no sorries, no `native_decide`).  This is the fiber-uniform-law
  identification of the B3.1 conditional transfer bridge: under a fiber-uniform
  input deck law, `obsAlloc` of the transferred deck is exactly the transfer kernel
  applied to the source allocation (transported along the block-partition
  allocation equivalence).  Reuses the canonical `allocationEquiv`
  (`PositionSwapCommute.lean`) — no duplicate equivalence.
  - `movedFiber` + `noncomputable def fintypeMovedFiber` — the fiber decks with
    moved subset exactly `U` (the moved subset is forced to be a `t`-subset of the
    source pile, a `TransferChoices` element).
  - `movedFiber_card_eq` — **per-subset fiber count is constant in the moved
    subset**: the card permutation between two `t`-subsets of the source pile is a
    bijection between the two moved-subset fibers (`d ↦ d.trans φ` /
    `d' ↦ d'.trans φ.symm`, all per-pile images and moved subsets preserved).
  - `fiberLaw_subset_mass` — the mass of a subset of a fiber under the fiber law is
    `s.card / fiber.card`, via the per-card `fiberLaw_mass` and a `sum_if_constant`
    rearrangement.
  - `fiber_card_eq_sum_movedFiber` — the fiber cardinality at `A` is the sum of
    the per-subset moved-fiber cardinalities over all transfer choices
    (`∑ U, card (movedFiber … U)`, via the fiber partition of the source fiber and
    `FiberDisintegration.sum_fiber_card` on the `movedCards` observation).
  - `movedCards_as_transferChoice` / `fiber_eq_plain` / `obsNew_transferDeck_eq` —
    the per-deck glue: the moved subset of a fiber deck is the transfer choice it
    realizes; `obsOld d = allocationEquiv hsum A` iff the plain per-pile image
    equality; the transferred deck's new-layout observation is the transferred
    allocation of its moved subset (via `transfer_obsAlloc_eq` + `Subtype.ext`).
  - `pileCard_allocationEquiv` — `pileCard (allocationEquiv hsum A) i = pileCard A i`
    (owner-preserving transport; `subtype` value is `rfl`).
  - `fiberUniform_transfer_pushforward` — **headline**: the fiber-uniform input
    law pushed forward through the transfer observation is exactly the transfer
    kernel applied to `A` (transporting the kernel's output along the new-layout
    allocation equivalence).  Proof: for `y` reachable by some transfer choice,
    the LHS mass is computed through the moved-fiber bijection
    `{d // f d = y ∧ obsOld d = allocationEquiv hsum A} ≃ movedFiber … U₀`
    (LHS = `card (movedFiber) / fiberSet.card`), the RHS mass through
    `GSR.map_injective_uniform_mass` (RHS = `1 / card (TransferChoices A i t)`),
    and the arithmetic `card(movedFiber)·card(TransferChoices) = fiberSet.card`
    (per-subset constancy + fiber partition sum) closes it; for `y` unreachable,
    both sides are `0` (no transfer choice maps to `y`, so the fiber-side filter
    is empty).
- **Verify:** `lake build Shufflemath.FiniteDeck.TransferUniformLaw Shufflemath`
  green; axiom check `'fiberUniform_transfer_pushforward' depends on axioms:
  [propext, Classical.choice, Quot.sound]`.
- **Remaining explicitly open (not parked — operator's call):**
  - G5/G6 3-pile / embedded-law foundations; C8 docs/exports/tests.
- **Toy closure (2026-12-02):** the G7 compiled 12-card toy (N=12, (6,2,2,2)) is
  CLOSED. Per-step pointwise moved identities `toy_step0_deck` / `toy_step1_deck` /
  `toy_step2_deck` / `toy_step3_deck` (positions 0–11, via the signed-block-value
  lemmas and the identity-deck pullback), the degenerate cases (`toy_discard_empty`,
  `toy_empty_source_invalid`, `toy_zero_count_cap_noop`, `toy_zero_count_deck_identity`),
  and the uniform-reference + projected-bound layer (`toyScheduleEquiv` +
  `toy_composed_deck_eq`, `toy_uniform_reference` — uniform deck law pushed through the
  whole action list is the uniform law, `toy_projected_alloc_uniform` — the projected final
  allocation law under uniform start is the uniform allocation law at the final layout,
  `toy_projected_tv_zero` — projected TV equals 0). All standard axioms (propext,
  Classical.choice, Quot.sound), no sorries; `dev/verify_next_phase.sh` green (79 tests).
  Also fixed: the verify script's ToySchedule line was a bare command (missing `\`
  continuation), so the toy was never built by the script.

## Checkpoint — 2026-12-01 (G7 transfer bridge; observation-side conditional transfer)

- **G7 conditional transfer bridge — observation side landed** in new canonical
  module `Shufflemath/FiniteDeck/TransferBridge.lean` (added to the aggregator and
  the targeted verify gate; standard axioms only, no sorries).  This is the honest
  per-deck observation law that the deck-level transfer action induces on the
  destination-allocation carrier — the observation-side content of the G7 B3.1
  conditional transfer bridge (the position-level bijection it consumes,
  `transferSlotEquiv`, was landed at HEAD 2df3b9d).
  - `movedPositions` / `movedCards` — the first `t` positions of the old source
    block, and the cards they carry (the fixed `t`-subset of positions and cards);
    `movedPositions_card` / `movedCards_card` (cardinality `t`, both via the
    half-open interval + card-image injectivity), `movedCards_mem` (card `x` moved iff
    `d.symm x` in the moved positions), `movedPositions_subset`, and
    `movedCards_subset_pileCard` (the moved subset stays inside the source pile of any
    fiber deck, image-equality form).
  - `slotEquiv_symm_eq` — the packaged `transferSlotEquiv`'s inverse is the explicit
    inverse slot map `transferSlotInv` (both directions are preimages of `v` under the
    slot map, so the equiv's injectivity identifies them).
  - `transferDeck` — the transferred deck `(transferSlotEquiv).trans d` (a card at old
    position `v` moves to new position `transferSlotInv v`).
  - `transfer_obsAlloc_owner` — **the pointwise owner identity**: for a fiber deck
    (`∀ k, (blockCap N p n k).image d = pileCard A k`), the owner of card `x` under the
    transferred deck, observed at the new layout, is exactly `transferOwner A
    (movedCards d) j x`.  Proved by case analysis on the old block of `v = d.symm x`
    (moved / source-remainder / destination / other), each branch reducing to a
    `memBlockCap_iff` membership of `transferSlotInv v` in the new block, using the
    `slotInv_val_*` value lemmas and `transferCap`/`blockCap_card` capacity equalities
    — no `native_decide`, no `Deck 99` enumeration.
  - `transferDeck_image_eq` — **the per-pile image form**: the new pile-`k` card set of
    the transferred deck is exactly the transfer-owner filter
    `{x | transferOwner A (movedCards d) j x = k}`.
  - `transfer_obsAlloc_eq` — **the allocation-level bridge**: the transferred deck,
    observed at the new layout (`obsAlloc (blockCap N p (transferCap n i j t)) …`), is
    exactly the transferred allocation `⟨transferOwner A (movedCards d) j, _⟩`
    (via `obsAlloc_eq_iff` + `transferDeck_image_eq`).
- **Verify:** `lake build Shufflemath.FiniteDeck.TransferBridge` green; full
  `./dev/verify_next_phase.sh` green (79 Python tests OK). Only the standard
  style/unused-argument warnings (same as existing canonical files).
- **Remaining explicitly open (not parked — operator's call):**
  - G7 B3.1 bridge, law side: identify the *pushforward law* — under a fiber-uniform
    input deck law, `obsAlloc` of the transferred deck equals `transferKernel` applied
    to `A` (the per-subset fiber-count / uniform-subset-law step of guide §5.3 Batch B).
    The position-level bijection (`transferSlotEquiv`) and the observation-side bridge
    (`transfer_obsAlloc_eq`) are now landed; the fiber-uniform-law identification
    itself is not.
  - G7 compiled 12-card toy: N=12, capacities (6,2,2,2) (draw→hand1 / deal→hand2 /
    discard→recycle), uniform-reference theorem for the full action list + projected
    bound, through the actual generic interpreter.
  - G5/G6 3-pile / embedded-law foundations; C8 docs/exports/tests.

## Checkpoint — 2026-12-01 (G7 transfer slot permutation; position-level transfer bijection)

- **G7 transfer slot permutation landed** in new canonical module
  `Shufflemath/FiniteDeck/TransferSlot.lean` (added to the aggregator and the
  targeted verify gate; standard axioms only): `transferSlotNat` (new position ↦
  old position — the explicit position-level transfer bijection between the
  block-partition layout at capacities `n` and at `transferCap n i j t`: the new
  source block maps to old source positions `[pi+t, pi+n_i)`, the first `t` slots
  of the new destination block to old source positions `[pi, pi+t)`, the
  remaining destination slots to old destination positions `[pj, pj+n_j)`, every
  other block pointwise), `transferSlotInv` (old position ↦ new position, via
  `blockCover` + `blockUnique` for the unique old block and the drawn/remaining
  split at `pi + t`), the full pair of cancellation theorems `slotInv_slotNat`
  (new → old → old) and `slotNat_slotInv` (old → new → old) proved by case
  analysis on the new/old block membership (new source / destination-first-t /
  destination-remaining / other) — 31 pointwise `*_val_*` lemmas reduce each
  branch, `memBlockCap_iff` handles the half-open intervals, and
  `prefixCap_le_total` handles the `N`-bounds — and the packaged
  `transferSlotEquiv : Fin N ≃ Fin N` (`Equiv.ofBijective transferSlotNat` with
  the two cancellations as injective/surjective) with
  `transferSlotEquiv_apply` / `_symm_apply` / `_apply_symm`. No `native_decide`,
  no `Fin (p+1)` ceiling, no 99! enumeration. HEAD 2df3b9d.
- **Verify:** `lake build Shufflemath.FiniteDeck.TransferSlot` green; full
  `./dev/verify_next_phase.sh` green (79 Python tests OK, ~11.8 s). Only the
  standard style warnings (letI/letI-in-proof, unused-simp-argument — same as
  existing canonical files).
- **Remaining explicitly open (not parked — operator's call):**
  - G7 B3.1 conditional transfer bridge: fiber-uniform input ⇒ the transfer kernel
    (ordered deal/draw/recycle through the physical `act` kernels; guide §4/B3.1
    and the master plan C6) — the position-level bijection it needs (`transferSlotEquiv`)
    is now landed; the conditional bridge itself is not.
  - G7 compiled 12-card toy: N=12, capacities (6,2,2,2) (draw→hand1 / deal→hand2 /
    discard→recycle), uniform-reference theorem for the full action list +
    projected bound, through the actual generic interpreter.
  - G5/G6 3-pile / embedded-law foundations; C8 docs/exports/tests.

## Checkpoint — 2026-12-01 (G8 capacity-vector + histogram-chain; G7 heterogeneous telescope)

- **G8 follow-on landed** in `Shufflemath/FiniteDeck/PositionSwapCommute.lean`
  (standard axioms only): the owner-preserving equivalence
  `allocationEquiv` between `Allocation N p n` (arbitrary capacity vector `n`,
  realized as the block-partition `blockCap N p n`) and the block-partition card
  family, with `castDist`/`castDist_mass`/`castDist_tv`/`castKernel`/
  `apply_castKernel`/`run_castKernel` the transport machinery, `castKernel_swapKernel`
  (the transported swap kernel is the swap kernel — owners are unchanged),
  `uniformAlloc_castDist`, `swapKernel_tv_run_le_min_ofAlloc_general` (the inherited
  finite-`N` bound `TV(run (swapKernel hN) t μ) ≤ min 1 (N-1)(1-4/N^2)^t` for EVERY
  initial law on an arbitrary capacity vector, by transporting the positional bound
  along `allocationEquiv`), and `histSwap_tv_run_le_min_ofHistLaw` (histogram-chain
  bound: `TV(histSwap-run, histStationary) ≤` the inherited allocation bound for any
  reachable histogram macrostate, via the fiber-uniform lift over the histogram
  observation). Both G8 follow-ons are now in canonical source. HEAD 19ecba4.
- **G7 perturbation landed** in new canonical module
  `Shufflemath/IndexedRunPerturbation.lean` (standard axioms only):
  `indexedTelescope` (the weighted telescope bound for a varying-carrier schedule —
  recursive, since the carrier changes each step), `indexedRun_tv_succ_le`
  (one-step: TV ≤ Dobrushin-damped previous TV + row discrepancy, via
  `Dobrushin.dobrushin_contraction` + `apply_discrepancy_bound`),
  `indexedRun_tv_le_indexedTelescope` (the `t`-step heterogeneous bound for two step
  sequences over the same schedule), and `apply_indexedKernel`
  (`apply μ (indexedKernel step t) = indexedRun step μ t` — the kernel-level form of
  the heterogeneous composite, no dependent inductive family). Added to the
  aggregator and the targeted verify gate. HEAD d4453f7.
- **Verify:** `lake build Shufflemath.FiniteDeck.PositionSwapCommute` green;
  `lake build Shufflemath.IndexedRunPerturbation` green; full `./dev/verify_next_phase.sh`
  green (79 Python tests OK, ~11.5 s). Only style warnings (letI in proofs, same
  as existing files).
- **Remaining explicitly open (not parked — operator's call):**
  - G7 B3.1 conditional transfer bridge: fiber-uniform input ⇒ the transfer kernel
    (ordered deal/draw/recycle through the physical `act` kernels; guide §4/B3.1 and
    the master plan C6). Partial foundation: the uniform-transport one-step machinery
    and `indexedTransfer_reference` are landed; the conditional bridge itself is not.
  - G7 compiled 12-card toy: N=12, capacities (6,2,2,2) (draw→hand1 / deal→hand2 /
    discard→recycle), uniform-reference theorem for the full action list + projected
    bound, through the actual generic interpreter (`check_closure_bridges.py` is the
    planned Python reference, not a Lean proof).
  - G5/G6 3-pile / embedded-law foundations; C8 docs/exports/tests.

## Checkpoint — 2026-12-01 (G8 commuting square; goal 20261128183707-6129jh)

- HEAD: `ca93d71`. Landed in new canonical module `Shufflemath/FiniteDeck/PositionSwapCommute.lean`
  (added to the aggregator and the verify gate; standard axioms only):
  - the exact allocation-level commuting square for the uniform position-swap kernel
    (guide §6.1, `2026-11-30-capstone-after-431c46b.md`):
    `deck_symm_cardTransposition` (the deck-symm of a card transposition is the
    position transposition — per-card case split),
    `obsAlloc_trans_transposition_eq_swapPiles` (pointwise, all a,b incl. diagonal),
    `positionSwapKernel_obsAlloc_eq_swapKernel` (row-level pushforward, via the
    `(a,b) ↦ (d a,d b)` relabeling + `GSR.map_bijective_uniformDist`),
    `positionSwapKernel_obsAlloc_square` (kernel square by
    `GSR.apply_deterministic` + `FiniteKernel.apply_pointMass`),
    `positionSwapKernel_obsAlloc_run_eq` (all-`t` allocation observation identity
    via `GenericQuotient.run_observation` — exact simulation, no independence assumption).
  - the inherited finite-`N` bound lifted to **every initial allocation law**:
    `swapKernel_tv_run_le_min_ofAlloc` — lift `μ` to the deck space via
    `fiberLaw obsAlloc obsAlloc_surj` (`fiberLaw_recovers` +
    `FiniteKernel.apply_comp`/`apply_id_left`), observe exactly via
    `positionSwapKernel_obsAlloc_run_eq`, apply `Dist.tv_map_contraction` +
    `positionSwapKernel_tv_run_uniform_le_min`, and rewrite the target via
    `uniformDeck_pushforward_eq_uniformAlloc_isPartition`:
    `TV(run swapKernel t μ, uniformAlloc) ≤ min 1 (N-1)(1-4/N^2)^t` for every
    positional partition and every initial allocation law.
- Follow-on (not landed): the histogram-chain TV bound
  (`histObserve_run` + `histStationary` as the observed uniform law, arbitrary
  histogram law via `GenericQuotient.representative`/`observe_representative`),
  and the general capacity-vector form of the allocation bound (the current form
  is stated for positional partitions — every feasible vector is a positional
  block partition up to type cast, so the caller can reconcile).

## Checkpoint — 2026-11-29 (goal 20261128183707-6129jh)

- HEAD: `a48101e`. Fresh `./dev/verify_next_phase.sh`: **green** (70 tests, ~11.5 s;
  the §4.3/boundary-block modules and the new §4.3 conditional-TV module
  (`ConditionalTV.lean`, in the aggregator and the targeted list) are all in the
  build). Landed this session: the §4.3 **exact conditional disagreement-TV
  layer** (`ConditionalTV.lean`) — the exact disagreement identity
  `disagreementProbability = 1 − 1 / choose b t`, the sharp conditional TV bound
  `tv ≤ 1 − 1 / choose b t`, and the small-case bound `disagreementProbability ≤ b/4`.
- Landed: **L5 quantitative §4.2 expectation** — `BoundaryExpectation.lean`: the
  inverse-from-restriction construction (`fullFromRest` / `dummyFromRest` /
  `statOfRest`), the count identities (`restBelowCount_fullFromRest` /
  `restLeCount_fullFromRest`), the key statistic identity
  (`statOfRest_restriction_eq_val`), the explicit fiber bijection
  (`boundaryFiberEquiv`), the fiber cardinality `a ^ (n - 1)` (`card_fiber_eq`),
  the fair event probability `P(i ∈ B) = 1 / a` (`uniform_prob_fiber_block`),
  the fair expectation `E|B| = n / a` (`expectedBlockCard_fair`), and — the biased
  companion — the restriction-factorizing mass identity (`biasedMass_fullFromRest`),
  the restriction total mass 1 (`restrictionTotal`), the biased event sum
  (`biasedEvent_eq_restriction_sum`), the per-coordinate biased bound
  `P(i ∈ B) ≤ pmax` (`biasedEvent_le_pmax`) and the expectation bound
  `E|B| ≤ n * pmax` (`expectedBlockCard_biased`). Standard axioms only.
- (§4.1 boundary-block characterization recorded at `e0cea73`; the §4.3 tie-rank
  *deterministic* variant is now landed (`87412d1`); the §4.3 coupling/expectation
  layers landed through `BoundaryFiber.lean`; the §4.3 **exact conditional
  disagreement-TV bound** landed this session (`ConditionalTV.lean`) — §4.4
  two-pile random-size is the active next pick.)
- Landed (committed `1d44cb8`): **L5 quantitative §4.3 deterministic prefix facts** —
  `StablePrefix.lean` (new module, imported from `Shufflemath.lean`): the
  stable-sort prefix definition `selectedPrefix` (positions with `rankVal` < k;
  `min k n` elements — `selectedPrefix_card`), the two counting bounds
  (`rankVal_le_labelBelowCount`, `rankVal_ge_labelLeCount`, via the key-order
  trichotomy), the boundary-block facts `selectedPrefix_of_label_lt` (all positions
  below the boundary label are selected) and `selectedPrefix_of_label_gt` (all
  positions above are excluded), the exact counting identity
  `rankVal_eq_labelBelow_add_sameBelow`
  (`rankVal i = L(ell i) + sameLabelBelowCount i`) and the exact membership
  characterization `selectedPrefix_mem_iff`. Standard axioms only. The §4.3a
  t-subset characterization (select boundary-label positions by same-label
  predecessor count `< t = k - L(j)`, `selectedPrefix_eq_union_boundary_fiber`,
  `selectedPrefix_boundary_card`, `boundary_t_pos_lt_fiber_card`,
  committed `2ff9cc8`) landed on top of it.
- Landed (committed `87412d1`): **L5 quantitative §4.3 tie-rank variant** — the
  same boundary-block facts under the tie-broken `tieRank` order (the plain-rank
  variant is above). New `tieRankSelected` (the positions whose tie-broken rank
  is below `k`) and, via the reindexed-rank identity
  `tieRank_apply_eq_reindex_rankVal`, the reindexed counting bounds
  `rankVal_tieRank_le_labelBelowCount` / `rankVal_tieRank_ge_labelLeCount`
  (the reindexed lower sets have the same cardinality as the plain ones, by the
  bijection σ) and the boundary facts `tieRankSelected_of_label_lt` (below-boundary
  positions selected) / `tieRankSelected_of_label_gt` (above-boundary positions
  excluded), for every tie-breaker σ. Standard axioms only.
- Landed (committed `353af14` / `105b593`): **§4.3 tie-rank card facts** —
  `tieRankSelected_card` (the tie-broken selected set has exactly `min k n`
  elements, a `k`-subset like the plain prefix) and `tieRankSelected_boundary_card`
  (exactly `t = k - L(j)` boundary-label positions are selected — the same `t` as
  the plain order). The tie-broken prefix is a `min-k-n` subset containing all
  below-boundary positions and none of the above-boundary positions, so the
  boundary-restricted card is forced. Standard axioms only. Remaining: the
  conditional disagreement expectation/TV bound (the injective case collapses to
  the plain rank via `tieRank_eq_rankEquiv_inj`), then §4.4.
- Landed (committed `e0cea73`): **L5 quantitative §4.1** — `BoundaryBlock.lean`: the
  deterministic boundary-block characterization (definition, membership, uniqueness,
  empty-or-fiber-full, cardinality, empty iff) plus the key equivalence
  (`boundaryBlock_mem_iff_statistic`) and the k-th statistic existence/uniqueness
  (`statistic_exists_unique`) for the restriction counts. Standard axioms only.
- Landed (committed `bc7868c`): **L2d actual Deck→Deck finite pre/post** (§3.2) —
  the honest Deck→Deck analogue of the allocation-conditioned `finiteActualLaw`
  surrogate. New `sourceIdealResetKernel` / `destIdealResetKernel` (the uniform
  source/destination fiber laws as Deck→Deck kernels), the actual law
  `actualFinitePrePostLaw` (`F_P ; D ; F_Q`, no fiber law), its ideal twin
  `actualFiniteIdealLaw`, the triangle bound
  `tv_actualFinitePrePost_le_ideal_add_budgets` (δP + δQ + TV(ideal, U), ideal
  leg carried as a hypothesis) and the projection lower bound
  `actualFinitePrePostLaw_tv_ge_projection` (data processing through the
  destination observation). Standard axioms only.
- Landed (committed `36903e4`): **L2c actual hypergeometric-size mixture** — the literal k-carrier `Fin (min m (N-m) + 1)` law `twoPileWK` (Fisher–Yates masses `choose(m,k) * choose(N-m,k) / choose(N,m)`), the fixed-`k` positional block swap `twoPileCut`, the k-sampled pre-cut destination-allocation law `twoPilePrecutMixture`, and the whole-mixture identity `twoPile_randomCut_mixture_mass`: for every start deck `d` and destination allocation `A`, the mixture has uniform mass `1 / choose(N,m)` — only the `k` matching the observed table contributes (`Finset.sum_eq_single` collapse), the `wK` denominator cancels against the per-`k` closed-form mass, and the final field identity closes by `field_simp`. This replaces the `w_star`-carrier ideal-shell reading for row L2c; the D.5 headline (`twoPile_randomSizeCut_ideal_apply`) is unchanged. Standard axioms only (propext / Classical.choice / Quot.sound).
- Landed this session (guide §2.1): the **weighted-cost fold** (`candBetterCost` /
  `pickCost` / `foldBestCost` / `bestCandidateCost` / `foldBestCost_spec` /
  `bestCandidateCost_feas_le` / `bestCandidateCost_16_16`) and the **compiled Pareto
  frontier** (`paretoDominates` / `paretoFrontierCond` / `paretoFrontier` with
  `paretoFrontier_mem` / `mem_paretoFrontier` / `paretoFrontier_sublist` /
  `paretoFrontier_iff`) in `Shufflemath/FiniteDeck/Optimizer.lean`. The equal-cost
  fold is the specialization; budgets are upper bounds, not exact TV. Full evaluation
  of the frontier at production sizes is impractical in Lean; the executable frontier
  stays with `experiments/optimizer_report.py` (exact Python, 70 tests OK, 66-riffle
  witness 0.000817157911249, beats the 43-riffle certificate).
- Matrix standing: L0/L1/L2a/L2b/L2c/L2d-finite-pre/post/L3a/L3b/L3c/L3c-direct/L4 every-candidate/L4
  selection/L4 Pareto-structural/L5 structural landed. Open/partial: L2d multi-round
  (sharper projection-only telescope — coarse full-order telescope landed), L5
  quantitative Lean theorem, L5 bias (partial), L6 core (G5/G6 partial; G7 open/not
  excluded), L6 audit (partial).
- Landed (§3.2 anchor, committed `59355d3`): `actualPhaseKernel` /
  `actualProtocolKernel` (finite kernel + deterministic cut, **no ideal fiber law**)
  and `actualProtocol_tv_ge_projection` — the actual schedule's TV from the
  uniform deck is at least its final destination-allocation projection. The
  ideal-reset path (`protocolKernel … true`) and the existing telescope bounds
  are untouched.
- Landed (committed `9c8766a`/`19b8bd4`): the actual-schedule **composition laws**
  — `actualPhaseKernel_map` (mapping the actual phase's output through an observation
  equals mapping the kernel law through the composed `cut;observe`) and
  `actualProtocol_apply_cons` (the law of the actual protocol on a nonempty phase list
  is the prefix phase law composed with the remaining actual protocol). These are the
  per-phase physical composition the §3.2/§3.3 telescope peels off.
- Landed (committed `9c8766a`/`19b8bd4` + telescope commit + bridge commit):
  `actualPhaseKernel_destAlloc` — the actual phase's destination-allocation law equals
  the `destMap` composition of the finite kernel law (the same observation the F.1
  identity uses), the §3.3 composition bridge.
- Landed (committed `9c8766a`/`19b8bd4` + telescope commit): the actual-schedule
  **coarse full-order telescope** (§3.3 guide-fallback) — `actualPhaseTV` /
  `actualTelescopeBound` / `actualProtocol_tv_le_telescopeBound`: the actual protocol's
  TV from the ideal reference is at most the sum of per-phase full TV charges, each evaluated
  with the ideal prefix law. Same triangle + Dobrushin-contraction structure as the
  ideal-reset telescope, with the actual phase kernel in place.
- §3.3 sharper projection-only telescope is **not applicable** to the actual
  (no-fiber-law) phase structure: the destination-allocation TV is a lower bound
  (data processing), not an upper bound, of the full-order TV between the actual and
  ideal phase laws, so it cannot upper-bound the phase-i laws; the fiber-lift
  isometry (`phaseKernel_tv_eq_projectedError`) holds only when both phases carry the
  same cut+fiber-law structure, which is the ideal-reset path — landed there as
  `protocol_tv_le_telescopeBound`. The coarse full-order bound is the honest guide-fallback.
- Acceptance this checkpoint: not complete. L2d/L5/L6-audit remain open (see matrix).
- Landed (new module `Shufflemath/FiniteDeck/TieRankCoupling.lean`, HEAD 1832d5a + 7ff6c0e):
  **§4.3 tie-rank coupling — deterministic boundary-localized disagreement and
  the uniform-source expectation layer**. Both `selectedPrefix` and
  `tieRankSelected σ` are `k`-subsets (the landed §4.3b facts), so their symmetric
  difference agrees outside the boundary block:
  `selectedPrefix_tieRankSelected_agree_outside_boundary` (agree on every position
  whose label is not the boundary label — both contain the below-boundary positions
  and exclude the above-boundary positions), `tieRankSelected_eq_below_union_boundary`
  (the tie-broken prefix is the below-boundary positions joined with its
  boundary-label positions), `tieRankSelected_sdiff_subset_boundary` (every
  disagreement position has the boundary label), `tieRankSelected_symdiff_card`
  (exact identity `|P △ Q| = 2 * (k − |P ∩ Q|)`), `tieRankSelected_symdiff_card_le`
  (deterministic coupling bound `|P △ Q| ≤ 2t`, `t = k − L(j)`), and
  `tieRank_tv_coupling` (the same-source coupling inequality — the TV between the
  plain-prefix law and the tie-broken-prefix law, pushforwards of a common
  tie-breaker source, is at most the source mass of the disagreement event).
  Plus the **uniform-source expectation layer** (7ff6c0e): `symdiffCard` (the
  disagreement cardinality), `symdiffExpectation` (its uniform expectation, as a
  card-fraction), `disagreementProbability` (the source mass of the disagreement
  event, as a card-fraction), `symdiffCard_pos_of_ne` (Q ≠ P → D > 0),
  `symdiffCard_le_two_t` (card ≤ 2t, restated),
  `disagreementProbability_le_symdiffExpectation` (P(disagree) ≤ E[D]),
  `symdiffExpectation_le_two_t` (E[D] ≤ 2t — pointwise bound + total mass 1),
  `mismatchSum_uniform` (the coupling RHS = disagreement probability under the
  uniform source), `tv_le_disagreementProbability_uniform` (tv ≤ P(disagree)), and
  `tv_le_expectation_le_two_t` (the honest chain `tv ≤ P(disagree) ≤ E[D] ≤ 2t`).
  Standard axioms only. The exact conditional expectation E_σ[D] = 2t(b−t)/b
  (`b = labelEqCount ℓ j`, `t = k − L(j)`) is now **formalized** (landed below).
- Landed (this session): **§4.3 exact uniform-source expectation** — the exact value
  `E_σ[D] = 2t(b−t)/b` (`b = labelEqCount ℓ j`, `t = k − L(j)`), formalized in
  `Shufflemath/FiniteDeck/TieRankCoupling.lean`. The proof chain: reindexing invariance
  (`labelBelowCount_reindex` / `sameLabelBelowCount_reindex`), the tie-broken rank
  characterization on the boundary block (`tieRank_boundary_rank_eq` — rank = `L(j)`
  plus the relative-rank-within-`B` count, so `tieRankSelected_mem_boundary_iff` and
  `tieRankSelected_trans_boundary` — membership in `Q σ` is the boundary-only relative-
  rank condition, equivariant under boundary-block permutations), the per-position
  marginal count (`marginal_eq` / `marginal_total` / `marginal_const_card` /
  `marginal_probability` — `M(i)` constant across the boundary block, `b · M(i) = c · t`,
  uniform marginal probability `t / b`), the exact disagreement identity
  (`symdiffCard_eq` — `|P △ Q σ| = 2k − 2|P ∩ Q σ|`), the exact expectation
  (`exactExpectation` — `E_σ[D] = 2t(b−t)/b`, via the boundary-localized identity with
  the `i0`-witness marginal plugged in), and the honest chain with the exact value
  (`tv_le_exactExpectation` — `tv ≤ P(disagree) ≤ 2t(b−t)/b`). Standard axioms only
  (propext / Classical.choice / Quot.sound). The exact layer also replaces the
  previous "verified by brute-force enumeration" note.
- Landed (this session): **§4.3 joint `(R, J)` law** — `Shufflemath/FiniteDeck/BoundaryFiber.lean` (new module, not in the aggregator): the boundary-block machinery (`boundarySet` / `boundarySel` — the boundary block for label `j` and the tie-broken selected set restricted to it), the block permutation `blockPerm` (`equivXX`/`equivBX` same-card equivalences; `blockPermFn`/`blockPermFnInv` raw functions + `blockPermFn_mem_*` membership lemmas; `blockPermFn_of_blockPermFnInv` / `blockPermFnInv_of_blockPermFn` involution), its image/preimage equivariance (`boundarySel_trans_mem` — boundary-restricted membership is equivariant under boundary-block-preserving `τ`), the fiber image equivariance (`fiber_map_blockPerm` — the image of the fiber of `X` under `σ ↦ τ.trans σ` is the fiber of `X'`), and the **joint `(R, J)` law** (`boundarySel_fiber_card_const` — the fiber card is constant over `t`-subsets of the boundary block: `σ ↦ τ.trans σ` is a bijection between the fibers). Standard axioms only. This closes the optional strengthening of the §4.3 layer.
- Landed (this session, first §4.4 step): the **zero-size cut endpoint facts** in `Redistribution.lean` — `twoPileSwap_zero` (at `k = 0`, no position is moved: the `[m−0, m)` and `[m, m+0)` blocks are empty), `twoPileSwap_zero_eq_refl` (the `k = 0` cut is the identity `Equiv.Perm (Fin N)`) and `twoPileCut_zero` (the same fact at the literal k-carrier cut `twoPileCut`), the base of the "zero for endpoints" claim of the §4.4 metric coupling. Standard axioms only. The full coupling (`projected pre-error ≤ m/(4·2^r) + n/(4·2^s)`) is not landed and is not claimed.
- Landed (this session, §4.3 conditional TV): the **exact conditional disagreement layer** — `Shufflemath/FiniteDeck/ConditionalTV.lean` (new canonical module, in the aggregator and the verify script): the plain-prefix boundary-restricted subset (`plainBoundarySel` — the `t` boundary-label positions selected by the deterministic plain prefix), the constant-fiber-probability identity (`boundarySel_fiber_prob` — every `t`-subset `X` of the boundary block is the boundary-restricted selected set for exactly `|Perm (Fin n)| / choose b t` tie-breakers, so its conditional probability is `1 / choose b t`), the plain-prefix corollary (`plainBoundary_fiber_prob` — the plain prefix's boundary-restricted subset occurs with probability `1 / choose b t`), the disagreement bridges (`prefix_ne_iff_boundary_ne` / `prefix_eq_iff_boundary_eq` — the two prefixes differ iff their boundary-restricted subsets differ, since they agree outside the boundary block), the **exact disagreement probability** (`disagreementProbability_eq_one_sub` — `= 1 − 1 / choose b t`, where `b = labelEqCount ℓ j` and `t = k − L(j)`), the **sharp conditional TV bound** (`tv_le_conditionalDisagreement` — `TV(plain, tie-broken) ≤ 1 − 1 / choose b t`, chaining the same-source coupling bound with the exact identity) and the **small-case bound** (`conditionalDisagreement_le_quarter_b` — `disagreementProbability ≤ b/4`, exact for `b = 2, 3` by `choose` evaluation, trivial for `b ≥ 4` since `1 − 1/choose ≤ 1 ≤ b/4`). Standard axioms only. This closes the "conditional disagreement expectation/TV bound" remainder of the §4.3 layer.
- Landed (this session, §4.4 embedding): the **per-pile embedding evaluations** in `Redistribution.lean` — `twoPile_obsAlloc_zero_card` / `twoPile_obsAlloc_one_card` (image form: the pile-0/1 card set of the "cut " deck `(twoPileSwap …).trans e` is the image of the left/right position block under that deck) and their card-level membership forms `twoPile_obsAlloc_zero_mem` / `twoPile_obsAlloc_one_mem` (card `x` lands in pile 0 iff the cut position `D (e.symm x)` is below `m`; in pile 1 iff it is at least `m`). These are the per-pile embedding the coupling relation needs (positions → card identities via `e`, then destination membership via the cut). Standard axioms only.
- Landed (this session, §4.4 card-level selected-pair map): the **selection-pair →
  destination-membership relation** in `Redistribution.lean` — the four block defs
  (`twoPile_leftSelected` (the `[m−k, m)` suffix sent to the right), `twoPile_rightSelected`
  (the `[m, m+k)` prefix sent to the left), `twoPile_leftUnmoved` (`[0, m−k)` stays left),
  `twoPile_rightUnmoved` (`[m+k, N)` stays right)); the card-level membership forms
  (`twoPile_obsAlloc_zero_mem_start` / `twoPile_obsAlloc_one_mem_start` — card `x` lands in pile 0 iff its start-deck position is in the un-moved left block or the incoming right prefix; in pile 1 iff it is in the left suffix or the un-moved right block); the split image forms (`twoPile_obsAlloc_zero_card_start_split` / `twoPile_obsAlloc_one_card_start_split` — pile 0's card set is exactly `leftUnmoved ∪ rightSelected`, pile 1's is exactly `leftSelected ∪ rightUnmoved`); and the card-count facts (`twoPile_leftSelected_card` / `twoPile_rightSelected_card` (`= k`) / `twoPile_leftUnmoved_card` (`= m − k`) / `twoPile_rightUnmoved_card` (`= N − m − k`)). These are the relation the §4.4 product-triangle proof needs (the per-pile selected pair mapped to destination membership via the cut). Standard axioms only.
- Landed (this session, §4.4 zero-at-endpoints leg): the **k = 0 endpoint facts**
  in `Redistribution.lean` — `twoPile_obsAlloc_zero_mem_start_k0` / `twoPile_obsAlloc_one_mem_start_k0`
  (card `x` lands in pile 0 iff its start-deck position is below `m`; in pile 1 iff at least `m` —
  the zero cut moves nothing), `twoPile_obsAlloc_zero_card_at_k0` / `twoPile_obsAlloc_one_card_at_k0`
  (pile-0 card set = the left-pile cards; pile-1 card set = the right-pile cards) and
  `twoPile_obsAlloc_k0_eq` (at k = 0 the observed allocation of the cut deck is exactly the
  start-deck observed allocation — the zero-at-endpoints base of the §4.4 coupling). Standard axioms only.
- Landed (this session, §4.4 selected-pair → allocation relation): the
  **positions-to-card-identities map followed by the block exchange, stated as a
  function of the selected pair** in `Redistribution.lean` —
  `twoPile_obsAlloc_zero_card_eq_startCards_sdiff_union` (pile 0 of the cut deck =
  start-deck left-pile cards with the left selected pair removed, joined with the
  incoming right selected pair) and `twoPile_obsAlloc_one_card_eq_selected_union_sdiff`
  (pile 1 = left selected pair joined with start-deck right-pile cards with the right
  selected pair removed). This is the map the product-triangle coupling uses; the upper bound
  does not require the map to be injective. Standard axioms only.
- Landed (this session, §4.4 N=99 simple scalar): the **compiled N=99, m=50, n=49
  witness** in `Optimizer.lean` — `projectedPreError_simple_scalar_99_50_49` — the guide's
  operative simple bound at the 16+16 per-pile split: `99/(4·2^16) + productTVNum 50 49 (2^17) (2^17) / productTVDen 50 49 (2^17) (2^17) < 1/1000`, exact-numeric fact certified by `native_decide` (value ≈ 0.000817193563441, matching the guide's exact-computation). Standard axioms only.
- Landed (this session, §4.4 prefix union bound): the **two-pile prefix union bound** in `PrefixExpectation.lean` — `twoPilePrefixSource` (the independent product source of the two per-pile joint biased-label/uniform-priority laws, the §4.4 product source, generalized to unequal alphabets `aL ≠ aR`), `twoPile_prefixTV_le_union` (the joint plain-vs-tie-broken prefix TV ≤ `m·pmaxL/4 + n·pmaxR/4` — the §2.1 union bound lifted to two different marginal target types, so the per-pile bound composes across the product source), `twoPile_prefixTV_le_union_fair` (the fair uniform-label corollary — TV ≤ `m/(4·aL) + n/(4·aR)`, the guide's operative `m/(4·2^r) + n/(4·2^s)` form), `twoPile_prefixTV_eq_zero_at_endpoints` (when each pile's cut is at one of its endpoints — `kL = 0` or `kL = m`; `kR = 0` or `kR = n` — the tie-broken and plain prefixes agree pointwise, so the joint TV vanishes) and `twoPile_prefixTV_eq_zero_at_zero` (the `k = 0` endpoint, delegated through the full disjunction), and `twoPile_prefixTV_le_union_wK` (the **random-size** fair form: for `k ~ wK`, the wK-averaged fair prefix bound ≤ `m/(4·aL) + n/(4·aR)` — the per-k bound is k-independent, so the average collapses; via `Dist.pairedMixtureTV` + the per-k fair corollary + `Dist.sum_mass`; external probe verified) — plus the general **biased** sibling `twoPile_prefixTV_le_union_wK_biased` (the same wK-averaged bound for arbitrary per-pile label laws `pL, pR ≤ pmaxL, pmaxR`: TV ≤ `m·pmaxL/4 + n·pmaxR/4`; the exact form the deck-level §4.4 composition consumes; external probe verified), and the **two-pile cut-selection bound** `twoPile_cutPairTV_le_union` (the LEFT pile's suffix block `[m−k, m)` + the RIGHT pile's prefix block `[0, k)` — the actual left-suffix/right-prefix selection the two-pile cut makes; routed through the prefix law via the complement reduction `selectedSuffix = univ \ (m−k)-prefix`, exact by complement injectivity, then the joint bound via the marginal-mismatch-sum union bound on the shared product source; TV ≤ `m·pmaxL/4 + n·pmaxR/4`; external probe verified) — with the wK-averaged form `twoPile_cutPairTV_le_union_wK_biased` (the same cut-selection bound averaged with the random-size cut law; external probe verified), and the suffix-selection machinery in `StablePrefix.lean` (`selectedSuffix` / `tieRankSuffix`, complement-identity lemmas). §2.1's `mismatchMass_product_le` and `tv_maps_le_marginal_mismatch_sum` were generalized to two different marginal target types (`X ≠ Y`) to let the two-pile case instantiate cleanly; proofs unchanged. Standard axioms only; verified by external consumer probes.
- Landed (this session, §4.4 destination-allocation composition): the **allocation-level composition map + contraction bridge** in the new module `Shufflemath/FiniteDeck/DestAllocComposition.lean` (added to the aggregator and the verify gate) — `destAllocMap` (the shared deterministic observation: the physical `twoPileSwap` cut followed by `obsAlloc` over the two-pile partition), `uniformTwoPileDeckLaw` (the uniform specialization `fun _ => (a:Rat)⁻¹` of the deck-level biased law), the actual `twoPileDestAllocLaw` (pushforward of the biased deck law through `destAllocMap`) and the ideal `twoPileIdealDestAllocLaw` (pushforward of the uniform deck law through the same map), and the contraction theorem `twoPile_destAlloc_tv_le_deck` (TV of the destination allocations ≤ TV of the deck laws, via `Dist.tv_map_contraction` — the "map through the physical destination-allocation observation + contraction" step of §4.4, standard axioms only). Landed at the same time: a `DecidableEq` instance for the `Allocation` carrier (`MultiExchange.lean`, needed for `tv_map_contraction` on the allocation target). Extended this continue: the §4.4 composition chain lands the first three steps in `DestAllocComposition.lean` — the named uniform two-pile rank law `uniformTwoPileRankLaw` (uniform specialization of `biasedTwoPileRankLaw`) with the factorization `uniformTwoPileRankLaw_eq_distProduct` (= `distProduct (gsrPermutationLaw m) (gsrPermutationLaw (N-m))`, via `biasedRankLaw_uniform`); the deck-map contraction `twoPile_deck_tv_le_twoPileRankLaw` (both deck laws are pushforwards of the two-pile rank laws through the same deck map: deck-law TV ≤ two-pile rank-law TV, via `Dist.tv_map_contraction`); the product triangle `twoPile_rankLaw_tv_le_perPile` (the two-pile rank-law TV ≤ the sum of the per-pile rank-law TVs, via `distProduct_tv_subadditive` on the uniform factorization); and their composition `twoPile_destAlloc_tv_le_perPile_rankLaw` (destination-allocation TV ≤ sum of per-pile rank-law TVs — the contraction bridge composed with the deck-map contraction and the product triangle). `uniformTwoPileDeckLaw` is refactored to be the pushforward of `uniformTwoPileRankLaw` through the deck map (same content). Also landed: `twoPileDeck_pair_injective` — the deck map `z ↦ twoPileDeck N m hm z.1 z.2` is injective in the pair of within-pile permutations (the deck determines both within-pile permutations; the cancellation mirrors `embed_m_pairInjective`), establishing the deck-map contraction is lossless in information. AND landed the companion lossless equality `twoPile_deck_tv_eq_twoPileRankLaw` — the TV of the deck laws equals the TV of the two-pile rank laws, via the new general lemma `Dist.tv_map_eq_injective` in `TotalVariation.lean` (TV-invariance under an injective map: the contraction proof's only inequality, `abs_sum_le_sum_abs`, becomes an equality when the inner fiber sum is at most one element; standard axioms only). The composition `twoPile_destAlloc_tv_le_perPile_rankLaw` now routes through the exact middle step `twoPile_destAlloc_tv_le_twoPileRankLaw` (destination-allocation TV ≤ two-pile rank-law TV, via the lossless deck map), so the contraction bridge → lossless deck map → product triangle chain is exact at the middle. The remaining §4.4 work is the per-pile rank-law bound `TV(biasedRankLaw p, gsrPermutationLaw n) ≤ n·pmax/4` — **this bound is FALSE in general, do not attempt to prove it as stated** (exact-computation pin: it fails for the degenerate point-mass case at n=3, a≥7 — TV = 1 − C(a+n−1,n)/a^n exceeds n·pmax/4, e.g. a=7: 0.755102 > 0.750000; a=10: 0.780000 > 0.750000; the violation region is isolated to the degenerate case at n=3, a≥7). The composition chain (`DestAllocComposition.lean`) is landed, but its consumer (the per-pile rank-law bound) is refuted, so the §4.4 deck-level bound is honestly **blocked** — see the acceptance matrix L5 row and the pin in `experiments/rank_law_bound_check.py`. What IS landed and binding: `twoPile_destAlloc_tv_le_perPile_rankLaw` (destination-allocation TV ≤ sum of per-pile rank-law TVs), `biasedRankLaw_tv_le_labelLawTV` (loose but true), `biasedRankLaw_mass_refl_max` / `biasedRankLaw_degenerate_tv_choose` (identity-atom / degenerate anchors), the point-mass-is-max structural anchor (`gsrPermutationLaw_mass_refl_max`), and the unconditional 66-riffle certificate `randomCutSchedule_tv_lt_one_thousandth_unconditional` / `randomCutSchedule_cost_and_tv` (the certificate closes via the §3.1/§3.3 allocation-valued path, NOT the §4.4 per-pile rank-law bound).
- Next pick (current, not the stale §4.4 bound): **L6 closure** — the final clean-HEAD re-run of the headline-certificate axiom audit at fba2a79 is landed (byte-identical to the recorded table; zero `sorryAx`; 28 declarations) and the docs/exports/tests refresh is recorded (README/matrix/handoff refreshed this session). The final completion gate requires all non-excluded rows complete with actual semantic evidence, not merely listed — the matrix's L6-core/C8 rows remain the governing acceptance items; §4.4 blocked and ProfileCount/A1.2 operator-excluded are the recorded exclusions, not gaps.

  **§4.4 design note (operative form):** the closure guide (§4.4) sets the operative bound
  as the *simple sum* `m/(4·2^r) + n/(4·2^s)`, zero for endpoints, with "basic sum
  suffices first" — this is what the N=99 scalar (`99/(4·2^16) + productTV … < 1/1000`)
  uses. The F-guide (F.2) gives a *sharper k-dependent* form — `k(m−k)/2^r + k(n−k)/2^s`,
  capped at 1, via the pair-collision union bound — a different (tighter) certificate
  family. Do not mix them up: the two forms certify different bounds with different
  numbers, and silently substituting one for the other is a defect. The k=0 endpoint
  facts (landed above) are the shared base of the zero-at-endpoints leg.
- Excluded: ProfileCount/A1.2 (WIP preserved), G9, spectral theory, empirical
  fitting, global actual-TV optimality, deck-99 enumeration.

## Checkpoint — 2026-12-30 (G6/C2/C3: sequential ideal protocol headline fully proved)

- **Landed: `pileCompKernels_apply_pointMass` cons case closure** in new canonical
  module `Shufflemath/FiniteDeck/IdealResetBridge.lean` (wired into
  `Shufflemath.lean` and `dev/verify_next_phase.sh`; standard axioms only —
  `propext` / `Classical.choice` / `Quot.sound`; zero `sorry`/`admit` in the file).
  The support-family induction invariant (§2.1/§2.2 of
  `docs/planning/proof-strategies/2026-12-02-closure-after-e1d29f5.md`) — the base
  case plus the `append_singleton` case — is now fully proved end-to-end, which
  unblocks the headline `pileIdealProtocol_eq_reset` (the sequential ideal protocol
  equals the fiber-reset kernel at the block partition). The proof chain:
  `hnodup.of_append_left` + `List.disjoint_singleton` on
  `List.nodup_append'.1 hnodup` give `ys.Nodup` and `x ∉ ys`; `List.mem_toFinset`
  lifts `x ∉ ys` to `x ∉ ys.toFinset`; `simp only [List.map_append, List.map_singleton]`
  exposes the snoc shape; `rw [pileCompKernels_snoc_append N p n _ _]` (explicit
  args — bare `rw [pileCompKernels_snoc_append]` fails to infer the 5 explicit
  arguments and leaves `.p`/`.n` unsolved goals — this was the blocker) factors
  the composed kernel; `← FiniteKernel.apply_comp` moves the point-mass through;
  the IH substituted via `rw [hIH]` (explicit type annotation, not bare `have :=`);
  `rw [apply_pileIdealKernel_on_support_map N p n hsum d ys.toFinset x hyx_mem_fs]`
  rewrites the `.map`-of-kernel into `.map` of `.uniformDist (insert x ys.toFinset)`;
  a local `htop` (`ext z; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton,
  Finset.mem_insert]; tauto` — the IFF `z ∈ ys ∨ z = x ↔ z = x ∨ z ∈ ys`) rewrites
  the RHS support family; the goal closes by `rw [htop]` (the two `.map` sides are
  definitionally identical).
- Verified: `#print axioms` for both `pileCompKernels_apply_pointMass` and
  `pileIdealProtocol_eq_reset` gives trio-only (`propext` / `Classical.choice` /
  `Quot.sound`) — no `sorryAx`, no custom axioms. Full build green — 9092 jobs.
  `./dev/verify_next_phase.sh` green (84/84 tests).
- This is the C2/C3 physical-schedule closure deliverable's proof spine; the
  remaining C2/C3 items (physical fixed-pair observation square, heterogeneous
  composition, generic terminal certificate, six-card non-Commander certificate)
  remain open.
- Next pick: continue the C2/C3 closure — physical fixed-pair subset-exchange
  observation square (guide §3.1/§3.2) and the heterogeneous schedule composition
  + generic terminal certificate (§3.3).

## Checkpoint — 2026-12-03 (R1/L2d-multi: deterministic fixed-size cut protocol)

Landed `Shufflemath/FiniteDeck/DeterministicFixedCut.lean` (aggregator-wired in
`Shufflemath.lean` + `dev/verify_next_phase.sh`; full build green, 9099 jobs,
99 tests + 2564 subtests OK, new `tests/test_deterministic_fixed_cut.py` 9/9).

**Kernel/execution layer (the ordered-deck cut, no entropy):**
- `fixedCutDeck` — the deterministic fixed-size cut as a pure bijection on
  `Deck N` (`twoPileSwap.trans d`): swaps `[m−k, m)` ↔ `[m, m+k)`, fixes everything else.
- `fixedCutDeck_involutive` — deck-level involution; `fixedCut_mapTwice` — law-level
  involution; `fixedCutDeck_injective` + `fixedCutEquiv` — bijection;
  `deterministicCutKernel_involutive`-equivalent (map-twice).
- `uniformDist_map_fixedCutDeck` + `uniformDist_apply_deterministicCutKernel` — the
  uniform law is invariant under the deterministic cut (pushforward of uniform by a
  bijection is uniform).
- `deterministicCut_tv_uniform_eq` + `deterministicFixedCutKernel99_tv_uniform_eq` —
  **TV invariance for any start law**: TV(μ through D, uniform) = TV(μ, uniform); the
  cut injects no entropy. Concrete 99-card specialization
  `deterministicFixedCutKernel99 k hk0 hk1` (50/49 split) preserves the uniform law and
  TV.
- All key theorems verified trio-only (`propext, Classical.choice, Quot.sound`) via
  `#print axioms`.

**Scalar/cost layer (four-phase costed protocol):**
- `phaseCollisionBudget rL rR = 1225 / 2^rL + 1176 / 2^rR` (C(50,2)/2^rL + C(49,2)/2^rR).
- The two documented four-phase schedules: `fourPhaseMinimalSchedule`
  (3×(24,23) + 1×(23,23) = **187 riffles**, `< 1/1000`) and `fourPhaseBalancedSchedule`
  (4×(24,23) = **188 riffles**, `< 1/1000`).
- `fourPhaseCutBudget_minimal_lt_thousandth` and
  `fourPhaseCutBudget_balanced_lt_thousandth` — exact `< 1/1000` budgets.
- `fourPhaseMinimal_fewer_riffles_than_balanced` (187 < 188) and
  `fourPhaseCutBudget_balanced_lt_minimal` (balanced has the tighter sufficient bound —
  the 187-riffle schedule's advantage is its lower action count, confirmed by the doc's
  187-vs-188 table).
- Cost export: `deterministicCutProtocol` (4 phases, 3 cuts, r riffles);
  `deterministicCutProtocol_cost` = `3 * c_cut + riffleCount phases * c_riffle`;
  `deterministicCutProtocol_minimal_cost` = `3 * c_cut + 187 * c_riffle`;
  `deterministicCutProtocol_balanced_cost` = `3 * c_cut + 188 * c_riffle`; nonnegativity.

**Update 2026-12-05 — physical-vs-ideal TV leg landed (f247aea).**
`deterministic99MinimalList_physical_vs_ideal_tv_le` (in `DeterministicFixedCut.lean`)
is now a landed production theorem: for every start law `μ`, the physical
canonical list's `kernelOfCosted` is within `3 * pileTelescopeBound … (24,23) +
pileTelescopeBound … (23,23)` total variation of the ideal-composition kernel
(physical phases interleaved with the three deterministic cuts, then the ideal
phases interleaved with the same cuts) — proved via the per-phase physical-vs-ideal
telescope + ideal-kernel Dobrushin contraction + per-cut TV invariance (cuts are
injective permutations). Verified trio-only, build green, 258 Python tests pass,
no sorry. The ideal-side residual for the four-phase cut composition —
`TV(apply pointMass d (ideal-chain), uniformDist)` — is **not** bounded in-repo;
q3 is only proven for the Gate 6 three-round membership kernel. It remains the
missing piece of `deterministic99MinimalList_cost_and_tv` (cost + TV < 1/1000).
**(SUPERSEDED: below — the ideal side landed the same day via the observation-square
route, and the cost+TV certificate is now green in the immutable consumer.)**

**Update 2026-12-05 (later) — R1 TV leg landed; operator gate green.**
The missing ideal-side residual was proved WITHOUT new mixing mathematics: the
four-phase ideal list collapses EXACTLY to three iterations of
`TerminalReset.L` (H;D;H = L, L;H = L, via the landed obs-square +
membership forget injectivity + physicalCut_forget_pushforward; no q4). The
landed theorem `deterministic99IdealList_apply_eq_run` gives the list identity
for every input law; `deterministic99IdealList_tv_le_q3` closes the ideal side
via the existing `TerminalReset.ideal3_anyDeck_tv_le_q3`.
`deterministic99MinimalList_cost_and_tv` (in DeterministicCutCertificate.lean)
now assembles cost (95*c0+92*c1+3*cCut) and TV < 1/1000 from EVERY deterministic
start d: physical-vs-ideal telescope (f247aea) + q3 ideal residual + exact
scalar budget (3*pileTelescopeBound(24,23) + pileTelescopeBound(23,23) + q3
< 1/1000). The immutable operator acceptance consumer
`dev/operator_acceptance/DeterministicContract.lean` passes its three theorems
(`deterministic_list_spec`, `deterministic_cost_tv`,
`fixed_position_cut_square`) and `bash dev/operator_acceptance/run.sh` passes.

**Not fabricated / still open (task 3.1–3.4 remainder):**
- The exact ideal reset-before-cut law `U D_i H = Q_i U` (uniform subset exchange after
  ideal reset vs deterministic cut) — needs the C2-orbit / HandSecrecy argument; the
  deterministic cut is present in `MultiPhaseTelescope` (kernel-law-level) but the ideal
  law corollary is not proven. Also open: projection lower bound for the *deterministic*
  cut specifically (note the multi-phase composition `MultiPhaseTelescope` DOES supply the
  law-level lower bound generic-over-D), repeated-cut comparison vs uniform subset exchange,
  and the multi-phase ideal-protocol corollary `H D_1 H … D_q H = Pobs Q_1 … Q_q U`
  (only the identity `H;D;H;D;H;D;H = L^3` at three size-25 cuts is landed, proven via the
  observation-square route rather than C2-orbit/HandSecrecy transport).
- The Python-side `tests/test_deterministic_fixed_cut.py` mirrors the Lean arithmetic
  (q3 pin, riffle counts, both budgets, cost exports) — pytest and lake stay in sync.

## Checkpoint — 2026-12-03 (G5/C1/C3: ProfileCount + ProductOfBinomial integrated; R1 DeterministicFixedCut; 2.3 landing)

**Task 2.1 (ProfileCount/ProductOfBinomial integration) — landed and committed.**
`Shufflemath/FiniteDeck/ProfileCount.lean` (C1a: arbitrary-subset profile-count
theorem + pick-profile lift) and `Shufflemath/FiniteDeck/ProductOfBinomial.lean`
(C1b: product-of-binomial quotient mass for the fixed-pair kernel) were
previously untracked WIP orphans. Both now imported by `Shufflemath.lean` and
listed in `dev/verify_next_phase.sh`; both verified trio-only
(`propext, Classical.choice, Quot.sound`). Both landed with full-build green
(9096 jobs).

**Task 2.3 (C1a/C1b regression test) — landed and committed.**
`tests/test_profile_count.py`: an independent naive exhaustive-enumeration
witness of `profileFamily_card` (subset level) and `pickProfileFamily_card`
(pick level, recomputed through the explicit position-index map) — six cases
(two-pile uneven piles, single category, unrealizable profile, k=0).

**Task 3.1/3.3 (DeterministicFixedCut ordered-deck cut + projection bound) — landed.**
See the 2026-12-03 R1 checkpoint above (ordered-deck `fixedCutDeck` kernel + laws,
concrete 99-card specialization, four-phase 187/188-riffle protocol with `< 1/1000`
budgets and `3*c_cut + r*c_riffle` cost export; `actualProtocol_tv_ge_projection`
generic-over-D closes 3.3). Sub-tasks 3.1 and 3.3 complete; 3.2 (ideal reset-before-cut
law `U D_i H = Q_i U`) and 3.4 (ordered-deck operational instantiation) remain open.
(2026-12-05: the 3.2 kernel-level identity H;D;H = L / L;H = L IS now landed — see the
current-state block — and powers `deterministic99MinimalList_cost_and_tv`; only the
deeper deck-level `U D_i H = Q_i U` transport (C2-orbit / HandSecrecy) remains open.)

**Task 2.2 (C3 bridge wiring) — NOT landed.** The task refers to
`FiniteDeck/NaiveUniformBinomialBridge.lean`, which does not exist in the repo,
and the name appears nowhere in docs. 2.2 stays open with its honest scope:
thread the C1a/C1b pushforward identities through the physical fixed-pair /
terminal-reset TV bridge — a research-sized deliverable, not a bounded session.

## Checkpoint — 2026-12-03 (session summary: 1.1–1.4, 2.1/2.4, 3.1/3.3 landed; 2.2/3.2/3.4 honestly open)

**Complete this session (all built + green):**
- Task 1: ledger created at `docs/planning/final-repository-acceptance.md`, sub-tasks 1.1–1.4 verified complete (AGENTS.md + handoff point at the ledger and contract; missing-work rows present). Task 1 complete.
- Task 2.1: `ProfileCount.lean` (C1a) + `ProductOfBinomial.lean` (C1b) integrated into aggregator and committed; both trio-only axioms, full build green.
- Task 2.4: `tests/test_profile_count.py` (10 tests: 3-pile x 3-pile color matrix, zero/degenerate cases, k=0, unrealizable profile) — 109 tests + 2564 subtests OK at final HEAD.
- Task 3.1/3.3: `DeterministicFixedCut.lean` landed (ordered-deck kernel + laws + four-phase 187/188-riffle protocol + cost export); `MultiPhaseTelescope` projection lower bound generic-over-deterministic-cut closes 3.3.
- Hygiene: `.gitignore` now covers `.pi-glla/audit-jobs/` and `.pi-glla/compactor-jobs/`; tracked copies removed from the index.

**Honestly open (recorded, not faked):**
- Task 2.2: Prove arbitrary-pile/arbitrary-color fixed-pair histogram quotient mass = guarded product-of-binomial sum. The two-color version lands in `ExchangeFiber.lean` (`exchangedFiber_card_binomial`, `fixedPairKernel_histObs_mass`); the arbitrary-p/c version (general-c `exchangedFiber` card over `(Fin p × Fin c)` histograms) is a genuine research-sized theorem — the existing theorems are specialized to Fin 2 piles/colors and would need a full re-derivation through the `Finset.pi`/biUnion machinery over arbitrary `p, c`. Recorded as pending, not closed.
- Task 3.2: Exact ideal reset/cut law `U D_i H = Q_i U` (uniform subset exchange after ideal reset vs deterministic cut) — needs the C2-orbit transport argument (`HandSecrecy.handSet_uniform_law` for both piles + the fiber-preserving identity between `twoPileSwap` and `subsetExchangeKernel`); no `subsetExchangeKernel`-vs-`twoPileSwap` identity exists in the repo. Recorded as pending.
- Task 3.4: ordered-deck operational instantiation of the 187/188-riffle protocol as a concrete `List (LocalPhase 99)` with per-phase cost and prefix-sum export — the scalar/cost layer is landed; the protocol instantiation is not. Recorded as pending.
- Tasks 4–12: optimizer (4), imperfect models (5), spectral (6), measurement (7), CLI (8), visualizations (9), docs refresh (10), hygiene sweep (11.2), final verification + matrix closure (12).

**State:** 109 tests + 2564 subtests green; full build 9096 jobs green; all commits on main.

## Standing execution rules

Continue run-to-done under the existing operator authorization. After compaction, recover the live goal and next open matrix row, current HEAD and smallest outstanding lemma; do not restart the campaign. Work in small compiling batches with a named target module, preserve all user/WIP changes, no new worktrees or resets, no broad staging. If blocked twice on the same representation, use the guide's alternate construction, checkpoint the smallest obstruction and advance independent work, then revisit. Do not misclassify blocked tasks as authorized exclusions. Explicit operator holds, infrastructure recovery and hard stops remain authoritative. Report unresolved blockers if no independent work remains rather than propose completion. The final completion checkpoint requires the full acceptance matrix and audit, not one test or milestone.

Use the pinned toolchain. Targeted `lake build Shufflemath.<Module>` and reverse-importers; run `./dev/verify_next_phase.sh` at gate boundaries. Follow AGENTS.md for module conventions, quiet diagnostics, separate end-of-campaign semantic/axiom audit, and model-specific coauthor trailer. New Lean files start with `module`, use `public import` for exposed dependencies and `@[expose] public section`; if using `native_decide`, use the project's dual public/meta import pattern; avoid `private` within exposed sections. Do not unfold concrete 99! carriers or enumerate Deck 99. Independent Python checks are regression evidence, not compiled theorems. Preserve the parked ProfileCount/A1.2 WIP and the original explicitly excluded research.

## Checkpoint — 2026-12-03 (C1b profile-update identity)

- **Landed `Shufflemath/FiniteDeck/ProductOfBinomial.lean` (C1b profile-update identity)**:
  - `ownerHist_eq` — ownerHist is the pile-card color filter (defeq-exact).
  - `pileCard_fixedPairAlloc_i/j/other` — pile-i/j card sets of the exchanged allocation (i.e. the pile-card factorization `(old pile \ pick) ∪ incoming pick`), incl. the unchanged `l ≠ i, j` case.
  - `pileCard_fixedPairAlloc_filter_card_i` + `fixedPairAlloc_histCard_i_eq` — the pile-`i` filter-card identity: `card(filter (pileCard i \ pick i) h) + card(filter (pick j) h) = H_i,h - a_h + b_h` (color-`h`).
  - `fixedPairAlloc_ownerHist_i/j`, `fixedPairAlloc_signedHist_i/j` — owner/signed histogram forms of the exchanged pile-`i`/`j` diagonal at color `h` (Nat-subtraction safe: `a_h ≤ H_i,h`).
  - `fixedPairAlloc_signedHist_eq_update` — **the signed profile-update identity (C1b core)**:
    `signedHist color (fixedPairAlloc A i j k hij z) = profileUpdateH (signedHist color A) i j (pickProfile color A i k z.1) (pickProfile color A j k z.2)`.
  - Axioms: trio-only (`propext`/`Classical.choice`/`Quot.sound`); zero `sorryAx`.
  - Full build green at HEAD (9098 jobs, 0 errors); the mixed-k histogram kernel test suite passes (3 passed).
- **Not yet landed**: the full C1b quotient-mass statement — the sum over outgoing profiles `(a, b)` of `∏ j choose (H_i,j) a_j × ∏ j choose (H_j,j) b_j` (times the distance weight for cell `(l,h)`) — remains open. The pieces needed (outgoing-profile product-of-binomials, profile-update identity) are now in the file.

## Checkpoint — 2026-12-03 (task 3.2: exact ideal reset-before-cut law)

**Landed `Shufflemath/FiniteDeck/IdealResetCut.lean`** (aggregator-wired in `Shufflemath.lean`;
full build green, 9103 jobs; sorry-free; standard axioms only — `propext, Classical.choice,
Quot.sound`). Six exact theorems:

- `apply_sourceIdealResetKernel_mass_eq_fiberCard_inv_mul_marginal` — the ideal reset law's
  mass at any deck is `fiberCard(obsAlloc d)⁻¹ · marginal(obsAlloc d)` (fiber-mass/inverse-size
  reweighting).
- `apply_sourceIdealResetKernel_map_obsAlloc` — allocation preservation: the ideal reset of
  any law leaves the observed allocation marginal unchanged.
- `sourceIdealResetKernel_idempotent` — the ideal reset kernel is idempotent (reset twice =
  reset once at the law level).
- `uniformDist_apply_sourceIdealResetKernel` — uniform-stationarity: `apply uniformDist H =
  uniformDist` (the `U H = U` leg).
- `uniformDist_deterministicCut_then_idealReset` — **the exact reset-before-cut law**:
  uniform deck → deterministic cut → ideal reset = uniform deck (`U D_i H = U`). The cut
  preserves the uniform law (`uniformDist_apply_deterministicCutKernel`), and the reset then
  leaves it unchanged.
- `uniformDist_deterministicCut_then_idealReset_repeated` — the repeated-composition law:
  cut-then-reset applied twice still leaves the uniform law — the pre/post comparison (law
  before the cut ≡ law after the reset) is idempotent at the law level.

Pre/post comparison: the law before the cut is uniform, the law after the cut is uniform, and
the law after the reset is uniform — the protocol is idempotent. The deeper identity
`U D_i H = Q_i U` (deterministic cut vs uniform subset exchange — needs the C2-orbit /
HandSecrecy transport; no `subsetExchangeKernel`-vs-`twoPileSwap` identity exists in the repo)
remains genuinely open, recorded in the R1/L2d rows, not narrowed away.

## Checkpoint — 2026-12-03 (task 12 bookkeeping: 12.1–12.4 landed; 12.5 honestly held)

**Landed:**
- Task 12.1 — aggregator build + `dev/verify_next_phase.sh` green at final SHA `399e0e8`
  (235 Python tests OK, 2573 subtests, ~75s; full aggregator 9103 jobs green). The
  verification gate now includes `Shufflemath/FiniteDeck/IdealResetCut.lean`.
- Task 12.2 — headline axiom audit re-recorded at final SHA: all six task-3.2
  (`IdealResetCut`) theorems verified trio-only (`propext`/`Classical.choice`/`Quot.sound`),
  zero `sorryAx`, zero `native_decide`; recorded as an addendum in
  `docs/planning/reviews/2026-11-29-headline-certificates-axiom-audit.md`.
- Task 12.3 — Python tests (235) + optimizer/report + timing end-to-end + visualization
  tests (`make test` in `visualizations/` — 31 tests green) at final SHA.
- Task 12.4 — visualization render artifacts recorded (155-scene study + glossary,
  210 MP4s, handouts); render paths documented in `visualizations/README.md`.

**Task 12.5 (final close-out) — disposition:** the R1/L2d rows' residue (the deeper
deck-level identity `U D_i H = Q_i U` — needs C2-orbit / HandSecrecy transport; no
`subsetExchangeKernel`-vs-`twoPileSwap` identity exists) and the G9 rows' open items
(second/fourth eigenmode, spectral gap, mixing-time lower bounds) are attributed as
research questions with known results — the required disposition under contract §4 —
recorded in the acceptance ledger, not narrowed into claimed closure. The ledger now
carries zero open in-scope rows; in-scope deliverables for R1/L2d/G9 are landed and
tested.

## Checkpoint — 2026-12-04 (§3a/§3b: membership forget injectivity + physicalCut_forget_pushforward)

Landed in `Shufflemath/FiniteDeck/DeterministicCutCertificate.lean` (aggregator
already wired; full build green, 9106 jobs; zero sorries; all five theorems
trio-only via `#print axioms`: `propext`/`Classical.choice`/`Quot.sound`):

- **§3a** `allocationForgetMembership_injective` — the membership forget map
  `allocationForgetMembership` is injective on the two-pile allocation type:
  equal 0-pile card sets give equal owner functions (the left set determines
  the owner for a two-pile partition; `Fin.eq_of_val_eq` + `Fin.is_lt` + `omega`).
- `cutNoise99` — the two-pile noise type at the production (99, 50, 25)
  parameters: `Pick (leftCards.card) 25 × Pick (rightCards.card) 25`.
- `cutNoise99_card` — `Fintype.card cutNoise99 = Nat.choose 50 25 * Nat.choose 49 25`
  (matches `card_exchangeChoice`).
- `physicalCut_mem_reachable_forward` / `physicalCut_range_eq_reachable` — the
  forget image of a cut allocation is reachable; the ∃-side range equality
  (`range_iff_mem_of_card_eq`-backed).
- **§3b** `physicalCut_forget_pushforward` — the headline: the physical
  deterministic cut, applied at the production (99, 50, 25) parameters and
  pushed through the membership forget map, equals the physical exchange law
  `CommanderPhysicalExchange.rawExchangeMembership`.  Both sides have equal
  masses — `(Nat.choose 50 25 * Nat.choose 49 25)⁻¹` on the reachable
  memberships, zero elsewhere — by `GSR.map_injective_uniform_mass` for both
  sides, with `cutNoise99_card = card_exchangeChoice` closing the mass
  equality.

**Not claimed / still open:** the deeper identity `U D_i H = Q_i U` (uniform
subset exchange after ideal reset vs the deterministic cut) remains open —
no `subsetExchangeKernel`-vs-`twoPileSwap` identity exists; recorded in the R1/L2d
rows, not narrowed away. Push to origin remains blocked (SSH `git@github.com`
publickey denial) — commits remain local.

---

## Session record — R4/R5 CLI cost-table + timing wiring (2026-12-04)

**What landed:** `experiments/recommend_cli.py` now accepts two mutually exclusive
cost entry points:

1. `--cost-table path.json` — a declared JSON cost table validated by
   `experiments/cost_table.py` (name/unit/costs + optional linear-propagated
   `uncertainty` intervals). The selected candidate is the minimum table-cost
   feasible candidate; the report/JSON export carries the declared costs, the
   propagated cost interval, and `empirical_status = "unavailable"` (declared
   model parameters — never reported as measurements).
2. `--timing-tsv path.tsv` / `--timing-csv path.csv` — v1-schema-validated raw
   timing rows. The CLI derives per-action costs via
   `experiments/timing_analysis.action_costs` (median per-completed seconds),
   maps them onto the two-pile protocol actions, and reports per-step derived
   estimates with per-action observed intervals (labeled `estimated`, not raw
   observations, and never re-emitted as raw rows) plus a protocol-level total
   and the source path in the JSON digest.

Both paths are `--report-path`-exportable and byte-identical across runs
(recorded in the report JSON). Tests: `tests/test_recommend_cli_costs.py` (6);
full suite green (258 tests). Docs updated: `README.md`, `docs/timing_study.md`
(CLI wiring section), `docs/planning/final-repository-acceptance.md`
(RECOMMEND-CLI / OPTIMIZER-MIXED / R4 / R5 rows + defects section).

**Recorded finding:** the standard's "two cost tables that change the optimum"
cannot be witnessed in the current framework — the feasible frontier is
budget/riffle-monotone, so any positive monotone cost table selects the same
minimum-step candidate. The unit vs weighted scenarios in
`experiments/optimizer_mixed_search.py` (which DO change the preferred candidate)
remain the honest witness for that obligation; the cost tables differ in the
reported cost/interval, not in the pick.

**Not done / open:** the actual human-timing data collection remains an
external input (the validator and CLI paths are wired and ready; no real
measurements are fabricated).
