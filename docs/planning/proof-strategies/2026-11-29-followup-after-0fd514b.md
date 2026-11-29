# Follow-up after 0fd514bf637d: close executable/physical interfaces

Review basis: source snapshot `0fd514bf637d`, 2026-11-29. Additive assistance to the **existing L0–L6 goal**; not a new goal or an authorization to weaken it. Reconcile against current HEAD, skip already completed work. The snapshot's harness log is stale; use the live harness for task state. This review inspected source and commits, not a fresh Lean build. Proposed theorem names and Lean-shaped fragments below are specifications, not compiled seeds. The companion Python script independently checks the new arithmetic and finite combinatorial claims. Preserve `ProfileCount/A1.2` parked. Do not modify `.pi-glla` from this handoff.

## 0. What to stop working on, what to do next

Since `2a0b4d5` the shifted-subset count (`8ed0c5e`), semantic Worpitzky inversion (`8a43379`), exact local and product TV bridges (`8f75872`, `663f8b7`), physical 16+16 certificate (`ae3ebd9`), projection identity and telescope (`edaf7ae`, `5d4c4ff`), repeated fixed-cut identities (`aa45ddc`, `9a8f758`), scalar optimizer minimum (`0fd514b`) are in canonical source. Do not prove these again. The source records prior green builds; verify new HEAD locally.

Main remaining tasks, in this order (independent tasks may be interleaved):

1. **L4a** Generalize unequal-alphabet exact product-TV bound to actual costed schedules, not just equal r=s and two named witnesses. A short proof, described below.
2. **L4b** Compile direct full-deck baseline and prove weighted finite enumeration + selection. The manifest explicitly marks coverage/fold open. Finish cost semantics and candidate soundness; add direct as a separately tagged candidate. This is the immediate critical path.
3. **L2/L5a** Close the actual physical mixture `H ; sampled twoPileSwap ; H`, all starts. The current `twoPile_randomSizeCut_ideal_apply` is an abstract table-indexed shell mixture. It does not interpret the sample as a literal positional cut. Use the mass cancellation below, not another table bijection.
4. **L5b** Prove the new boundary-block projection bound. It is stronger and simpler than yesterday's pair-deletion/triple-collision argument. Reuse `Gate6TieRank`. Connect to the ordered-deck finite schedule with finite terminal riffles, and prove 66-riffle witness. Then biased IID generalization (same proof, different label law).
5. **L6** Close remaining nondeferred G0–G8 interfaces (generic local action, physical fixed-pair quotient, mixing projection, ordered draw/deal/return); audit actual theorem scope and final HEAD. Do not let an A1.2 detour block these. The 11-29 axiom report was at `b055556`, predating multi-round and optimizer selection work.

The abstract `Redistribution.finiteActualLaw` still factors both finite resets through allocation. `PreResetProjection` and `MultiPhaseTelescope` now have ordered-deck pre-kernels, which is progress, but the latter inserts an **ideal destination reset after every phase**. Neither by itself certifies an executable sequence with only finite local operations. Keep these legitimate ideal/hybrid theorems, and use an actual-deck interpreter plus a justified comparison. `protocolKernel` also falls back to identity on length mismatch. Its length-hypothesis theorem is legitimate; do not expose the fallback as a legal physical schedule. Prefer list of paired phase+kernel records for subsequent operational API.

## 1. L4: the missing general operational theorem is short

### 1.1 Unequal alphabets

Do not generalize the long proof of `TerminalReset.rowTV_corrected_exactProductTV` by copying its rank-law inversion detour. `Gate6Corrected.rhoRoundFiniteCorrectedU` **already is**

```
(distProduct (BinaryStableSort.pullLaw m a ha hLpos)
             (BinaryStableSort.pullLaw (N-m) b hb hRpos)).map (roundEmbedMap N m hm)
```

and `EulerianBridge.twoPilePullLaw` has precisely that product before embedding. Ideal noise `rhoRoundIdeal` is the embedded product of uniform local permutation laws. `Gate6Crux.rho99Ideal` is its 99/50 instance. In `TerminalReset.lean` or an appropriate downstream leaf, prove a new generic-in-a,b result (`rowTV_correctedU_exactProductTV`):

```
∀ a b (ha : 0 < a) (hb : 0 < b) x,
 TV(PAK (rhoRoundFiniteCorrectedU 99 50 ... a ha b hb) x, H x)
 ≤ (productTVNum 50 49 a b : Rat) / productTVDen 50 49 a b
```

Proof in three legs:

- `Dist.tv_map_contraction` under `fun e => e.trans x` (use `FiniteDeck.permutationActionKernel_eq_map` as in existing row bound). `H` is the ideal local action kernel; make a short typed equality to avoid reducing its definition in a big goal.
- `Dist.tv_map_contraction` on the product pair via `roundEmbedMap`. Expose only definitions of `rhoRoundFiniteCorrectedU` and `rhoRoundIdeal`. Do not unfold `Dist`, `Fin 99` instances or permutation action internals.
- `productTV_eq_tv_product_pullLaw 50 49 a b ha hb ...` is exactly the scalar identity. If its uniform reference is `uniformDist (Perm × Perm)`, rewrite `distProduct_uniformDist_eq_uniformDist` (currently in `Optimizer`; move a reusable generic lemma to a lower module if import cycle, or prove the general row lemma downstream in `Optimizer`). Check its actual RHS before rewriting. The same chain works for arbitrary positive pile sizes, but do not delay the 99-card bridge on zero-pile cleanup.

Optional strengthen to equality: `roundEmbedMap` injective by `WithinPileOrbit.embed_m_pairInjective`, and `e ↦ e.trans x` bijective. Apply two TV contractions using a left inverse, or existing `tv_bijective_invariance`. Equality is not needed for the certificate; land inequality first.

### 1.2 Export a quantitative execution bound for *every* candidate

`terminal_anyDeck_of_row_bound` currently takes `hbudget : q3 + δ < 1/1000`; its proof already establishes `TV ≤ δ + q3`. Extract a threshold-free lemma using the existing proof's `hfirst`, `hrun3`, `hq3`, triangle; keep the old theorem a wrapper. This enables arbitrary threshold reporting and the actual budget-valued Pareto frontier.

For any r,s, rewrite `kernelOfCosted_riffleSchedule` using `leftRightsComposite_eq_correctedU`, `apply_comp`, and the same 3-run bridge used in `riffleSchedule_16_16_direct_apply_tv_lt`. With the unequal row bound and `a=2^r,b=2^s`, prove

```
TV(apply (pointMass d) (kernelOfCosted (riffleSchedule ... r s)), U)
 ≤ exactCertifiedBudget r s
```

and a separate cost equality from `riffleSchedule_cost`. Repeat for collision bound (`rhoRoundFiniteCorrectedU_tv_le` is already unequal). For each candidate using `min exactBudget collisionBudget`, both soundness facts yield `le_min`. If clipping at 1, `Dist.tv_le_one`. At no point use the 16+16 theorem to justify an arbitrary unequal split. This is the gap in the current Python per-candidate proof tags: they reference named endpoints, not yet a generic operational theorem for every enumerated row.

### 1.3 Direct full-deck baseline: proof path, not a new combinatorial project

Define full-deck binary step `PAK (BinaryStableSort.pullLaw N 2 ...)`, replicate t times. `BinaryStableSort.compPow_pullLaw` and `compPow_pullLaw_apply_pointMass` already prove the repeated-step action is the `2^t`-alphabet pullback law acting on d. For map by `e.trans d`, uniform invariant (`GSR.map_bijective_uniformDist`; `RelabelInvariance`) and TV invariant under a bijection. Use `localTV_eq_tv_pullLaw N (2^t)` to prove exact equality of execution TV with `localTVNum/localTVDen`. Cost = t*c_full. At N=99, t=17 certify strict `< 1/1000`, t=16 fails. Either check all t≤16 as closed scalar family, or use contraction/stationarity to show TV is nonincreasing in t, then one scalar failure suffices. The existing exact evaluator has these values; never evaluate the deck permutation type. N=0: identity and TV 0, separate branch. This is enough to make the direct baseline a genuine candidate, not merely a reference.

Ordinary forward GSR: the rank-law formula is compiled, but do not infer physical interleaving semantics from a formula alone. For an IID word `w : Fin N → Fin a` on **output slots**, cut the input into consecutive packets of lengths `#{j | w j = l}`. Fill slot j by taking the next card from packet w(j). Its old position is `sum_{l<w(j)} count(l) + #{i<j | w i = w j}`, exactly `rankVal w j`; thus physical pullback is `rankEquiv`, not its inverse. Existing `keyBelow` and `keyNat_lex` give this disjoint count split. Conditional on packet sizes all words equally likely, the count vector multinomial. State this explicitly so it is GSR and not just a relabel. For binary powers invert the pull-law convolution: inverse reverses the order of convolution factors; repeated identical laws reverse to the same list, so powers transport. Forward and inverse TV equal under inversion, but mixed cuts have different laws. Regression w=(1,0,0): rank=(2,0,1), inverse=(1,2,0). Do not use L5 inverse prefix estimate for forward riffles without new argument.

## 2. L4: make the finite optimizer actually verified

`Optimizer.exactCertifiedBudget_feasible_ge_32`, `_feasible_at_32`, `_min_riffle_count` are already good scalar theorems. They are not a proof of the executable selection fold. Use a small generic pure `List` optimizer (no probability imports) and instantiate only at the end. This is a low-risk task while other proofs run.

### 2.1 Representation and domain

Use unbounded data `structure Counts where left : Nat; right : Nat deriving DecidableEq, Repr`, or `Nat × Nat`. Do NOT carry dependent `Fin (T-r+1)` in candidate type. `enumerate T := (List.range (T+1)).flatMap (fun r => (List.range (T-r+1)).map (fun s => (r,s)))`. Lemma `p ∈ enumerate T ↔ p.1+p.2≤T`: forward via mem_flatMap/map/range + omega; reverse choose r=p.1, s=p.2 with `omega`. No `Fintype` needed. Nodup: inner map injective; outer rows disjoint by fst; optional count via sum triangular `(T+1)*(T+2)/2`, e.g. induction or prove doubled length first. At T=45 count 1081. If library names differ, inspect `List.mem_flatMap`, `List.mem_map`, `List.mem_range` individually.

```
inductive Candidate | terminal (r s : Nat) | direct (t : Nat)
```

Optional separate `BudgetKind` (`exact`, `collision`, `minimumOfBoth`) if keeping method-specific rows. Operation tag and certificate tag are not interchangeable. Extend with random block-cut variant only after §3/§4 compile. `valid cfg c` checks numeric bounds and allowed model tags. Cost integer (nonnegative units e.g. microseconds) from explicit `c_exchange, c_left, c_right, c_full`. Embedding Nat→Rat reconciles existing `CostedKernel.cost`. Do not pretend costs measured. Keep fixed common overhead in same family if not relevant to argmin; include when comparing families.

### 2.2 Fold invariant that avoids classical argmin machinery

Use executable lexicographic key `(cost c, budget c, deterministic numeric tie key)`. Strict feasibility `budget < epsilon`. An `Option Candidate` is necessary (empty/no feasible is valid). Define `insert best x` = skip infeasible, otherwise some x if none, otherwise smaller key of x and best. Use recursive `chooseBest [] = none; chooseBest (x::xs) = insert (chooseBest xs) x` first: easier than accumulator induction; if tail recursion desired prove equivalence later. Use a total order on key or explicit comparison. No dependent proof values in executable return.

Prove as two small lemmas:

```
chooseBest xs = some z -> z ∈ xs ∧ feasible z ∧
     ∀ x ∈ xs, feasible x -> key z ≤ key x
chooseBest xs = none ↔ ∀ x ∈ xs, ¬ feasible x
```

Induct xs; cases `chooseBest xs`, `feasible x`, `key x < key old`. For old selected, transitivity via old≤all from IH; for new selected use x≤old and old≤all. In none case use IH no feasible. If using an accumulator, invariant includes already visited list; no need for permutation-of-input theorem unless desired. Deterministic tie key ensures order independence; minimal cost does not require uniqueness. `Nat` cost first implies `cost z≤cost x`. Use `List.mem_cons` and avoid rewriting actual kernels in proof. Coverage lemma immediately gives family min. Attach `certificate_sound z` from §1 after obtaining z feasible. Export actual selected schedule, exact cost, all-start TV, finite domain optimality together. Keep frontier theorem separate.

Pareto: define dominance `(cost a≤cost b ∧ budget a≤budget b ∧ (cost a<cost b ∨ budget a<budget b))`. For a finite list, simplest correct executable frontier filter: keep feasible rows for which no feasible row dominates. Duplicates with same cost/budget may be kept or choose one numeric tag; specify. Prove membership iff by `List.mem_filter`/`List.any` correctness. A faster sorted scan can come later; don't need it for 1081 candidates. If frontier is only feasible rows, label accordingly (not full cost-vs-error frontier). If using phase-level pruning, prove replacement soundness for independent additive phases, otherwise exhaustive baseline.

### 2.3 Weighted timing and cheap exact search

Current Python search uses equal unit cost `3+r+s`; introduce explicit cost parameters, nonnegative integer units. Include direct baseline if comparing actual cost. Inside the exact three-exchange family no heavy search is needed to prove weighted optimality: feasibility implies r≥16 and s≥16, and (16,16) feasible. Thus for all nonnegative cL,cR, `16*cL+16*cR ≤ r*cL+s*cR`; strict uniqueness only if both positive. Use `Nat.mul_le_mul_right` and `omega` or rational nonnegative multiplication. Collision family via `terminalBudget_feasible_iff`: minimum cost attained at (22,21) or (21,22), assign extra step to cheaper pile; zero cost allows other ties. Comparing direct with terminal: direct wins when `17*c_full < 3*c_exchange+16*cL+16*cR`, with equality tie. Never equate a local pile riffle to full deck riffle without assumption. The random-block family carries sample/count/cut overhead and 33 left +33 right in the new witness, different model.

For T=45, the scalar evaluator can skip expensive exact product computation when either marginal TV≥epsilon **only for feasible-only search**; product marginal bound proves no feasible row is discarded. Preserve count of skipped rows and reason; do not use this to report the full Pareto frontier or actual TV infeasibility. If `q3 + marginal`≥epsilon even stronger. Use `ExactTV.localTVNum`, `productTVNum` with integer cross-multiplication; denominators positive (`a,b>0`). Compute `eulerianCounts` once per n, avoid repeated recurrence per inner pair. Use `native_decide` only on closed finite scalar lists, document footprint; structural theorem universally quantified, no native evaluation for deck semantics. Time scenarios are synthetic, not measurements.

## 3. L2/L5: concrete random-size block cut without a new table-equivalence proof

Let `P=twoPilePartition N m`, `H=idealPreResetKernel P hP`, K=`Fin (min m (N-m)+1)`. Define `wK(k)=choose(m,k)*choose(N-m,k)/choose(N,m)` as genuine `Dist K`, nonnegative and normalized by `twoPile_choose_carrier_sum`. Let `D(k)=twoPileSwap N m k ...`, and `C_w d := wK.map (fun k => (D k).trans d)`. This is independent sampling of a size and deterministic **positional** block swap, not uniform-subset selection. The full ideal protocol is `comp H (comp C_w H)`.

### 3.1 A shorter proof than the previous all-table plan

Fix arbitrary start d and destination allocation B. Let k0 be number of originally-left cards now right (or originally-right now left; equal because capacities unchanged). It is in K. There is a deck x realizing B by `obsAlloc_surj`. Use `twoPile_obsTable_eq` on d,x and `obsAlloc_pileCard` to identify **the whole** `cardCells ... d ... B` table with `twoPileTable N m k0`. This avoids dependent `ReachTable` equivalence. The k bound follows from intersection subset cards of both piles (or row/col bound in `twoPile_wStarMass_obs`). For every k, `twoPileSwap_movement_table` gives the position table. Matching iff k=k0 by reading (1,0) entry. If k≠k0 exhibit this mismatching cell and use `precutDestAllocLaw_mass_mismatch`; if equal, use `twoPile_preReset_mass_closed` for mass `1/(choose m k0 * choose (N-m) k0)`.

Expand `apply (H d) C_w`, then `.map obsAlloc` pointwise. Swap the two finite sums using `Finset.sum_comm` and `Dist.map_mass_eq_univ_fiber` (or prove a generic mixture map lemma using `apply_comp`). Result at B:

```
Σ k, wK(k) * mass(precutDestAllocLaw P P d (D k), B)
= wK(k0) / (choose m k0 * choose (N-m) k0)
= 1 / choose(N,m).
```

The single contributing k collapses by `Finset.sum_eq_single`; legal k ensures both choose factors positive, so `field_simp` only in scalar subgoal. This proves the **actual** pre-cut + sampled cut membership law uniform, independent of d. Derive uniform allocation mass from existing `allocation_card_mul` (for two piles) or membership equivalence / choose formula. Alternatively show pushforward of uniform deck has same mass from `card_fiber_obsAlloc` = m!(N-m)! and `Fintype.card_perm`. Apply final H via `FiberDisintegration.marginal_comp_fiber_eq_uniform` or `tv_fiber_uniform` and `uniformDeck_pushforward_eq_uniformAlloc_isPartition`. This proves an operational all-start ideal reference theorem; no assumption that cut alone is uniform, no need to construct a table carrier equivalence. k=0, k=min inclusive, m=0/N use degenerate singleton allocation and factorial 0!=1. For actual finite riffle certificate can assume both piles positive.

Use generic `Dist.apply` mixture lemmas at abstract X/Y first. If sum elaboration stalls on deck, state mass identity for arbitrary finite carriers using `Dist.mass` and `map_mass_eq_univ_fiber`, then instantiate. Small regression in new script checks literal `H; C_w; H` at N≤6 and nonidentity starts. Separate sampler implementation from probability law: exact integer draw from [0,choose(N,m)) and cumulative integer weights realizes w; model expected RNG time separately if discussing physical timing. A float sample is not exact. Cost of random branch if depends on k is expected `Σ w(k)c(k)`; cannot call worst-case.

### 3.2 Compose real finite pre/post phases (no fictitious ideal resets)

Let Fpre/Fpost be actual ordered deck local riffle kernels (from `leftRightsComposite`, generic a,b). Define `actual = Fpre ; C_w ; Fpost`. Define hybrid `Fpre ; C_w ; H`, and ideal `H ; C_w ; H`. For initial d, terminal error via `apply_tv_of_row_bound Fpost H` at the exact input law after Fpre,C_w. Hybrid versus ideal TV equals allocation-level pre error by `tv_fiber_lift`, using `(C_w ; obsAlloc)` before common fiber law. For each k, compare the two pre rows after deterministic cut D(k), then average using mixture convexity or same-source coupling (details §4). Triangle:

```
TV(actual d,U) ≤ δ_post + Σ_k wK(k) * δ_pre(k).
```

The δ_post bound is exact product TV from §1; only one terminal charge, even though there are two piles. No ideal resets actually performed. The projected error can be calculated without applying actual Fpost to allocation alone. For any finite terminal kernel which preserves allocation, mapping actual output to final allocation equals pre+cut allocation law; obtain projection lower bound by `Dist.tv_map_contraction`, **not equality** unless terminal reset is ideal. This corrects the finite-order interpretation issue from previous handoff. Costed list is `replicate rL left ++ replicate rR right ++ [C_w] ++ replicate sL left ++ replicate sR right`. Show actual `kernelOfCosted` equals interpreter via existing list/comp algebra; cost = counts times costs + sample/cut overhead, include all branches as appropriate.

## 4. New L5 shortcut: count the entire boundary block, not only two boundary cards

**Proposed theorem (not compiled):** For inverse stable sorting of n distinct cards by independent identically distributed labels of law p on Fin a, with 0<k<n, let S be the set of original positions in first k sorted slots. Then

```
TV(law(S), Uniform k-subsets) ≤ min(1, n * max_j p(j) / 4).
```

Fair labels give `min(1,n/(4a))`. Prefix endpoints k=0,n have error zero. Suffix version by taking complement (k→n-k), not by reversing labels or assuming stable ties are reversed. This strictly removes the triple term from yesterday's `n/(4a)+choose(n,3)/(2a²)`. More importantly it removes the injective boundary-pair encoding and triple-union-bound proofs. Independent exact checks validate each finite combinatorial identity and the new witness, not a Lean proof.

### 4.1 Deterministic combinatorics: characterize B with no dependent list deletion

For a label array ell, define `L(j) = card {i | ell(i)<j}`, `E(j) = card {i | ell(i)=j}`. A boundary label j is uniquely characterized by `L(j)<k ∧ k<L(j)+E(j)` (k selected positions, 1-based boundary between ranks k and k+1). If none, B=∅; otherwise B=the full label-j block. Uniqueness: for j<j', `L(j)+E(j)≤L(j')`. This follows by subset of `≤j` in `<j'`; use `card_le_card`, and partition `≤j` by < / = via disjoint union.

**Key equivalence** for each coordinate i:

```
i ∈ B(ell) ↔ ell(i) = kth smallest label of the array restricted to coordinates other than i.
```

Proof without sorting a shorter list: in the restriction to `erase i`, the strictly-lower count for j=ell(i) is L(j) unchanged, and weakly-lower count is L(j)+E(j)-1. The kth order statistic equals j iff `L(j)<k ∧ k≤L(j)+E(j)-1`, equivalent by `omega` to boundary predicate. The kth statistic on restriction can be defined by *counts*: unique j satisfying `#(<j) < k ≤ #(≤j)`; existence via least j with weak count≥k, since `k≤n-1`. No list indexing casts, no need for actual sorted order on n-1 coordinates. Reuse `rankEquiv_symm_iff_keyMono` only to link selected prefix to original counts; better derive via `keyNat_lex` and rank order preservation. Define B directly as `univ.filter (fun i => L(ell i)<k ∧ k<L(ell i)+E(ell i))`, so no `Classical.choose` for boundary value in its definition.

### 4.2 Expected block cardinality = n/a exactly (fair case)

For fixed i, restriction + removed coordinate gives an equivalence

```
(Fin n → Fin a) ≃ (Fin a × ({j : Fin n // j ≠ i} → Fin a))
```

Forward evaluate i and restrict. Inverse `if h : j=i then removed else rest ⟨j,h⟩`; extensionality round trips. This avoids `Fin.predAbove` and cast issues. For any rest there is exactly one removed label equal to its kth statistic. Thus event `i ∈ B` has a bijection to rest-label arrays. Card ratio for uniform labels is `a^(n-1)/a^n=1/a`. Alternative use `GSR.map_bijective_uniformDist` and `distProduct_uniformDist` and sum over first coordinate. Either way do not build n! enumerator. `Fintype.card` of complement is n-1 via `univ.erase` cardinal. Avoid arithmetic on `Nat` division; use Rat and positive a. For biased IID labels, conditional event probability is p(kth rest), ≤pmax. Sum indicator over i and commute finite sums:

```
E|B| = Σ_i P(i ∈ B) = n/a (fair), ≤ n*pmax (biased).
```

This expectation is exact even when all labels tied and when a<n. No need for large-a hypothesis. If proving finite weighted product law is slow, do fair case first using simple cardinality, then introduce biased law below.

### 4.3 Same-source coupling: conditional mismatch ≤ |B|/4

Reuse `Gate6TieRank.ΩTieRank`, `tieRank`, `tieRankLaw_uniform`, `tieRank_precompEquiv`, `uniformDist_of_rightInvariant`. The same-source space is `(ell, priorityPerm)`. Define two outputs as finsets `{i | (rankEquiv ell i).val < k}` and `{i | (tieRank ell priority i).val < k}` (rank is original→new, so this is the correct inverse stable-sort membership observation). The first law is the actual prefix from `pullLaw` by `map_map` and inversion; second law uniform k-subset from uniform permutation. For uniform subset law use transitivity of relabeling on k-subsets (or fiber size k!(n-k)!, `Pick` and existing membership fiber count). `Dist.tv_maps_le_mismatch` in `TotalVariation.lean` is the exact generic coupling inequality; use it, do not prove another TV inequality.

Given ell, every label below crossing block is selected under either order and every label above is excluded. If B empty, outputs equal. If B size b≥2, exactly t=k-L(j) cards in B selected, 0<t<b. Random priority selects a uniform t-subset of B. Proof: any two t-subsets related by a permutation supported on B, extend bijections on subset and complement, identity outside B; precomposition of uniform priority preserves law; the map of selected set is equivariant. All `choose b t` outputs have equal mass and cover all subsets. Thus conditional disagreement `1-1/choose(b,t)`. It is ≤b/4: b=2,t=1 gives 1/2; b=3,t∈{1,2} gives 2/3≤3/4; b≥4 gives ≤1≤b/4. This small-case proof avoids any hard binomial inequality. **Shortcut if proving generic choose cardinality stalls:** for b=2 or 3, one side of selection is a singleton; only show the first/last-priority element of B is uniform on B by the transposition symmetry. For b≥4 no distribution calculation required. The result is independent of the deterministic stable order. If convenient prove generic priority-on-block statement once using `Equiv.Perm`, then specialize. Conditional bound integrated over ell plus expectation from §4.2 gives desired theorem via `Dist.tv_maps_le_mismatch`. The mismatch sum is weighted; do not count label words uniformly for biased law.

Concrete lean sequence: (a) `lower_le` and disjoint block order; (b) selected members below/all above none using rank key comparison; (c) B membership iff restriction statistic; (d) fair expectation by card equiv; (e) conditional disagreement for priorities; (f) joint product Fubini; (g) map to deck partition allocation. Keep all deterministic facts separate from probabilities and specialize to actual N only after general theorem builds.

### 4.4 Two piles, random size, and the 66 witness

For given k cut selects suffix of m-card left and prefix of n-card right. At any ordered input d, map positions to distinct card identities via d (bijection on local piles), then map selected pair to destination membership via deterministic block exchange. This maps the product of two selected-set laws to the actual observed allocation; ideal local reset maps independent uniform selected sets to the ideal allocation. By contraction and product triangle, projected pre-error ≤ `m/(4*2^r)+n/(4*2^s)`, with zero for endpoints; holds for every d and k. Prove relation by `obsAlloc_pileCard`, `twoPileSwap_of_blockA/B/else`, simple interval membership, and per-pile embedding evaluations. No need to show the map injective for upper bound. Derive product triangle from shared-coordinate product law or construct independent coupled pairs and union bound. For sharper optional result, conditional on k the two coupling disagreements independent, so error ≤ `1-(1-eL(k))*(1-eR(k))` with capped marginal bounds eL/eR. Average this with wK; no independence claim unconditionally after mixing over shared k. Basic sum suffices first.

At N=99, m=50, n=49, pre r=s=16, post v=z=17, certify the *simple* scalar:

```
99/(4*2^16) + productTVNum 50 49 (2^17) (2^17) /
                     productTVDen 50 49 (2^17) (2^17) < 1/1000.
```

Exact independent value ≈ 0.000817193563441 (previous bound 0.000821620139639). Endpoint-aware product coupling weighted by wK yields ≈ 0.000817157911249. The new Python sweep still finds minimum 66 in the explicit one-random-cut family with total ≤68, equal unit local-riffle costs, exact product TV terminal and min(full-order, projected pre-bound). No global claim. Full-order baseline minimum 68 from previous script. A compiled witness plus an exact-computation comparison is the priority; verified fold later gives optimum relative to this certificate family if included. The target is not to prove 66 actual minimum. Do not waste a session chasing 65: these particular bounds do not certify it.

### 4.5 Biased IID labels without reopening fair descent formulas

Define `iidLabelLaw (p : Dist (Fin a)) : Dist (Fin n → Fin a)` via `Dist.ofFun` mass `∏ i, Dist.mass p (ell i)`. Normalize by finite product sum (induct coordinates using split equiv, or `Fintype.sum_prod_type`/appropriate pi-sum lemma; work with generic finite index). Prove precomposition invariance by reindexing product via permutation. Then `tieRank_precompEquiv` + same argument as `tieRankLaw_rightInvariant` + `uniformDist_of_rightInvariant` proves randomized tie order uniform, even when p has zero probabilities. Restriction equivalence in §4.2 factors mass as p(removed)*prod(rest); conditional event sum ≤pmax. No new axiom or empirical assumption. For n=0 identity. Bias all equal mass at one label is a valid worst test; uniform random tie permutation still uniform.

Independent binary rounds with p_t, concatenate histories as mixed radix (last round primary for stable sort). History probability product of round masses; `pmax_history ≤ ∏_t max(p_t,1-p_t)` and pair-label collision probability `∏_t (p_t²+(1-p_t)²)`. Derive whole-order conservative union bound `choose(n,2)*collision` using existing tie coupling (rank agrees when injective) and projected bound n*pmax/4. Fair formulas specialize. Prove actual biased composition using same deterministic stableBuckets product composition; weighting factors via product law, not uniform-history shortcut. Do not replace alphabet a by reciprocal collision probability in exact fair Eulerian formula. Use synthetic p grid already in sensitivity script; label as mathematical model, no human data. No need to make empirical clumpy models a blocker.

## 5. Next G0–G8 interfaces: close with generic algebra, not big concrete sums

The goal says *complete nondeferred core G0–G8*, so do not equate the recorded L6 headline audit with entire goal closure. Map old gate table and C0–C8 to current theorems, distinguishing explicit exclusions from incomplete obligations. Scope: ProfileCount/A1.2 parked; do not import it or require its bijection as a prerequisite. The following are independent of it. The previous A/B guides remain useful; here are shorter targeted bridges.

### 5.1 C5 mixing projection, likely the cheapest general result

`MixingBound.positionSwapKernel_tv_run_uniform_of_law` already proves `(N-1)*(1-4/N²)^t`. `UniformExchange.swapKernel` samples **card** pair uniformly, `positionSwapKernel` samples **position** pair uniformly. For arbitrary partition P and deck d, show pointwise

```
obsAlloc P (transposition u v .trans d)
= swapPiles (obsAlloc P d) (d u) (d v).
```

Use `AllocationProjection.obsAlloc_pileCard`/`obsAlloc_image_eq` and `MultiExchange.swapOwner_eq_cardTransposition`; check action order with `d(σ(x))`. Easier owner proof: owner of card x after swap is old owner of card-transposition (d u,d v) x, because `(σ.trans d).symm = d.symm.trans σ.symm`. `σ` involutive and conjugation of a swap is the swap of images (`Equiv.ext`, cases x=d u/v/other). Then `(u,v) ↦ (d u,d v)` is `Equiv.prodCongr d d`, preserves uniform pair law. `map_map` and equality of maps give kernel commuting square `S;obs=obs;Q`. Use existing `GenericQuotient.run_observation` or induct `FiniteKernel.run`, not a coupling proof. Lift arbitrary allocation μ to decks via `fiberLaw obsAlloc obsAlloc_surj` (exact readout), then deck mixing bound + contraction + `uniformDeck_pushforward_eq_uniformAlloc_isPartition`. Histogram run follows `histObserve_run` and another contraction to `histStationary`. N=1 mixing bound is 0; if rational factor 1-4/N² negative, don't raise monotonicity claims for N=1; the prefactor is 0. Handle N=0 by singleton identity. This is an unconditional finite-N bound for generic pile distributions. Report that numerical bound is coarse, not a fast-mixing claim. It is not the fixed-k exchange chain unless the operations match.

### 5.2 C2 generic local shuffles and C3 schedule deletion

Use `Partition.glueBlocks`, `MultiPileOrbit.glueBlocks_preservesEveryPile`, `MultiPileFiber.multiPile_equivFiber`. Generic local noise can be product of within-block permutations, but to avoid dependent product distribution/instances, implement a list of single-block actions. For each i, choose ordered enumeration e_i:Fin |P_i| ≃ P_i (for interval piles canonical order; arbitrary sets choose increasing enumeration for stable semantics). Glue identity on other blocks and permutation on i. Prove eval on membership using `glueBlocks_apply_member`; `embedOne` preserves piles and multiplication by ext, cases on unique owner. Action on d preserves `obsAlloc` since image of each P_j unchanged. n_i=0 define pointMass id, n_i=1 similarly; positive use `BinaryStableSort.pullLaw`, t=0 `pullLaw_a1`. Embed via convolution homomorphism; collapsed power = literal binary schedule. Bound each row by choose(n_i,2)/2^t_i; telescope over list. Show ideal product of uniform local actions is exactly H: identify family of permutations acting on d with `obsAlloc` fiber; inverse at d' is `d'.trans d.symm` preserving P (prove from `obsAlloc_eq_iff`); restrict to each block. Uniformity via `multiPile_equivFiber` or uniform pushforward of uniform family. Keep deterministic equivalence proof separate from law. This produces arbitrary p, not a two-pile specialization.

For C3 physical fixed-pair swaps, no profile count needed: sample k-subsets of P_i and P_j uniformly (use `FixedPairExchange.Pick` + enumeration), pair their elements by deterministic bijection, exchange them involutively, identity elsewhere. Define a position-noise law independent of d. Push sampled position sets through d to card sets; equivalence of Pick spaces via `mapPickEquiv` and d restriction (compare actual sets, not choice enumerations). Show observed allocation equals `fixedPairAlloc`, using `fixedPairOwner_filter_i/j/other` and `obsAlloc_pileCard`. Thus physical S;obs=obs;Q for `fixedPairKernel`. k=0 identity; i≠j. For ideal-reset deterministic block cuts, use uniform selection *after* H, not cut alone. The old abstract quotient `fixedPairHistKernel_uniform_fiber_lift` already supplies histogram-level intertwining (no executable formula needed to prove the structural result).

Use **one generic schedule lemma**: let P=obs kernel, U=fiber lift, H=P;U. For each actual physical exchange S_i, `S_i;P=P;Q_i`, and local J preserving membership `J;P=P`. For a list of tagged steps induct to get `T;P=P;Qlist`, then `T;H=P;Qlist;U`. Existing `ScheduleAlgebraSeeds.lean` is a starting point; prefer algebra at arbitrary X/Y before specializing. `tv_fiber_lift` yields exact ideal terminal TV = macro TV. Finite local suffix F with uniform row bound δ gives actual TV ≤ macro TV+δ. Arbitrary start law works. Exact histogram reduction from deterministic start: categories=original pile owners, initial table diagonal, fiber singleton (any different owner gives positive offdiagonal cell). Use `fixedPairHistKernel_uniform_fiber_lift` for list of varying Q_i, then lift isometry; no profile-count bijection required for structural equality. Mark explicit product-binomial evaluator separately if still dependent on parked A1.2; do not fake its completion or bring parked module into canonical builds.

Optional independent executable alternative to investigate only if needed: for each pile, sequentially sample uniform remaining color counts without replacement using `p_j=remaining_j/(remaining total)`. Store state (remaining color vector, steps); exact DP counts ordered selections then divide by k! if wanting unordered profiles. Prove via ordered selection noise on distinct identities, uniform first-next selection, erase picked identity; histogram update by decrement. This yields same hypergeometric law without comparing raw dependent profile subtypes. But do not let it become another ProfileCount mandate. Prioritize structural G5/C3 and reachability. Feasible margins: construct partitions by splitting each color class into consecutive pieces of prescribed column sizes, using finite order equivalence, then union across colors per pile. `multiPile_card` provides product-factorial fibers once fixed cell sets known. Stationary histogram mass is `prod pileSize! * prod colorSize! /(N! * prod cells!)`; prove via product of independent assignments within each color or count refinements, not by redoing two-color special sums. If a parked requirement truly prevents the exact explicit mass formula, clearly scope it and continue all nondeferred parts.

### 5.3 C6 ordered changing capacities: represent states by one deck, layout metadata

`IndexedTransfer.indexedTransfer_reference` is arbitrary-length **unordered** transfer and `ChangingPiles.draw` a three-pile ordered list. `JointHand.jointHand_conditional_mass` and `PositionTupleLaw.tuple_uniform_law` supply ordered sampling. Avoid dependent equality casts in a new general interpreter. Keep ordered state `Deck N`, capacity layout n:Fin p→Nat with sum N, canonical contiguous blocks from cumulative offsets. A draw/deal/return is a **fixed reindexing permutation** of positions (remove prefix of source block and insert at specified end of destination block, preserve other relative orders). New layout metadata has updated capacities. Build permutation by concatenating lists of old positions, using nodup and complete coverage; or `glueBlocks` between refined before/after segments of equal lengths. Forward/pullback order pinned by pointwise evaluation of each segment. Since deck is same type no indexed cast in ordered run. All identities preserved by equivalence, new length from new layout. Uniform full ordered deck preserved by any such fixed permutation. Not necessarily true for adaptive card-dependent routing: state assumptions.

For uniform conditional on old allocation A, moved prefix is uniform subset (and ordered prefix uniform injection) by existing fiber/sample counts. New owner law equals `transferKernel` (same card set, irrelevant append order); prove **conditional** projection identity only. For arbitrary deck, top draw determined; regression two decks same A different top show no lumpability. Even conditional uniform input does not imply new deck uniform within destination pile when known previously held cards are retained in order; if continuing allocation-only transfer schedule, explicitly insert resets or track ordered law. Conditional on uniform *full ordered deck*, deterministic reindexing transports full uniform reference; indexed observation of final layout is uniform allocation. Use generic `IndexedRun` for heterogeneous observation/reference kernels and perturbation bounds, not rebuilding for length 2/3/4. Test N=12 layouts (6,2,2,2), e.g. deal 1 from draw to each hand, discard 1, recycle discard, verify zero draw forbidden and conservation; record real order conventions. This closes genuine G7 scope, not empirical game play.

## 6. Final verification and audit checklist

- Current initial L6 report at `b055556` is useful baseline, not final. Rerun after generic execution/cost, direct, random cut, projected bound, verified fold and remaining gates land. Record exact HEAD, commands, theorem names and axiom sets; compare to approved native scalar trust baseline. No blanket claim about all canonical files based on grep or axiom audit of a subset. Build targeted new leaves, reverse importers, aggregator, `dev/verify_next_phase.sh` and independent Python tests; keep large sweeps out of fast gate if measured and documented. No `native_decide` over `Deck 99`, no sorries or placeholder kernels. Keep prior scalar placeholder `terminalBinaryProtocol` explicitly marked nonoperational (don't use in certificate).
- Audit semantics separately: strict threshold; initial laws; orientation; physical random subset vs deterministic block vs random size; ideal reset inserted or not; cost units and sampler overhead; conditional vs actual; selection optimality vs certificate criterion. If source statements use `TV(w,w_star)` ensure w_star ideal and normalized, not self-TV. If API accepts matching lengths, guard or pair list; never count an identity fallback as physical schedule.
- Manifest: distinguish compiled universal operational bound from exact arithmetic (e.g. 66 witness until built), verified fold vs Python, ideal mixture vs literal cut, assumptions vs measured data. Fix open-item wording and park only explicitly approved research; `G0/G8 and F5-adjacent debts` is too broad to act as blanket exclusion of nondeferred core obligations. Cite existing Fisher–Yates, Bayer–Diaconis, GSR, etc.; no novelty claim for standard arguments or this projection estimate without separate literature verification. Do not infer full goal completion from the scalar 32 minimum.
- Stop criteria: no endless proof search; if a representation stalls twice, isolate generic lemma in leaf, use the alternative indicated, checkpoint diagnostics, advance independent tasks. Do not repeatedly regenerate already compiled proofs. Preserve user and parked files. Use coauthor convention from repo. This handoff does not replace the goal; operator need not reconfirm routine choices.

## Independent regression evidence

From repository root: `python dev/inkling-hints/2026-11-29-followup/check_boundary_and_optimizer.py`.

Checked on reviewed snapshot with Python stdlib: 175 fair/biased small prefix laws, 88,555 weighted label words, 505,570 coordinate-removal identities, 1,278 explicit priority-permutation conditional agreement cases, 12 literal random-size ideal mixture laws (including unequal piles and nonidentity starts), 560 weighted selection scenarios. Large arithmetic uses compact descent counts, not permutation enumeration. Bounded one-cut optimum remains 66 with sharper budget 0.000817157911249; simple bound 0.000817193563441. These are exact checks, not compiled Lean or a literature novelty assertion.
