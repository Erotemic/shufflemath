# L5 integration sprint after `8eea1f7913b4`

Status: **external proof assistance, not compiled Lean code**. Supersedes the execution recipe in section 4 of `2026-11-29-current-closure-after-ba7ae4a.md` where that recipe asks for now-landed supporting mathematics. Does not supersede the acceptance matrix, change goal `20261128183707-6129jh`, or change scope. Reconcile this with current HEAD before starting. The snapshot's handoff reports green builds; external review did not have Lean/Lake.

## 0. Read this first: the next five outputs

The current work is an integration problem. The following existing modules already give almost all of the necessary combinatorics: `BoundaryBlock`, `BoundaryExpectation`, `StablePrefix`, `TieRankCoupling`, `BoundaryFiber`, `ConditionalTV`. Do NOT reprove the sorted-subset enumeration, joint `(R,J)` uniformity, exact conditional disagreement, expected size of the boundary, or scalar 99-card budget. Do not spend more batches on auxiliary cut identities unless an exact missing identity is needed in one of the following capstones.

1. **Single-pile averaged coupling:** for IID labels, under a single joint source of labels and random priorities, the probability of different prefix membership is bounded by `n*pmax/4`. Fair specialization `n/(4*a)`. Endpoints zero. Export the actual law-level TV corollary.
2. **Fixed physical cut:** push the two coupled pullbacks into the actual ordered deck, apply `twoPileSwap`, then observe `obsAlloc`. Bound the *mismatch event itself* by the two prefix-mismatch events. This avoids constructing a total dependent `Allocation` from arbitrary `Finset` pairs.
3. **Random physical cut:** define the actual Deck-to-Deck kernel for sampling `twoPileWK` then applying `twoPileCut`; prove the ideal observed mixture is the uniform-deck marginal. Bound finite observed mixture TV by the weighted sum of fixed-cut bounds.
4. **Terminal shuffle:** compare actual finite post-riffles to ideal reset at the SAME actual pre-cut law; compare ideal-reset output to uniform by the fiber TV isometry. Connect both finite legs to `RiffleSchedule.leftRightsComposite`. Export concrete `kernelOfCosted` and `protocolCost` theorem for pre 16+16, random-size cut, post 17+17.
5. **Bias and closure:** use the same single-pile coupling to finish physical inverse-pullback biased scenarios (keep existing explicitly RANK-oriented model separately). Add the concrete 66 certificate to the optimizer comparison/report; then move on to the still-open G5–G8. Do not certify global actual-TV optimality or equate 66 riffles with total cost including the sampled cut.

The proposed declaration names below are names for NEW theorems, not assertions that they already exist. The Lean snippets are proof skeletons; adjust binder names and tactic syntax against the pinned Mathlib. Small theorem boundaries and named `have` facts are preferable to unfolding dependent distribution implementations or large carriers. No `native_decide` over `Deck 99` or its permutation carrier. The existing scalar witness *is* an appropriate `native_decide` target.

## 1. Finish the single-pile coupling in one integration module

Suggested module `Shufflemath/FiniteDeck/ProjectedPrefix.lean`, importing `ConditionalTV`, `BoundaryExpectation`, and `BiasedRankLaw` (and `GSRSegHeadline` if needed for the uniform product lemma). Put shared generic probability helpers at an appropriate lower-level module rather than importing the whole optimizer into L5 just for one projection lemma.

### 1.1 All-label conditional bound (including no crossing)

Current `Shufflemath.conditionalDisagreement_le_quarter_b` assumes a crossing label `j` with `L(j) < k < L(j)+E(j)`, whereas `expectedBlockCard_biased` averages over every label word. Bridge this once. Target, for `hn : 0 < n`, `hk : k ≤ n`:

```lean
-- proposed
 theorem disagreement_le_boundaryCard_quarter (n a : Nat) (hn : 0 < n)
     (k : Nat) (hk : k ≤ n) (ell : Fin n → Fin a) :
     disagreementProbability n a hn k ell ≤
       ((boundaryBlock ell k).card : Rat) / 4 := ...
```

In nonempty case choose `i ∈ boundaryBlock ell k`, let `j := ell i`, take crossing predicate from `boundaryBlock_mem`. Identify the block with the full label fiber: if `x` is in block then `boundaryBlock_same_label` gives equality to `ell i`; if `ell x = ell i`, rewrite its `boundaryBlock_mem` predicate with that equality. Thus `card = labelEqCount ell j`. Apply `conditionalDisagreement_le_quarter_b`. Using just `boundaryBlock_card_of_nonempty` supplies a label with the right cardinality, but not directly its crossing predicate; prefer the witness `i` for both.

Empty case (this is not the same as globally injective labels!): prove for every priority permutation `σ` that the two prefixes agree. For each original position `i`, write `j=ell i`, `L=labelBelowCount ell j`, `E=labelEqCount ell j`. BOTH original rank values lie in `[L,L+E)`:

* ordinary rank: `rankVal_eq_labelBelow_add_sameBelow`; `sameLabelBelowCount ell i < E` because its filter is a subset of the label-fiber filter with `i` erased. Establish strict cardinality via `Finset.card_erase_of_mem` and `Finset.card_le_card` (or strict subset). The lower bound is immediate.
* tie rank: `tieRank_boundary_rank_eq n a hn k ell σ (rfl : ell i = ell i)` gives exactly the same formula with the predecessor predicate `σ w < σ i`. Same erase argument. This theorem's name contains `boundary` but its actual signature does NOT require a crossing hypothesis.

`boundaryBlock_empty_iff` implies `¬(L < k ∧ k < L+E)` for each `j`; hence `k ≤ L ∨ L+E ≤ k`. In the first case both ranks are `≥ k`, so neither membership holds; in the second both are `< k`, so both hold. `ext i; simp only [selectedPrefix, tieRankSelected, Finset.mem_filter, Finset.mem_univ, true_and]`, then `omega` using the four interval inequalities. Unfold only `disagreementProbability` and use the equality for all `σ` to make its numerator zero. That handles endpoints as well. Optional separate `selectedPrefix_zero`, `selectedPrefix_full`, and tie counterparts follow directly from rank range; do not need more cut geometry.

### 1.2 A general indicator-expectation identity

Both expectation theorems in `BoundaryExpectation.lean` are expressed as **sums over cards of subtype-fiber probabilities**, not as a sum over words. Avoid a long distribution extensionality proof: prove one general finite double-counting lemma, then use it for biased AND fair labels. Given finite types `X,I`, `s : X → Finset I` and `w : X → Rat`,

```
Σ x, w x * (s x).card
 = Σ x, Σ i, if i ∈ s x then w x else 0
 = Σ i, Σ x, if i ∈ s x then w x else 0
 = Σ i, Σ x : {x // i ∈ s x}, w x.val.
```

Lean proof directions: use `Finset.sum_filter` to reduce the first inner sum to `(s x).sum (fun _ => w x)`; then `Finset.sum_const`, cast of card, and `ring`. `Finset.sum_comm` swaps the sums. The last equality is a filter/subtype reindex; use `Fintype.sum_subtype` if its pinned signature matches, otherwise reindex using the bijection between the subtype and the filtered `univ` (or `Finset.sum_subtype`). Do not rely on definitional equality of separately synthesized `Fintype` instances. If simp fights the subtypes, isolate this one small theorem with arbitrary finite `X,I` and prove it once via `Finset.sum_bij` or `Fintype.sum_equiv`.

Instantiate `X = Fin n → Fin a`, `I = Fin n`, `s ell = boundaryBlock ell k`, `w ell = ∏ i, p (ell i)` using `biasedLabels_mass`. For `0 < k < n`, `expectedBlockCard_biased` now gives `Σ ell, mass labelLaw ell * card(B ell) ≤ n*pmax`. At `k=0` or `k=n`, `boundaryBlock` empty for every word: `L+E ≤ n` is a filter cardinality bound from `labelLeCount_eq_filter`. Prove once if not already available. Alternatively use the direct endpoint disagreement zero and avoid applying the expectation theorem at endpoints.

For fair labels use either `expectedBlockCard_fair` and the same indicator lemma with constant weight, or the biased specialization `p j = 1/a`. The latter reuses all the biased work and `biasedRankLaw_uniform`. Distinguish the fair *equality of expected block size* from the upper bound on actual TV.

### 1.3 Use one joint source, not a separate law for every label word

Let `L = biasedLabels p ha hn hp_nonneg hp_total`, `S = GSR.uniformDist (Equiv.Perm (Fin n))`, `J = distProduct L S`. Let `F (ell,σ) = selectedPrefix n a hn k ell`, `G (ell,σ) = tieRankSelected n a hn k ell σ`.

Export a lemma with the following **actual event bound** (stronger interface for later physical assembly than a TV bound alone):

```
M(J,F,G) := Σ z, if F z = G z then 0 else Dist.mass J z
M(J,F,G) ≤ (n : Rat) * pmax / 4
```

and a zero-at-endpoints version. The proof is `distProduct_mass`, `Finset.sum_product` and factor the label weight out of the inner priority sum. Its normalized value is exactly `disagreementProbability` by `mismatchSum_uniform` in `TieRankCoupling.lean` (orientation of equality can be flipped with `eq_comm`). Apply 1.1 pointwise using `Dist.mass_nonneg`/`mul_le_mul_of_nonneg_left`, factor the `1/4` outside with `Finset.sum_mul` and use 1.2. It may be cleaner to introduce a generic `mismatchMass ρ F G` plus a helper `mismatchMass_product_condition` reducing the product sum to the expectation of conditional mismatch. Both are generic finite algebra, not shuffle mathematics.

`Dist.tv_maps_le_mismatch J F G` gives the law-level bound once the two marginals are identified. For the first marginal use `map_fst_distProduct` (currently `Optimizer.lean`; consider relocating the generic helper into `Finite.lean` or a small shared module to avoid a dependency cycle) and `Convexity.StdSimplex.map_map`. Or just prove the equality by pointwise mass + inner total 1, exactly as the existing helper. For the second marginal use the uniform tie-rank law below, then map ranks to the observed prefix.

### 1.4 Uniform tie rank for biased IID, with no new orbit argument

`tieRankLaw_uniform` in `Gate6TieRank.lean` is proved for joint UNIFORM labels and priorities. Need biased IID labels independent of uniform priorities. Do NOT apply the fair theorem to a nonuniform label law without proof. Two routes; prefer A.

**A. Reuse the equivariance/right-invariance proof.** Define `biasedTieRankLaw := J.map (fun z => tieRank n a hn z.1 z.2)`. `precompMapEquiv n a θ` maps `(ell, σ)` to `(ell ∘ θ, θ.trans σ)`. Show `J.map (precompMapEquiv n a θ) = J` by `distProduct_map_comp`: the first factor is invariant because `∏ i, p(ell (θ i)) = ∏ i, p(ell i)` by product reindex along `θ`; the second is uniform invariant by `GSR.map_bijective_uniformDist` along a permutation translation equivalence. To prove biased label invariance, reuse the `BinaryStableSort.precompEquiv` function equivalence and the mass formula `biasedLabels_mass`; pushforward mass along an equivalence is mass of the inverse image (via `Dist.map_mass_eq_univ_fiber` and `Finset.sum_eq_single`). This involves no choice of a positive-probability label; zero-probability labels are allowed.

Use `tieRank_precompEquiv` exactly as `tieRankLaw_rightInvariant` does, then `uniformDist_of_rightInvariant n`. This proof uses only exchangeability, so it is valid for all IID probabilities including `p=(1,0)` and arbitrary alphabets. Do not claim it for independent but nonidentically distributed card labels.

**B. Equivalent independent reindexing proof.** `tieRank ell σ = σ.trans (rankEquiv (ell ∘ σ.symm))`. Under IID, `(ell ∘ σ.symm, σ)` has the same independent product law as `(ell,σ)` (condition on σ, prove first marginal invariance). Now for each fixed reindexed label word the map `σ ↦ σ.trans rankEquiv(ell')` is a bijection, so it maps uniform σ to uniform ranks. A sum over ell' collapses by total mass 1. Use this if precompMapEquiv instances cause elaboration trouble.

For uniform labels `distProduct_uniform_is_uniformProd`, `tieRankLaw_uniform` already gives the result; a separate fair proof may land sooner, but use a common J interface so biased extension is a small change. `ΩTieRank` uses a custom local `Fintype` inside the original theorem; if those instances obstruct rewriting, compare masses with `GSR.mass_uniformDist` plus `Fintype.card_congr` or use A without ever unfolding `tieRankLaw`.

### 1.5 Orientation and exported observation law

Define `rankPrefix (r : Equiv.Perm (Fin n)) := Finset.univ.filter (fun i => (r i).val < k)`. `rankEquiv_apply` identifies `rankPrefix (rankEquiv ... ell) = selectedPrefix ... ell`, while `rankPrefix (tieRank ... ell σ) = tieRankSelected ... ell σ` is definitional. For a physical pullback `q`, the original positions selected by a new-position prefix are `rankPrefix q.symm`, NOT `rankPrefix q`. A suffix is the complement of a prefix of length `n-k`. Use `Finset.ext`, `Equiv.apply_symm_apply` and `omega`. Uniform pullbacks are uniform because inversion is a bijection.

Export a lemma for the fair `BinaryStableSort.pullLaw` observed with `q ↦ rankPrefix q.symm`, compared to the uniform permutation law; TV ≤ `min 1 (n/(4*a))`. Biased analogue: `biasedPullLaw := (biasedRankLaw ...).map (fun q => q.symm)`, TV ≤ `min 1 (n*pmax/4)`. Keep the existing `biasedRankLaw` and `biasedTwoPileKernel` as explicitly rank-oriented experiments. `experiments/projected_precut_sensitivity.py` itself documents that it is NOT production pullback orientation; do not silently change it or use its results to certify the pullback. Add a second, labelled physical scenario or a mode switch. Full permutation TV is inversion invariant, prefix TV is not. Regression test: labels `(2,0,1)` give rank `(2,0,1)` and pullback `(1,2,0)`.

## 2. Two-pile coupling without constructing new dependent allocation values

The slow path is to define an allocation-valued map from two arbitrary finsets and prove it has the prescribed capacities (or build a dependent product of legal k-subsets). **Do not do that.** Direct same-source coupling lets us use the allocation values the current implementation already constructs from actual decks.

Let `N=m+n`, `P=twoPilePartition N m`, `obs=obsAlloc P hP`, `D=twoPileCut N m hm k`. Given pre left and right joint sources `JL, JR` (labels + priorities from §1), define on their independent product:

```
qF(z) = roundEmbedMap N m hm
         ((rankEquiv ellL).symm, (rankEquiv ellR).symm)
qH(z) = roundEmbedMap N m hm
         ((tieRank ellL σL).symm, (tieRank ellR σR).symm)
eF(z) = (qF(z)).trans d
eH(z) = (qH(z)).trans d
F(z) = obs (D.trans eF(z))
H(z) = obs (D.trans eH(z))
```

`trans` applies its left argument first; `eF new = d(qF new)` and the cut deck at position `j` is `d(qF(D j))`. Keep this pointwise equation explicit. `qF` is pullback, not rank. For equal prefix sets from §1 at lengths `m-k` (left) and `k` (right), `F(z)=H(z)`:

1. For left, prove the selected suffix of original left positions for a pullback `qL` is the complement of `rankPrefix qL.symm (m-k)`. Image into cards via `fun i => d (leftPosition N m hm i)`. Right selected prefix similarly uses `rightPosition` and `rankPrefix qR.symm k`. Use `FiniteDeck.embed_m_left`/`embed_m_right` (in `WithinPileOrbit.lean`); their conclusions are the componentwise embedding evaluation. `Finset.mem_image` plus the local inverse simplifies the membership characterization. You can avoid comparing actual finset images directly by showing for every card `x`, it belongs to one selected block iff its original local position's rank satisfies the appropriate inequality.
2. `twoPile_obsAlloc_zero_card_eq_startCards_sdiff_union` and `twoPile_obsAlloc_one_card_eq_selected_union_sdiff` (new at this HEAD) identify the two destination card sets in terms of those selected sets and the old pile card sets. Both embedded local permutations preserve the original pile card sets (`embed_m_imageLeft`, `embed_m_imageRight`, `act_d_preservesMembership`, or componentwise image equality). Thus both output pile-card sets agree.
3. `obsAlloc_eq_iff` and `Fin.forall_fin_two` (or `fin_cases`) upgrade that to equality of the already well-typed allocations. No dependent subset cardinality constructor, no arbitrary filler allocation, no need for injectivity of the selected-pair map.

Target lemma should be purely deterministic, taking `d`, two permutation pairs `(qL,qR),(qL',qR')` and equality of the indicated rankPrefix sets; do not mention probabilities in its proof. For `k=0` both prefix comparisons are endpoints; cut leaves original membership. For `k=min(m,n)`, **only the smaller pile is automatically an endpoint** unless `m=n`. The larger pile may still have a nontrivial selected subset. In the 50/49 example, at k=49 the right contribution is zero, but the left contribution need not be. Avoid the handoff's ambiguous phrase "zero at endpoints" as a statement about the whole mixed cut.

### 2.1 Bound the joint mismatch event by two marginal events

A generic lemma reusable later for arbitrary-pile coupling:

```
(F(z)=G(z)) whenever PL(z.1)=QL(z.1) AND PR(z.2)=QR(z.2)
⇒ M(distProduct JL JR,F,G) ≤ M(JL,PL,QL)+M(JR,PR,QR).
```

Pointwise `if F ≠ G then 1 else 0 ≤ if PL ≠ QL then 1 else 0 + if PR ≠ QR then 1 else 0` with parentheses around the two conditionals. Prove by two `by_cases` and the deterministic implication. Multiply by nonnegative product mass, sum, use `distProduct_mass`, `Finset.sum_product`, and `Dist.sum_mass` to cancel the unused independent factor in each sum. Alternatively express each event expectation as the mass of a pushforward through `Prod.fst`/`Prod.snd`. This avoids building separate TV bounds on joint dependent allocation maps and then trying to lift them.

Apply `Dist.tv_maps_le_mismatch` to F,H and the union bound above. Identify their laws using `distProduct_map_comp` (pushforward factors before applying `roundEmbedMap`, then `permutationActionKernel`, then the cut observation). The finite side is exactly `preResetDestAllocLaw` for the actual local pullback kernel. The reference side is the same with uniform local permutations; §3 identifies this with the existing `precutDestAllocLaw`. Therefore fixed-cut bound:

```
TV(preResetDestAllocLaw F_P d D, precutDestAllocLaw d D)
 ≤ eps(m,aL,m-k) + eps(n,aR,k)
```

where `eps(n,a,j) = 0` for `j=0` or `j=n`, else `n/(4*a)` (optionally clip the sum at 1 via `Dist.tv_le_one`). IID biased form uses `n*pmax/4`. The coarse constant bound `m/(4*aL)+n/(4*aR)` is sufficient for the 66 witness. Do not delay the witness to derive a tighter weighted endpoint or exact-cut-dependent bound.

## 3. Ideal embedded local permutations = existing fiber reset (generic)

This is a small bridge that removes a Commander-specific dependency and is reusable for G6. Do it in its own module. The reference in §2 must not silently equate uniform permutations on all `N!` positions with the local reset.

Target: for `P=twoPilePartition N m`, `hP`, all `d`, the action of the independent uniform pair of local permutations equals `sourceIdealResetKernel P hP d` (also destination version). Proof:

* `FiniteDeck.fiberOrbit_equiv N m hm d` (in `WithinPileOrbit.lean`) already identifies the within-pile permutation pair with `{e // leftCards e = leftCards d}` via `act_d`; no new bijection on 99 cards needed.
* Show left-card equality iff `obsAlloc P hP e = obsAlloc P hP d`. The first pile's positional set is `leftPositions` (use `twoPilePartition_mem_zero` and `leftPosition_memLeft`/membership char); second is its complement (`twoPilePartition_mem_one`, `leftRight_cover/disjoint`). Under permutations, equality of the left card images implies equality of the right images by complements. Apply `obsAlloc_eq_iff`. Package as a subtype equivalence which is the identity on underlying deck values (`Equiv` record with `Subtype.ext` inverse proofs).
* Compose the two equivalences, yielding `Perm(Fin m) × Perm(Fin n) ≃ {e // obs e = obs d}`. The product uniform law equals the uniform product via `distProduct_uniform_is_uniformProd`; `GSR.map_bijective_uniformDist` transports it to the fiber. Mapping `Subtype.val` gives `fiberLaw obs obs_surj (obs d)` by its existing pointwise mass formula `FiberDisintegration.fiberLaw_mass`; a single preimage for legal output, none otherwise. Reuse `GSR.map_injective_uniform_mass` or prove the mass formula by `Finset.sum_eq_single` and `Fintype.card_subtype` if the subtype instances differ. No need to count the fiber manually (but `card_fiber_obsAlloc` and `twoPilePartition_prod_n` give `m!*n!`).

This also works for empty piles, since `Perm (Fin 0)` is the singleton; don't force positive sizes in the bridge itself. If need to land a quick N=99 specialization, `TerminalReset.H_eq_idealLocalReset`, `Shufflemath.rhoRoundIdeal_eq_localLift_segMembership` (in `GSRSegHeadline.lean`) provide alternate paths; the generic fiber equivalence is cleaner and has fewer Commander-specific rewriting obligations.

## 4. The actual random cut and the terminal inequality

### 4.1 Define the real random cut kernel and commute observation

Proposed definitions (inside `FiniteDeck`, all types concrete):

```lean
noncomputable def randomBlockCutKernel (N m : Nat) (hm : m ≤ N) :
    FiniteKernel (Deck N) (Deck N) :=
  fun e => (twoPileWK N m hm).map (fun k => (twoPileCut N m hm k).trans e)
```

Set `A(d,F) := apply (apply (pointMass d) F) randomBlockCutKernel`. The pre-cut distribution is ordered all the way through; no intermediate ideal reset is inserted. For `obs = obsAlloc ...`, prove

```
(A(d,F)).map obs = apply (twoPileWK N m hm)
                    (fun k => preResetDestAllocLaw P hP P hP F d (twoPileCut N m hm k))
```

Proof by `ext a; rw [FiniteKernel.apply_mass, Dist.map_mass_eq_univ_fiber]`; open only the outer kernel and maps. The mass is `Σ_e mass(F d)e * Σ_k wk(k) * 1[obs(D_k.trans e)=a]`. Swap sums with `Finset.sum_comm`; factor each independent mass using `Finset.sum_mul`, `Finset.mul_sum`; repackage. Generic kernel/measure mixture commutation could be reusable, but avoid needing it for all possible infinite distributions. For a given finite 99 deck the proof uses symbolic sums, not evaluation.

For H=ideal local reset, use `preResetDestAllocLaw_ideal_kernel` in `PreResetProjection.lean` (definitionally same as `sourceIdealResetKernel`) to get `twoPilePrecutMixture`. By `twoPile_randomCut_mixture_mass`, its mass is `1/choose(N,m)` for every allocation. Identify this as `FiberDisintegration.marginalLaw obs`, i.e. the observed uniform-deck law. Use `marginalLaw_mass`, `card_fiber_obsAlloc`, `twoPilePartition_prod_n`, `Fintype.card_perm`, and factorial/binomial identity `m! (N-m)! choose(N,m) = N!`. That exact identity is used in `twoPile_wStarMass_closed` and related redistribution lemmas; reuse the local proof/cast pattern. Both denominator positivity and `m≤N` are essential. This avoids constructing a new allocation-to-membership equivalence or counting every allocation. `ext A` on masses is the right interface.

### 4.2 Compare mixtures

For each k, fixed-cut TV ≤ δpre from §2. Apply `apply_tv_of_row_bound` from `KernelReset.lean` with carrier `TwoPileK N m`, common source `twoPileWK`, and the two allocation-valued kernels from 4.1. This immediately gives the constant sum bound with no extra expectation machinery. If desired later, the weighted sharper bound follows from triangle on pointwise absolute differences: `TV(Σ w_k μ_k, Σ w_k ν_k) ≤ Σ w_k TV(μ_k,ν_k)`. No need to introduce that lemma before the coarse witness.

Now have `TV((A(d,F)).map obs, marginalLaw obs) ≤ δpre`. Export this exact theorem (all starts) for generic local pre alphabets. Do not stop at `TV` of selected subsets or a scalar inequality.

### 4.3 Only the final ideal reset can erase order

Let `ν=A(d,F)` be the actual mixed pre-cut deck law, `H_Q=destIdealResetKernel P hP`, `F_Q` the actual finite terminal local riffles. Suppose `∀ x, TV(F_Q x, H_Q x) ≤ δpost`.

```
TV(apply ν F_Q, U)
 ≤ TV(apply ν F_Q, apply ν H_Q) + TV(apply ν H_Q, U)
 ≤ δpost + TV(ν.map obs, marginalLaw obs)
 ≤ δpost + δpre.
```

First term: `apply_tv_of_row_bound F_Q H_Q ν δpost`. Second: `apply ν H_Q = apply (ν.map obs) (fiberLaw obs obs_surj)` by `GSR.apply_map_kernel` (check orientation; use its symmetry as needed) and `FiberDisintegration.fiberLaw_apply_tv_eq_marginal_tv`. The uniform ideal output is exact by `marginal_comp_fiber_eq_uniform`, not a q3 approximation. This comparison uses actual pre shuffle and actual post shuffle, with ideal reset only as an analytical intermediary. Do not telescope using projected error as an upper bound on a full-order non-reset intermediate. The current coarse all-finite multi-round telescope is legitimate; no need to force that invalid stronger statement.

### 4.4 Exact terminal product error and the physical schedule

Use `RiffleSchedule.leftRightsComposite_eq_correctedU` for **both** finite legs, r/s before, u/v after. `TerminalReset.rowTV_correctedU_exactProductTV` is already the 99/50/49 exact product row bound against `H`; use §3 to identify the reset with `destIdealResetKernel`. Or generalize that theorem to any positive two pile sizes: the proof uses product TV transport + map contraction and `tv_gsrPermutationLawProduct_eq_scalar`, none of which require 99. For the concrete certificate do not block on generalization. The orientation-corrected product is of `BinaryStableSort.pullLaw`, and uniform local inverses are uniform; copy the proof of `rowTV_correctedU_exactProductTV` with the new fiber bridge rather than unfolding Commander `H` repeatedly.

Define actual schedule `pre L^r ++ pre R^s ++ [randomBlockCutKernel] ++ post L^u ++ post R^v` as a list of `CostedKernel (Deck N)` with real step kernels. Each riffle entry reuses `RiffleSchedule.leftRiffleKernel` or `rightRiffleKernel`. `CostedKernel.cost` is **Rat**, with nonneg proofs; the optimizer's integer units can cast in separately. The cost of the random-size cut is a fixed calibrated model constant `c_cut` (includes sampling/moving as defined by model), not the previous uniformly sampled 25-position exchange. If cost depends on k, state an expected-cost model separately; do not claim a fixed additive physical cost for a random variable.

Prove `kernelOfCosted` of this list is `comp (comp pre randomBlockCutKernel) post` by the same list-replicate algebra used in `RiffleSchedule`. Its useful helpers are currently private; promote a generic helper (or small local lemma) instead of relying on an inaccessible name. For cost, use `CostedKernel.protocolCost_append`, `List.map_replicate`, `List.sum_replicate`; then `ring` after casting. Desired generic scalar budget under positive sizes:

```
TV(apply (pointMass d) kernelOfCosted(schedule r s u v), U)
 ≤ m/(4*2^r) + (N-m)/(4*2^s) + productTV(m,N-m,2^u,2^v)
protocolCost = (r+u)*cL + (s+v)*cR + c_cut.
```

At `N=99,m=50,r=s=16,u=v=17`, budget is precisely the already compiled `Optimizer.projectedPreError_simple_scalar_99_50_49`. Export final all-deterministic-start TV `< 1/1000` together with `33*cL + 33*cR + c_cut`. Name it e.g. `randomCut_16_16_17_17_cost_and_certificate`. The actual physical kernel must be in the statement (or an immediately adjacent exact `kernelOfCosted` identity), not hidden behind an arbitrary reference `F_P,F_Q` hypothesis. Do not add 3 exchanges; this is a different family than the 32-riffle terminal-reset protocol. The previously established 68-riffle certificate comparison is within the single random-size block cut family; it is not the global optimum over the three-exchange family or direct full-deck family.

## 5. Report, biased sensitivity, and bounded optimizer

This sprint's exact checker independently validates the single-source coupling, orientation bridge, actual sampled cut, fiber-isometry equality and terminal comparison (small decks only). It covers unequal piles, all starts for N≤4 and representative starts at N=5,6, deterministic labels and skewed rational labels, empty piles, different pre/post alphabets. Run it before the proof and after changes. Reuse `dev/inkling-hints/2026-11-29-followup/check_boundary_and_optimizer.py` for the exact 99 scalar/frontier calculations (preserved by previous overlay). Do not use new finite enumerations to replace the general proof.

Add one physical pullback sensitivity mode to the existing report (or separate script): same biased p on each card, label law `∏p(label_i)`, invert rank before applying to deck. Compare `TV(full pre,H)`, `TV(observed pre, observed H)`, exact mismatch probability and `n*pmax/4` (clip at 1). Uniform physical model specializes to the compiled fair result. Rank-oriented experiments remain valid separately, but do not present mixed rank/pullback scenarios as a single uniform physical orientation. For repeated binary biased riffles the effective label vector is a product of digit probabilities in the correct order; max probability is `max(p,1-p)^r` when steps IID. State whether a single a-ary biased label draw or r binary draws are modeled; only claim equality with the composed kernel if a corresponding biased composition theorem is proved. This distinction prevents accidental extension of fair binary composition.

Keep the existing L4 optimizer for the 3-exchange `(r,s)` family and its proved weighted minimum. To close L5 comparison, add the new candidate with its own model/cost and certified sufficient TV, alongside the 43-riffle, 32-riffle, 17-direct and 68-vs-66 single-cut comparison. An executable 4-parameter enumeration of a bounded single-cut family can use nested `List.range` or a pair of `boundedFamily` enumerators; exact feasibility via rational comparison, with no full-deck computation. For minimum under the stated scalar bound, either prove an appropriate lower bound or verify a finite range using `native_decide` on compact numeric candidates only. No requirement to prove global actual-TV optimality. Reuse existing `foldBestCost` proof rather than implement a second pair optimizer; generalize the list fold to a generic candidate type if needed. Positive weighted costs and finite caps must be explicit. The user already approved a documented no-improvement outcome, but the current 66 witness gives a concrete improvement over the full-order one-cut sufficient bound.

## 6. After L5: avoid returning to the wrong finish line

Read the original `2026-11-29-current-closure-after-ba7ae4a.md` §5 and acceptance matrix. Their G5–G8 recipes remain active; the old L4/early L5 execution steps are superseded by landed source. The remaining work is not just another audit. Suggested next order (change if current HEAD makes it obsolete):

1. G5 structural physical exchange: use `obsAlloc_eq_iff`, `MultiPileOrbit.glueBlocks_preservesEveryPile`, existing fixed-pair histogram commuting square. For every source allocation and every legal pair of piles, a literal sampled equal-size positional subset exchange induces the named allocation kernel; condition on actual deck `d` and push uniformly sampled position subsets through its bijection. For histogram reachability split card identities by color using independent finite equivalences: assign each color to piles of required counts, glue disjoint color blocks, prove desired pile margins and histogram. Do not use excluded ProfileCount/A1.2 to block structural reachability. Compile an actual three-pile toy.
2. G6 arbitrary-pile local shuffles: use a fixed partition, each pile's local position subtype and an `Equiv` with `Fin (P i).card`; glue permutations across disjoint blocks or use `Equiv.sigmaCongrRight` on `Σ i, P i`. For degenerate size 0 or 1, define local law as point mass on identity instead of manufacturing `0<n`. Push product or individual embedded local kernels to Deck N; prove preservation of `obsAlloc`, uniform reference (the generic fiber proof in §3 is the two-pile prototype), compose arbitrary lists and get terminal row errors by `apply_tv_of_row_bound` / telescope. `GeneralSchedule` currently uses a concrete Commander carrier; lift algebra, not constants.
3. G7 heterogeneous ordered transfers: old closure guide gives the detailed fixed Deck N / changing layout representation. Implement pullback position permutations by writing **new-to-old slot order** as a concatenated list of old disjoint blocks and chunks, prove `Nodup` and coverage of `Fin N`, build `Fin N ≃ Fin N` via `Equiv.ofBijective` or compose block equivalences. Explicitly define which source end is drawn and which destination end receives the ordered chunk; prove exactly that slot order. Carry layout changes outside the random state (static legal sequence). Interpret kernels on fixed Deck N with changing reference layout, compose via `indexedRun`. Uniform on all ordered Deck N is preserved by each deterministic bijection; conditional hand laws still need the stated uniform-fiber assumptions. Do not assert unconditional lumpability of ordered draw from allocation. Run the previous closure regression checker for G7/G8. If elaboration stalls, first land a single transfer with arbitrary legal sizes using this representation, then induct on a list of actions with layout transitions; avoid a new heterogeneous inductive distribution carrier.
4. G8 exact observed mixing square: for full-deck random transposition of two positions, transporting them through the actual deck `d` gives uniformly sampled distinct card identities (bijection on ordered distinct pairs), so observing post-swap allocation equals swapping those owners. Prove pointwise for deterministic swaps, then use map transport of uniform pair noise. `AllocationProjection` provides observation; existing `MixingBound.positionSwapKernel_tv_run_uniform_of_law` and `histObserve_run` provide generic transport. `run` commutation by induction, target observation of uniform deck, TV contraction. No new asymptotic mixing analysis. Finish generic cost/protocol and non-Commander examples per matrix.
5. Only when these and remaining nonexcluded rows are actually delivered, refresh manifest/exports/report and full semantic/axiom audit. A coarse but valid all-finite L2d telescope may fulfill that row's core requirement; don't insist on an invalid projection-only inequality. Mark exactly what theorem satisfies the contract and what stronger variants are optional. Do not turn a blocked core item into a new exclusion.

## 7. Execution discipline for this sprint

Expected smallest next lemma is §1.1 (all-word conditional bound), then §1.2/§1.3. After each, record the exact theorem name and use it in the next theorem; no additional conditional-geometry exploration. If a helper is proved but unused in the next bridge, check whether it is needed at all. Keep the acceptance matrix readable by replacing the giant L5 list of supporting facts with a few module-level references and a checklist of the five outputs in §0; leave old proof evidence in git and the literature manifest. Do not delete canonical supporting proofs or independent tests. Do not overwrite the active goal or change harness state.

Suggested targeted build sequence (new module names illustrative): `ProjectedPrefix`, `ProjectedCut`, `RandomCutSchedule`, aggregate `Shufflemath`, then `./dev/verify_next_phase.sh`. Include new modules in the aggregator and verification list and record the compiled theorem signatures and `#print axioms` of the headline (standard project baseline). `native_decide` on scalar budgets only. If stuck after two attempts on a dependent expression, abstract the surrounding finite algebra into a theorem with explicit `Fintype`/`DecidableEq`/`Nonempty` variables and instantiate after proving it; use source-level interfaces instead of `unfold`ing `Dist.ofFun` or large carriers. If the main capstone is still blocked, preserve the exact smallest failed statement, diagnostics, alternative already tried, and proceed with independent G5–G8 work. Continue the existing campaign.
