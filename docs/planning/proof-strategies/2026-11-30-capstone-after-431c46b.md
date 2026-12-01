# Capstone proof recipes after 431c46b — finish the physical theorem

Basis: `431c46b391150946d3205a502d7182acdf221f03`, goal `20261128183707-6129jh`. This is a focused supplement to `2026-11-29-integration-after-8eea1f7.md` and the current closure matrix, not a replacement goal. The snapshot has ten commits after 8eea1f7 (including the installed assistance overlay and resource ledgers). The recipes below are independently checked mathematics and source-reviewed Lean sketches; they are NOT claims of newly compiled Lean results. Run the new exact checker `python dev/inkling-hints/2026-11-30-capstone/check_capstone_bridges.py`. Preserve previous proofs and tests.

## 0. What not to repeat; the next five exports

`876c203` solved the stalled algebraic step (`mismatchMass_le_budget`, `step2`: `simp_rw [Finset.sum_div]` then `Finset.sum_congr` and `ring`). The module `PrefixExpectation.lean` also contains the general weighted one-pile bound, product mismatch bound (`77b1c65`, `e16a534`), unequal-alphabet joint prefix bound (`b453970`), and endpoint theorem (`5fe8196`). These are implemented. The previous guide's §§1.1–1.3 and product-union combinatorics are superseded. Do NOT redo boundary counts, expectation, or conditional coupling. `Optimizer.projectedPreError_simple_scalar_99_50_49` is already compiled according to the commit record. L4 unequal-alphabet execution and weighted selection and the direct baseline are also landed, so preserve them.

The remaining capstone has five deliverables:

1. The marginals of the *existing* joint label/priority source are the physical pullback and ideal uniform permutation laws (including biased IID).
2. Equality of the two prefix sets implies equality of the actual post-cut allocation. Export a fixed-k allocation TV bound using the product mismatch theorem, not another prefix-TV theorem.
3. The independent uniform local-permutation action row is precisely the uniform conditional allocation-fiber law. This also opens G6; see §3 for a general-pile construction and §3.2 for the simpler two-pile route.
4. The actual sampled-cut kernel and its observed row have TV at most the pre budget; replace ONLY the final finite leg by an ideal destination reset in the analytical comparison. Then add the actual post-riffle product bound.
5. Export the concrete costed 16+16 / one hypergeometric-size positional cut / 17+17 protocol at N=99,m=50, every start; its TV is <1/1000. Integrate a physical biased scenario and the report. Then finish G5–G8 (see §6 and previous closure guide §5). The active goal remains open until all nondeferred obligations are complete.

Order of the first three bridges is flexible. If tied-rank uniformity or a dependent type is blocking, the §6.1 G8 proof is independently actionable; do it, then return. Do not park a core item or declare completion. In this sprint prioritize using a landed result in a downstream theorem before expanding its API.

## 1. Remove the accidental restriction in the product coupling API

Source at `PrefixExpectation.lean:433` and `:557`:

```
mismatchMass_product_le ... (PL QL : α → X) (PR QR : β → Y)
  (F G : α × β → X × Y) (h : ...) : ...
tv_maps_le_marginal_mismatch_sum ... (F G : α × β → X × Y) ...
```

These are stated with a pair-valued codomain, but **the proof only uses equality of F/G outputs**, never `Prod.fst`, `Prod.snd` or `Prod.ext` of these outputs. The restriction is accidental. The actual physical cut outputs `Allocation N 2 ...`, not `Finset (Fin m) × Finset (Fin (N-m))`. Generalize both lemmas *in place*, preserving all existing callers and bodies. Precisely:

```diff
-theorem mismatchMass_product_le {α β X Y : Type*} ...
+theorem mismatchMass_product_le {α β X Y Z : Type*} ...
+    [DecidableEq Z]
     ...
-    (F G : α × β → X × Y)
+    (F G : α × β → Z)
     ...
-theorem tv_maps_le_marginal_mismatch_sum
-    {α β X Y : Type*} ...
+theorem tv_maps_le_marginal_mismatch_sum
+    {α β X Y Z : Type*} ...
+    [Fintype Z] [DecidableEq Z]
     ...
-    (F G : α × β → X × Y)
+    (F G : α × β → Z)
```

Keep other arguments unchanged; the first lemma needs no `Fintype Z`, the second does for `Dist.tv_maps_le_mismatch`. The `hpoint`, `hL`, `hR`, and `calc` proof statements in the first lemma depend on no pair-output operations, so their bodies need no conceptual changes. `Prod.ext` occurs later in `twoPile_prefixTV_le_union`, which is just a caller. Build `PrefixExpectation` and reverse importers. If editing an exposed signature is undesirable, put the generalized versions beside the old ones and make the old ones specializations. Do not duplicate the long proof. No new probability theory required.

For the physical theorem instantiate X/Y as the two finite sets of original local positions, Z as the allocation carrier. Use exactly `mismatchMass_le_budget` twice. The marginal `mismatchMass JL PL QL` is definitionally `mismatchMassProduct` if `PL := tieRankSelected` and `QL := selectedPrefix` in that order. Keep the TV orientation ideal first, actual second until the end, then use `Dist.tv_comm` or the repository's actual symmetry lemma (find with `rg 'theorem .*symm|theorem .*comm' Shufflemath/TotalVariation.lean`). This avoids constructing an allocation from arbitrary pairs of finsets and avoids proving a new product-mass identity. An equivalent alternative if a signature cannot change is to prove the original pair-law bound transfers through a total observation of the pair, but it needs a left inverse/validity argument; the generalized coupling is strictly simpler.

## 2. Two short bridges for the actual source and fixed cut

### 2.1 A single mass-preserving change of variables gives uniform tie ranks for *all* IID p

Do not fight the custom local `Fintype` in `tieRankLaw_uniform` and do not assume that a fair tie-rank theorem applies to biased labels. There is a particularly direct construction using exactly the existing `jointBiasedSource` and `tieRank` from `Gate6TieRank.lean:56`.

Write `J = jointBiasedSource (p := p) ha hn hp_nonneg hp_total`. Its sample is `(ell, sigma)` and its mass is `prod_i p(ell i) / n!` by `distProduct_mass`, `biasedLabels_mass`, `GSR.mass_uniformDist`. Let `eta = fun j => ell (sigma.symm j)` and `R(eta) = rankEquiv n a hn eta`. Define the equivalence on the *same* pair type:

```
T(ell, sigma) = (eta, sigma.trans (R eta))
T^-1(eta, r):
  let sigma := r.trans (R eta).symm
  (fun i => eta (sigma i), sigma)
```

Why inverse? The second component of T is exactly `tieRank n a hn ell sigma`. Given eta,r the formula gives sigma with `sigma.trans (R eta) = r`, and `ell(sigma.symm j) = eta j`. In the other direction, the reconstructed sigma is `(sigma.trans R).trans R.symm = sigma`, and the reconstructed label word is `ell ∘ sigma.symm ∘ sigma = ell`. No assumption about positivity of individual labels, and no enumeration of permutations. T is a bijection even when the label law is concentrated on a single word. Moreover `J.mass (T z) = J.mass z`: reindex the product along sigma.symm using `Equiv.prod_comp` (the repository already uses this in `Redistribution.lean:237` and `HistogramCounts.lean:395`; check the equation orientation), while uniform priority mass is constant.

The mathematical conclusion is stronger than the marginal: `(eta, tieRank)` has the **same independent product law** J. In particular its second marginal is uniform. This is a cleaner use of independence than orbit/fiber counting.

Suggested Lean decomposition (names proposed, inspect actual implicit arguments):

```lean
noncomputable def tieReindexEquiv (n a : Nat) (hn : 0 < n) :
    ((Fin n → Fin a) × Equiv.Perm (Fin n)) ≃
    ((Fin n → Fin a) × Equiv.Perm (Fin n)) where
  toFun := fun z => (fun j => z.1 (z.2.symm j), tieRank n a hn z.1 z.2)
  invFun := fun z =>
    let s := z.2.trans (rankEquiv n a hn z.1).symm
    (fun i => z.1 (s i), s)
  left_inv := by
    rintro ⟨ell, sigma⟩
    let eta : Fin n → Fin a := fun j => ell (sigma.symm j)
    let R := rankEquiv n a hn eta
    have hs : (sigma.trans R).trans R.symm = sigma := by
      rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl]
    change ((fun i => eta (((sigma.trans R).trans R.symm) i)),
      (sigma.trans R).trans R.symm) = (ell, sigma)
    refine Prod.ext ?_ hs
    funext i
    rw [hs]
    exact congrArg ell (Equiv.symm_apply_apply sigma i)
  right_inv := by
    rintro ⟨eta, r⟩
    let s := r.trans (rankEquiv n a hn eta).symm
    have he : (fun j => eta (s (s.symm j))) = eta := by
      funext j
      rw [Equiv.apply_symm_apply]
    have hs : s.trans (rankEquiv n a hn eta) = r := by
      dsimp only [s]
      rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
    change ((fun j => eta (s (s.symm j))),
      s.trans (rankEquiv n a hn (fun j => eta (s (s.symm j))))) = (eta, r)
    rw [he, hs]
```

This is a source-oriented, uncompiled proof sketch; adapt the exact definitional reductions and Mathlib rewrite names to the pinned environment. Write the `hs` statements at the level of `Equiv` compositions with a local `let R := ...` and prove them separately. Avoid `simp [rankEquiv]`! At the distribution level use a small generic lemma: for `e : X ≃ X` and `ρ : Dist X`, if `∀ x, mass ρ (e x) = mass ρ x`, then `ρ.map e = ρ`. Proof: `ext y`; `rw [Dist.map_mass_eq_univ_fiber]`; `Finset.sum_eq_single (e.symm y)`; all nonselected terms zero by injectivity, selected term equals `mass ρ y` by hypothesis. Alternatively the `Finsupp.mapDomain_apply_of_injective` proof in `UniformFiber.lean` avoids summing a large finite type. Do not unfold `Dist.ofFun` under concrete N.

Then obtain `J.map (fun z => tieRank ... z.1 z.2) = GSR.uniformDist _` by applying `map Prod.snd` to `J.map T = J`, rewriting `Convexity.StdSimplex.map_map`, and using the product second marginal lemma (`Optimizer.map_snd_distProduct` is currently in a high-level module; promote to Finite or prove a generic lemma lower down instead of creating an import cycle). First marginal similarly gives the original biased labels `J.map Prod.fst = biasedLabels ...` by `map_fst_distProduct`. These two marginal facts are all that downstream code needs.

Define the actual biased pullback as `(biasedRankLaw ...).map (fun r => r.symm)`. For its uniform specialization **reuse** `pullLaw_eq_map_symm_uniform_biasedRankLaw` (`EulerianBridge.lean:902`) or `biasedRankLaw_uniform` plus `BinaryStableSort.pullLaw`. Thus `J.map (fun z => (rankEquiv ... z.1).symm)` is the actual pullback, while `J.map (fun z => (tieRank ... z.1 z.2).symm)` is exactly uniform by `perm_inverse_uniform` / `GSR.map_bijective_uniformDist`. Prove these equalities as named lemmas with all arguments explicit. Product the two per-pile sources with `distProduct_map_comp`, then use `Convexity.StdSimplex.map_map` to identify the two output laws through the deck action and cut. The same steps apply to unequal alphabets. Uniform and biased results can share the same proof, avoiding the custom Fintype in the older fair proof.

### 2.2 Direct owner predicate: compare one card at a time

The previous guide used selected/unmoved card images. There is an even shorter proof using the already-landed `twoPile_obsAlloc_zero_mem_start` (`Redistribution.lean:1523`). It requires only inverse equivariance and scalar comparisons. It avoids constructing or proving equality of any block-image expressions.

Let `n = N-m`, `P = twoPilePartition N m`, `obs = obsAlloc P hP`. Given **ranks** `l : Perm (Fin m)` and `r : Perm (Fin n)`, put

```
E(l,r,d) = (embed_m N m hm l.symm r.symm).trans d
Z(l,r,d,k) = obs ((twoPileSwap N m k hm hk0 hk1).trans E(l,r,d))
rankPrefix(s,t) = univ.filter (fun i => (s i).val < t)
```

Fix a card x. Its old position is `d.symm x`. Split `finSplit N m hm (d.symm x)` into `Sum.inl i` or `Sum.inr j`. The inverse-split lemmas `finSplit_symm_left/right` imply `d.symm x = leftPosition ... i` or `rightPosition ... j`. Use `congrArg (finSplit ...).symm hs` and `Equiv.symm_apply_apply`, not unfolding casts. With `Equiv.symm_trans`, `embed_m_symm`, `embed_m_left/right`, and `leftPosition_val/rightPosition_val`, you obtain

```
(E(l,r,d).symm x).val = (l i).val        -- old left
(E(l,r,d).symm x).val = m + (r j).val    -- old right
```

Now use `twoPile_obsAlloc_zero_mem_start`, whose RHS is

```
position < m-k OR (m ≤ position AND position < m+k).
```

If x originated on the left this reduces by `omega` (using `(l i).isLt`) to `l i < m-k`; on the right it reduces by `omega` to `r j < k`. Thus

```
x ∈ pileCard (Z l r d k) 0 ↔
  match finSplit ... (d.symm x) with
  | inl i => i ∈ rankPrefix l (m-k)
  | inr j => j ∈ rankPrefix r k.
```

This is the deterministic theorem to prove FIRST. It holds for empty piles as well; no positive-size proof needed in the rank-level statement. `rankEquiv_apply` turns `rankPrefix (rankEquiv ell)` into `selectedPrefix`, and `tieRankSelected` is definitionally the rank-prefix of `tieRank`. For any two pairs with equal left prefixes at m-k and equal right prefixes at k, apply this membership iff twice, rewrite by the two equalities, get equality of the left pile sets by `Finset.ext`. To get allocation equality, `Subtype.ext; funext x`; since each owner is `Fin 2`, equality of membership in pile zero implies equality of owner values (case split on owner zero vs one; `Finset.mem_filter` and `Fin` bounds). Alternatively use `obsAlloc_eq_iff` and the analogous `twoPile_obsAlloc_one_mem_start`. This is all the deterministic work. The 253,250 exact card-owner checks in the new script include empty blocks, endpoint and interior cuts, unequal sizes and nonidentity d; they validate this orientation directly.

Now instantiate the generalized `tv_maps_le_marginal_mismatch_sum` (§1) on the two `jointBiasedSource`s, with F=Z(tie ranks), G=Z(plain ranks) and `kL=m-k, kR=k`. The hypothesis is exactly the deterministic theorem. The two marginal `mismatchMass` terms are bounded by `mismatchMass_le_budget`; use `add_le_add`. Identify the pushforwards by §2.1, `distProduct_map_comp`, `rhoRoundFiniteCorrectedU` and `permutationActionKernel_eq_map`. This yields the desired *allocation-valued fixed-cut theorem*, generic in positive m,n and arbitrary alphabets, with `pmax` budget for biased pullbacks. Fair case `pmax=1/a` gives `m/(4*aL)+n/(4*aR)`. For k=0 the cut is identity and all observed pile membership is unchanged. If k=min(m,n), only the smaller pile automatically contributes zero; do not assert both contributions zero unless m=n. The existing endpoint theorem is correct as stated: both prefix endpoints are required.

## 3. Prove the uniform local reset identity once, then reuse it for G6

### 3.1 General partition route (recommended unless a quick two-pile proof is needed)

`MultiPileFiber.multiPile_equivFiber` is already a proved bijection, not merely a cardinality theorem. `AllocationProjection.obsAlloc_fiber_equiv` is another proved equivalence with exactly the same carrier. `Shufflemath.uniformFiberMapEqFiberLaw` is the uniform-subtype projection identity. Combining these gives a completely generic reset theorem with almost no new counting. Do NOT create another fiber cardinality proof.

Let `P : Fin p → Finset (Fin N)`, `hP : IsPartition P`, `A = obsAlloc P hP d`, `C i = pileCard A i`. `e_i : ↥(P i) ≃ ↥(C i)` is the restriction of d, from `pileEquiv N p P C i d (obsAlloc_pileCard P hP d i).symm`. Then

```
(Π i, Perm ↥(P i))
 ≃ (Π i, Equiv ↥(P i) ↥(C i))           by u_i ↦ u_i.trans e_i
 ≃ MultiFiber N p P C                   by (multiPile_equivFiber ...).symm
 ≃ {x : Deck N // obsAlloc P hP x = A}   by (obsAlloc_fiber_equiv ...).symm.
```

First equivalence has inverse `v_i ↦ v_i.trans e_i.symm`, inverse laws pointwise by `Equiv.trans_assoc` and inverse identities, `funext`. Call this total equivalence E. Its underlying deck value is `(glueBlocks P P hP hP u).trans d`: for x in pile i, compare both sides with `glueBlocks_apply_member` and the defining value of `pileEquiv`; use `roundTripEquivs` if the inverse `Equiv.ofBijective` is opaque (prove `multiPile_equivFiber.symm f = equivsToMultiPile ... f` by applying the forward equivalence). No casts between changing pile lengths. Empty blocks have one permutation, including N=0. Local restriction types are subtypes, so choose `Fintype.equivFin` only when relating to canonical Fin-size riffle kernels, not in the fiber proof.

Map uniform on the family through E using `GSR.map_bijective_uniformDist`. Next map `Subtype.val` and apply `uniformFiberMapEqFiberLaw obs (obsAlloc_surj P hP) A`; the fiber is nonempty by d, the family by identity. By `Convexity.StdSimplex.map_map` and the underlying-deck identity this is exactly `permutationActionKernel ((uniformDist family).map glueBlocks) d`. This proves the ideal local reset for arbitrary piles, and gives the central target reference for G6. `uniformDist family` equals independent uniform coordinates (constant joint mass is product of inverses of local cardinalities via `Fintype.card_pi`, `Finset.prod_inv_distrib` or a straightforward induction). Do not construct a new probability API for dependent products unless finite local schedule composition actually needs it.

### 3.2 If the capstone needs a quicker specialization

Use `WithinPileOrbit.fiberOrbit_equiv N m hm d`, plus the fact that equality of the left card set is equivalent to equality of `obsAlloc` (right set complement). Then `distProduct_uniform_is_uniformProd`, `GSR.map_bijective_uniformDist`, **existing** `uniformFiberMapEqFiberLaw` prove the same identity in two piles. No need to implement the entire general-pile equivalence before L5. The two-pile orbit map's evaluation is already `act_d`; check `fiberOrbit_equiv` direction and `roundEmbedMap` definition. Both routes work; pick one, do not land both as separate competing APIs. If using the general proof, relate `embed_m` and `glueBlocks` by `embed_m_left/right` and `glueBlocks_apply_member` after conjugating via the local `leftPosition/rightPosition` equivalences, not by unfolding `finSplit` globally.

## 4. Compose real random cut + ideal/finite terminal legs

### 4.1 Mixture bridge using a fixed source of k and actual deck

Define the random cut as genuine state-dependent noise, using the literal k-carrier already present:

```lean
noncomputable def randomBlockCutKernel (N m : Nat) (hm : m ≤ N) :
    FiniteKernel (Deck N) (Deck N) :=
  permutationActionKernel ((twoPileWK N m hm).map (twoPileCut N m hm))
```

By `permutationActionKernel_eq_map` and `map_map`, its row is exactly `w.map (fun k => (twoPileCut ... k).trans e)`. Let `ν = apply (F d) randomBlockCutKernel` where F d is the **actual pre law**; by `apply_pointMass` this is the same as the actual finite pre/cut schedule from a deterministic start. For any obs (not just Allocation) prove the generic two-source Fubini identity

```
(apply μ (fun x => w.map (fun k => cut k x))).map obs
 = apply w (fun k => μ.map (fun x => obs (cut k x))).
```

This is simple `sum_comm`. For a target y, both masses equal `Σ x Σ k μ(x)*w(k)*1[obs(cut k x)=y]`. Use `GSR.apply_deterministic`, `FiniteKernel.apply_comp` and `GSR.apply_map_kernel` to push the observation into each row first if easier, then `ext y`; `rw [FiniteKernel.apply_mass, ...]`, `simp only [Dist.map_mass_eq_univ_fiber]`; move each constant multiplier inside the relevant sum by `Finset.mul_sum`, swap sums with `Finset.sum_comm`, `Finset.sum_congr` and `split_ifs <;> ring`. Use explicit carrier-generic statement over X, K, Y, Z to prevent expensive type reduction. Can also prove a generic `distProductFinsupp` expression first; no need to use that if the finite proof works. Never expand a 99-card concrete type while proving this identity.

Instantiate with obsAlloc and F then H (ideal reset). Their k-rows become `preResetDestAllocLaw ... F d (twoPileCut ... k)` and `precutDestAllocLaw ... d ...` via `preResetDestAllocLaw_ideal_kernel`. The theorem `twoPile_randomCut_mixture_mass` is precisely the ideal mixture mass. Prove `twoPilePrecutMixture ... d = FiberDisintegration.marginalLaw obs`: `ext A`, use `twoPile_randomCut_mixture_mass`, `marginalLaw_mass`, `Fintype.card_subtype`, `card_fiber_obsAlloc`, `twoPilePartition_prod_n`, and `Fintype.card_perm`. After casting, this is `m!*(N-m)!/N! = 1/choose(N,m)`, already handled in `twoPile_randomCut_mixture_mass` or earlier redistribution identities. Search for the existing factorial/choose lemma there; positive denominators follow from `hm`. If arithmetic rewriting is awkward, use `uniformDeck_pushforward_eq_uniformAlloc_isPartition`, constant mass of both distributions, and equality of normalized constant masses. No need to recalculate every Fisher–Yates term. `marginalLaw` is constructed by a fiber-cardinality mass formula, not definitionally by mapping the uniform deck. Establish its equality to the uniform pushforward with `ext A`, `FiberDisintegration.marginalLaw_mass` and `ReversibleQuotient.uniformPushforward_mass`.

For the bound on the actual k-mixture: use `apply_tv_of_row_bound K H w δpre` directly with fixed-k rows (or `Dist.pairedMixtureTV` plus normalization for a weighted k-dependent bound). The `Nonempty (TwoPileK N m)` witness is `⟨0, by omega⟩`; `δpre` is independent of k. The previous proof ensures all k rows including endpoints. This exports `TV(ν.map obs,marginalLaw obs) ≤ δpre`. Do not stop at the k-row or joint prefix budget. This equality is the required operational projected pre-error.

### 4.2 Generic final theorem, no extra ideal reset in the protocol

The shortest terminal proof is a general lemma with ν an arbitrary deck law, H the ideal destination reset, and `∀ x, TV(Fpost x,H x) ≤ δpost`. Use the existing theorem `FiberDisintegration.fiberLaw_apply_tv_eq_marginal_tv`, whose RHS is exactly the projected distance needed. Explicit `calc`:

```
TV(apply ν Fpost,U)
 ≤ TV(apply ν Fpost,apply ν H)+TV(apply ν H,U)   -- Dist.tv_triangle
 ≤ δpost + TV(ν.map obs,marginalLaw obs)       -- apply_tv_of_row_bound; next equality
 ≤ δpost + δpre.                              -- observed mixture theorem
```

In the middle proof establish `apply ν H = apply (ν.map obs) (fiberLaw obs obs_surj)` using `(GSR.apply_map_kernel ν obs ...).symm`; H is definitionally the composed fiber kernel (`destIdealResetKernel`). The existing `fiberLaw_apply_tv_eq_marginal_tv` then discharges the equality. No `q3` here: the *single random-size cut* with perfect pre/post reference is uniform, not the three-exchange protocol.

### 4.3 Schedule algebra and 99 witness: target exports before optimization polish

First establish `randomCutSchedule_kernel` using five consecutive blocks (r left binary riffles, s right, one sampled cut, u left, v right). Use already proved `leftRightsComposite_eq_correctedU` for both finite legs. `RiffleSchedule.compList_replicate` and `compList_replicate_append` are private, so make a **generic** `compList_append` and promote/reuse the small replicate lemma, rather than inventing a second cost model. Proof of append: induction on xs; nil is `comp_id_left`; cons follows from `compList_cons` and `FiniteKernel.comp_assoc`. `kernelOfCosted` is definitionally `compList (ops.map CostedKernel.step)`, `kernelOfCosted_cons` already exists. Thus kernel is `comp (comp (leftRightsComposite ... r s) randomBlockCutKernel) (leftRightsComposite ... u v)`. The pre/post really act on the current deck. Cost via `CostedKernel.protocolCost` and `List.map_append`, `List.map_replicate`, `List.sum_replicate`, `ring` as in `riffleSchedule_cost`. Model cost c_cut as one calibrated fixed charge, not a claim of actual measured time independent of k.

The **target all-start theorem** for N=99,m=50 (generic version optional if its proof is a small reuse) is:

```
TV(apply (pointMass d) (kernelOfCosted (randomCutSchedule ... r s u v)), U)
 ≤ 50/(4*2^r) + 49/(4*2^s) + productTVNum 50 49 (2^u) (2^v) / productTVDen ...
protocolCost ... = (r+u)*c_left + (s+v)*c_right + c_cut.
```

For the final row bound reuse `TerminalReset.rowTV_correctedU_exactProductTV`, but you must identify its ideal row `permutationActionKernel Gate6Crux.rho99Ideal x` with H using §3 and the definition of the uniform embedded pair law. If genericizing, follow its proof using `Dist.tv_map_contraction`, inverse product transport, and `tv_gsrPermutationLawProduct_eq_scalar`; don't reconstruct Eulerian mathematics. At r=s=16,u=v=17, rewrite budget to `99/(4*2^16)+...` by `ring` (or `norm_num` on rational constants), then use `Optimizer.projectedPreError_simple_scalar_99_50_49` for strict `< 1/1000`. Export combined exact cost `33*c_left+33*c_right+c_cut` and all-start TV. This is the capstone. No extra 3 exchanges; no ideal resets in the costed list; no `native_decide` on Deck 99. Run targeted builds of new module and aggregate/verify; update matrix with actual theorem signature and axioms.

Report: the 66 count improves the **single-cut sufficient-certificate family** from 68; it does not beat the 32-riffle family or 17 direct riffles automatically. Compare calibrated separate costs and state distinct physical operations. Use the existing exact Python regression from 2026-11-29-followup for min counts. If reporting a new four-parameter optimum, enumerate a stated finite domain with compact numeric arithmetic, not all possible physical schedules. The existing L4 verified weighted fold can be parameterized by a generic candidate type if desired; no need to rebuild pair-fold induction. Use the already-proved biased pullback extension to add physical sensitivity; explicitly distinguish single a-ary IID labels from repeated biased binary shuffles (the latter requires a biased composition law). Keep previous rank-oriented experiments labelled separately.

## 5. Guard against another repetition stall

The previous `sum_div` problem is solved, so do not reopen it. General lesson: when a rewrite pattern doesn't match, choose a new syntactic intermediate via a tiny `calc`, or rewrite the other side. The working solution at `PrefixExpectation.lean:365` used `simp_rw [Finset.sum_div]` (forward direction) then `Finset.sum_congr rfl; intro ell _; ring`. This avoids all associative matching. When a goal is a product of finite sums, use named pointwise equalities and `Finset.sum_congr`, not repeated blind `rw`. For an equivalence equation, isolate the composition lemma with local names rather than unfold ranks or permutations. If a proof appears to repeat a token/diagnostic, the immediate next action is a tool call inspecting the goal or writing a scratch lemma followed by targeted compilation. After two failed equivalent rewrites, change direction or representation. Preserve concrete diagnostics. Do not let a model repetition stall be classified as a mathematical obstruction or a reason to complete the goal.

## 6. Follow-on work: close G8 and reuse the same abstractions for G5–G7

### 6.1 G8 commuting square — a small exact theorem, not new mixing theory

**Correction to the previous guide §6.4:** `MixingBound.positionSwapKernel` and `UniformExchange.swapKernel` both sample the whole ordered pair type `Fin N × Fin N` uniformly, *including diagonal no-ops*, not uniformly distinct pairs. The coefficient `1-4/N^2` belongs to this kernel. Do not change the noise to distinct pairs. At N=2, one step of the implemented chain has diagonal self-loop probability 1/2 for a two-different-pile arrangement, whereas the distinct-only chain swaps with probability 1. The distinction is not cosmetic.

The source already has the exact conjugacy lemma `MultiExchange.conjugate_transposition`:

```
d (cardTransposition a b (d.symm x)) = cardTransposition (d a) (d b) x.
```

Therefore for **every** d,a,b, including a=b, `obsAlloc P hP ((transposition a b).trans d) = swapPiles (obsAlloc P hP d) (d a) (d b)`. Proof: `Subtype.ext; funext x`; unfold only the `.val` forms of `obsAlloc` and `swapPiles`; `swapOwner_eq_cardTransposition`. The inverse of the transposition is itself by `cardTransposition_involution` and `transposition_apply` (use `Equiv.apply_eq_iff_eq` or injectivity to prove `transposition_symm_apply`). Then reduce both sides to `pileOwner P hP` applied to positions:

```
cardTransposition a b (d.symm x)
 = d.symm (cardTransposition (d a) (d b) x)
```

This is `congrArg d.symm (conjugate_transposition d a b x)` with `Equiv.symm_apply_apply`. No cases beyond the already proved conjugacy. Build this pointwise lemma before the row proof.

For a row, `positionSwapKernel_eq` + `map_map` give the uniform pair map through that equality. Now use `Equiv.prodCongr d d : (Fin N × Fin N) ≃ ...` and `GSR.map_bijective_uniformDist` to replace `(d a,d b)` by an independent uniform card pair. `swapKernel` is already exactly the resulting law. Export `(positionSwapKernel hN d).map obs = swapKernel hN (obs d)`. Set `Nonempty (Fin N × Fin N)` as in `positionSwapKernel_eq`. The square should be less than a page of Lean after existing definitions; if elaboration struggles, abstract `obs`, `d` and the two maps and prove map equality generically by `funext` + `map_map`.

Then form `FiniteKernel.comp (positionSwapKernel hN) (deterministic obs) = comp (deterministic obs) (swapKernel hN)` by `funext d`, `GSR.apply_deterministic`, `FiniteKernel.apply_pointMass`. Use **existing** `GenericQuotient.run_observation` (see `HistogramKernel.histObserve_run` for the exact invocation) with the new square to derive the all-t allocation observation identity. For arbitrary initial allocation μ, lift to deck distribution ν using `FiberDisintegration.fiberLaw obs obs_surj`; exact observation of ν is μ (use `FiberDisintegration.fiberLaw_recovers` and the existing composition/application identity). Alternatively choose a representative per allocation by `obsAlloc_surj`, take `μ.map rep`, use `map_map` and `map_id`; no independence assumptions. Apply `Dist.tv_map_contraction` to `positionSwapKernel_tv_run_uniform_le_min hN t ν` and rewrite the target via `uniformDeck_pushforward_eq_uniformAlloc_isPartition`. This gives the actual quantitative bound for `swapKernel` from **all allocation laws**. Next `histObserve_run` gives the histogram chain's bound by another contraction, using `histStationary` as the observed uniform allocation law. For arbitrary histogram laws use `GenericQuotient.representative` and `observe_representative` in exactly the same way. No spectral analysis, no new Markov chain counting. N=1 already included by hN; for N=0 either scope the random pair operation to positive N as in the existing kernel or define explicit identity/no-op with its own statement; never invent a nonempty Fin 0 pair distribution.

The new exact checker tests these identities for all ordered pairs, including diagonal, all starts on N≤5, and arbitrary three-pile owner functions including empty piles. This is an independent high-confidence test of the intended row identity.

### 6.2 G5 physical equal-subset exchange: avoid another fiber-count detour

For a fixed legal pair i≠j and k≤both sizes, pick *position* subsets U⊆P i,V⊆P j of size k independently uniformly (`Finset.powersetCard` subtype). Give each a deterministic ordering (use `Finset.sort` or the existing canonical-order lemmas in `LiteralSwapKernel`), pair their kth entries, and apply disjoint swaps, or use the unique permutation that exchanges the chosen blocks with a chosen bijection and fixes all other positions. Important: any bijection U≃V produces the same allocation outcome, though not necessarily the same ordered-deck law. The action on card memberships sends d[U] to j and d[V] to i, all others unchanged. Show `(U,V) ↦ (U.image d,V.image d)` is an equivalence between legal position-subset pairs and legal card-subset pairs (`Finset.map` with an embedding and inverse d.symm, preserving cardinalities). Transport independent uniform noise along this equivalence by `GSR.map_bijective_uniformDist`. Result is exactly `fixedPairKernel` for the observed allocation (inspect `FixedPairExchange`'s subset-pair carrier and existing `fixedPairKernel_eq_uniformOverRange`); no histogram count reconstruction. Compose with existing `fixedPairHist_comp_square` and `fixedPairQuotient_uniform_fiber_lift`. Handle k=0 via empty pair, empty piles only permit k=0. If a chosen bijection is noncomputable, state it as such and distinguish a separate executable ordering routine if required. For histogram reachability use old closure guide §5.4: allocate each color independently using `blockCap` and the equivalence of the color subtype with `Fin count`; glue the owner function and prove prescribed row/column sums. `HistogramCounts.histogram_fiber_card` and `.histogram_stationary_mass` already establish counts on reachable carriers. Do not reopen ProfileCount/A1.2 to prove this structural surjectivity.

### 6.3 G6/G7: use the fixed carrier, not dependent probability carriers

Once §3.1 is landed, G6 needs a local noise family conjugated from `Perm (Fin ((P i).card))` onto `Perm ↥(P i)`. For a single action at i, embed one sampled permutation and identities elsewhere using `glueBlocks`. With an empty or singleton pile use identity noise; legal zero-riffle is `compPow ... 0`. All rows preserve obs by `glueBlocks_preservesEveryPile` and `obsAlloc_eq_iff`. The general uniform reset theorem already establishes the comparison target. For finite lists use generic `compList_append`, `compPow` and the existing perturbation telescope; do not demand a new product TV exact formula for arbitrary numbers of piles unless the original gate specifically requires it. A sum of valid local TV errors suffices for a generic terminal bound. Reuse `costed_terminalTV_le` and `stationary_permutationActionKernel`, not a new cost framework.

For G7 read closure guide §5.3 (worked fixed Deck N / changing layout proof). A useful elaboration trick is to represent the new-to-old slot map using the **tagged position type** `Σ i : Fin p, Fin (cap i)`, where cap is external layout metadata. To transfer t slots from source s to destination j, split the old source local index into a moved prefix `Fin t` and retained suffix `Fin (cap s-t)`; split the new destination index into its old prefix and moved suffix. For retained source local index u map to old t+u; for new destination v below old size map to old v; for suffix index map to old source v-oldsize; other piles unchanged. The inverse is the complementary old-to-new split. Prove both directions by tags and `Fin.ext; omega` or compose explicit sum equivalences instead of casts. Transport the resulting layout-to-layout equivalence through `blockCap`/position equivalences to one `Deck N` pullback. This is the same permutation as concatenating old slot blocks, but avoids list `get` and `Nodup` proof terms. Keep layout changes in a validated action list outside the stochastic carrier; the fixed Deck N kernels compose normally. Conditional uniform tuple law is not an unconditional allocation-level commuting square; retain the required fiber-uniform input assumption. The twelve-card heterogeneous example in the previous checker is still the concrete integration target. Do not abandon G7 if one dependent representation fails.

## 7. Finish and audit

The archived handoff/acceptance matrix is behind HEAD, with a huge historical list of L5 helpers and an old next-pick. After the capstone, update it to a small set of theorem-level deliverables (physical marginal identities, fixed-k observed bound, real random-cut projected law, post-reset TV inequality, costed concrete schedule, biased sensitivity). Include exact statements, source and target laws, build command/HEAD and transitive axioms; old detail remains in Git. The new file is a supplement, not a competing acceptance contract. Continue the existing L0–L6 goal and complete all nondeferred G0–G8 rows before final audit. No newly parked work, no conflation of passing regressions and semantic completion. If blocked, report the smallest remaining lemma and its actual compiler diagnostic and use independent tasks until it can be resumed.
