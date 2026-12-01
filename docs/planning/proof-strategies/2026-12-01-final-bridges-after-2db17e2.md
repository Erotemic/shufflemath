# Final distribution bridges and general finite-deck closure

Reviewed baseline: `2db17e2e396268657115572e1f3c220c9afe9dbd` (2026-12-01).
Existing operator-confirmed goal: `20261128183707-6129jh`. This is a proof-assistance document, **not a goal tweak**, not authority to park a core gate, and not a report of compiled new Lean theorems. Reconcile with live HEAD, skip anything already landed, and update the existing acceptance matrix. The standing autonomous-execution policy remains authoritative. The examples and code below are proposed proof skeletons; adapt imports, namespaces, and implicit arguments using the pinned toolchain. No new `sorry`, axioms, or broad heartbeat changes.

## 0. Stop redoing L5 mathematics: the exact remaining dependency graph

`79df923` landed `twoPile_cutAlloc_tv_le_union_wK_biased` for **every deterministic start deck**. It is a genuine TV bound on allocations, not a proxy subset pair. `abd6e3e` landed all the joint-source pullback marginals in `TieRankEquiv.lean`. `070e93c` landed `randomBlockCutKernel` and `apply_randomBlockCutKernel_map_obs`; `c1d2bfc` landed `sourceIdealResetKernel_eq_localPermutationActionKernel` and fiber-lift identities; `3c840f7` landed the physical schedule, exact cost, and last triangle in `RandomCutSchedule.lean`.

The remaining premise `hPre` of `randomCutSchedule_tv_lt_one_thousandth` is the only missing mathematical leg of that theorem. Do not re-prove prefix ranks, expected block cardinal, tie-rank uniformity, boundary mismatch, the point-mass counterexample, the finite post-stage TV bound, or the scalar 99-card inequality. Do not use `twoPile_destAlloc_tv_le_perPile_rankLaw` with a false full-rank bound. The rejected rank-law conjecture is not a contract requirement. The latest bound uses inverse ranks and the actual cut, not `twoPileDeck` in the rank-oriented toy experiment.

Implement these five small deliverables, in order:

1. Pair-source map composition and actual/ideal per-pile marginal rewrites.
2. Identify the ideal embedded pair law with the existing conditional deck fiber (use `fiberOrbit_equiv`, not a new cardinality proof).
3. Identify the two allocation-valued mixture laws: actual pre-shuffle + sampled cut; ideal `twoPilePrecutMixture`. Prove the ideal mixture equals the allocation marginal of global uniform. This gives a **generic physical allocation TV theorem** at all positive pile sizes and common fair alphabet; use the same bridge for arbitrary IID biased labels.
4. Forget allocation to the Commander left-card membership using a single deterministic map. Contraction suffices; no need to build a new bijection between the two carrier types.
5. Apply the existing last triangle, remove `hPre` from the public headline, and export the exact cost+TV result for arbitrary nonnegative declared costs. Then update L5 and proceed through G5-G8.

The exact `n=99` target is `33*c_left + c_cut + 33*c_right`, with **66 local binary riffles plus one sampled cut**. The cut size is independent of the deck, with `twoPileWK`. The 32-local-riffle/three-exchange protocol is a different family; do not claim that 66 beats 32 by riffle count. The improvement is 68 -> 66 in the one-random-cut sufficient-certificate family. No new optimization proof is needed to establish this witness.

## 1. Distribution transport without opening a single finite sum

Suggested module `FiniteDeck/RandomCutBridge.lean`, importing `TwoPileComposition`, `TieRankEquiv`, `RandomCutMixture`, `FiberResetKernel`, `Gate6Corrected`, and `GSRSegHeadline` (inspect dependency directions; put final 99-card specialization in `RandomCutSchedule` or a leaf that imports it). Use generic `N m a` for all distribution equalities before specializing; do not run `simp [*]` on a concrete 99-card `Dist`. Existing `roundEmbedMap N m hm p = embed_m N m hm p.1 p.2` is definitional. `Equiv.trans f g` means apply f THEN g. Decks map new position -> card. All pullbacks below use `rankEquiv ... .symm`.

### 1.1 A generic helper that matches the types exactly

`Finite.lean:516` already has `distProduct_map_comp`. Add only its following derived composition helper if useful; no probability proof is needed:

```lean
-- In namespace Shufflemath; the generic assumptions match distProduct_map_comp.
theorem map_product_then {A B C D E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (J : Dist A) (K : Dist B) (f : A → C) (g : B → D)
    (h : C × D → E) :
    (distProduct J K).map (fun z => h (f z.1, g z.2)) =
      (distProduct (J.map f) (K.map g)).map h := by
  calc
    _ = ((distProduct J K).map (fun z => (f z.1, g z.2))).map h :=
      (Convexity.StdSimplex.map_map _ _ _).symm
    _ = _ := congrArg (fun μ : Dist (C × D) => μ.map h)
      (distProduct_map_comp J K f g)
```

If the `map_map` orientation or argument order is unclear, `#check Convexity.StdSimplex.map_map` in an isolated scratch module. The calculation is just `(map h) ∘ (map pair) = map (h ∘ pair)`. If lambda definitional equality is expensive, state the intermediate equality separately, with `funext` and `rfl` on the function argument. Apply the theorem as an opaque term, don't unfold `Dist.map`, `distProduct`, `Finsupp`, or `Fintype.univ`.

### 1.2 Name the maps once, keep proof terms out of rewriting

Use local notation or helpers (the following aliases are mathematical/Lean skeletons, not mandatory new APIs):

```lean
let P := twoPilePartition N m
let hP := twoPilePartition_isPartition N m hm
let obs := obsAlloc P hP
let cutObs := fun (kk : TwoPileK N m)
    (u : Equiv.Perm (Fin m) × Equiv.Perm (Fin (N-m))) =>
  obs ((twoPileCut N m hm kk).trans ((roundEmbedMap N m hm u).trans d))
```

Let `JL, JR` be the two `jointBiasedSource`s, and `J := distProduct JL JR`. This is definitionally `twoPilePrefixSource` (see `PrefixExpectation.lean:576`). For each `kk`, set `hk0 : kk.val ≤ m` and `hk1 : kk.val ≤ N-m` with `kk.isLt`, `min_le_left`, `min_le_right`, `omega`. These proofs are irrelevant; do not prove they are equal by computation. The deterministic identities are exactly:

```lean
plainCutAllocMap d hLpos hRpos hm kk.val hk0 hk1 z =
  cutObs kk ((rankEquiv m a hLpos z.1.1).symm,
             (rankEquiv (N-m) a hRpos z.2.1).symm)

tieCutAllocMap d hLpos hRpos hm kk.val hk0 hk1 z =
  cutObs kk ((tieRank m a hLpos z.1.1 z.1.2).symm,
             (tieRank (N-m) a hRpos z.2.1 z.2.2).symm)
```

Both are `rfl` after unfolding just the named maps, `roundEmbedMap`, `twoPileCut`. The previous proof of `twoPile_alloc_eq_of_prefix_eq` is not needed again. **Do not** use the older `destAllocMap` (rank-oriented). The `tieCutAllocMap` docstring calls it physical, but in the coupling it is the randomized-tie **reference**, not the actual finite stable sort.

Prove separate fixed-kk identities first; later obtain a function equality by `funext kk` and rewrite the outer mixture with `congrArg (FiniteKernel.apply w)`. For `J.map plainCutAllocMap`, apply `map_product_then` with `f`/`g` the inverse plain ranks. Then use `jointBiasedSource_map_rankEquiv_symm` for each marginal. For `J.map tieCutAllocMap`, use `jointBiasedSource_map_tieRank_symm`, for arbitrary `p` (no fairness necessary). The outputs are:

```
actual biased: (distProduct (biasedRankLaw pL ... |>.map symm)
                            (biasedRankLaw pR ... |>.map symm)).map (cutObs kk)
reference:    (distProduct (uniformDist (Perm (Fin m)))
                            (uniformDist (Perm (Fin (N-m))))).map (cutObs kk)
```

For the uniform specialization choose `pL = pR = fun _ : Fin a => (a : Rat)⁻¹`, `ha : 0 < a`, `hp := fairNonneg ha`, `hs := fairTotal ha` (in `ProjectedBound.lean:119,123`). If Lean cannot unify proof terms, write the exact specialized marginal as a `have` and close it by `simpa only [...] using jointBiasedSource_uniform_map_rankEquiv_symm m a ha hLpos`. Proof irrelevance takes care of the nonnegativity and total proofs. If using `1 / a`, use `one_div` once. The actual product is then `distProduct (BinaryStableSort.pullLaw m a ha hLpos) (BinaryStableSort.pullLaw (N-m) a ha hRpos)`. Do not use `native_decide` to compare these laws.

Useful success criterion for this batch: a generic fixed-kk `map_plainCutAlloc_eq_map_pullPair` and `map_tieCutAlloc_eq_map_uniformPair`, with no `hPre` and no Commander names. `lake build Shufflemath.FiniteDeck.RandomCutBridge` (or its actual name).

## 2. Identify the ideal pair law using a pre-existing orbit equivalence

This is the one potentially nontrivial interface in the remaining L5 work. **Use `FiniteDeck.fiberOrbit_equiv` (at the end of `WithinPileOrbit.lean`)**, rather than prove a uniform distribution on `Deck N` by expanding the permutation Fintype. This also avoids constructing the equivalence between all dependent local-permutation families and the concrete two-pile pair. The general reset theorem in `FiberResetKernel` remains useful for G6.

### 2.1 The two-pile allocation fiber is the left-card fiber

Prove `twoPilePartition N m 0 = leftPositions N m hm` by `Finset.ext`; `twoPilePartition_mem_zero` rewrites the left predicate to `x.val < m`. For the right predicate use the existing `memLeftPositions_val` in `WithinPileOrbit.lean:365`, so `ext x; rw [twoPilePartition_mem_zero, memLeftPositions_val]` is the intended short proof. This is symbolic even at N=0 or m=0.

Then:

```lean
have hleft (e : Deck N) :
    pileCard (obsAlloc P hP e) (0 : Fin 2) = leftCards N m hm e := by
  rw [obsAlloc_pileCard, hPzero]
  rfl -- or simp only [leftCards]
```

Two allocations over `Fin 2` are equal if their pile-0 card sets are equal. Prove once, generic capacities `n`:

```lean
theorem alloc2_eq_of_zero_eq {N : Nat} {n : Fin 2 → Nat}
    (A B : Allocation N 2 n)
    (h : pileCard A 0 = pileCard B 0) : A = B := by
  apply Subtype.ext
  funext x
  have hx : (A.val x = 0) ↔ (B.val x = 0) := by
    -- Turn each side into membership in pileCard and rewrite h.
    have hmem : x ∈ pileCard A 0 ↔ x ∈ pileCard B 0 := by rw [h]
    simpa only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  -- use fin_cases on the two values, not on cards, or Fin.ext + omega.
  have ha : (A.val x).val < 2 := (A.val x).isLt
  have hb : (B.val x).val < 2 := (B.val x).isLt
  -- `by_cases hA : A.val x = 0`; hx.mp in yes branch;
  -- in no branch hx.mpr excludes B=0; both values are 1 (Fin.ext; omega).
  by_cases hA : A.val x = 0
  · exact hA.trans (hx.mp hA).symm
  · have hB : B.val x ≠ 0 := fun hB => hA (hx.mpr hB)
    have ha0 : (A.val x).val ≠ 0 := fun h0 => hA (Fin.ext h0)
    have hb0 : (B.val x).val ≠ 0 := fun h0 => hB (Fin.ext h0)
    exact Fin.ext (by omega)
```

If the `Fin.ext` numeral elaboration fails, use `show (A.val x).val = (0 : Fin 2).val` explicitly. The point is to reduce to a 2-valued owner, not to enumerate owner functions.

Get `hiff (e : Deck N) : leftCards N m hm e = leftCards N m hm d ↔ obs e = obs d` with `hleft` and `alloc2_eq_of_zero_eq`; reverse by `congrArg (fun A => pileCard A 0)`. Construct an equivalence `E'` between the two subtypes by changing only the proof field:

```lean
let E' : {e : Deck N // leftCards N m hm e = leftCards N m hm d} ≃
         {e : Deck N // obs e = obs d} :=
  { toFun := fun e => ⟨e.val, (hiff e.val).mp e.property⟩
    invFun := fun e => ⟨e.val, (hiff e.val).mpr e.property⟩
    left_inv := fun e => Subtype.ext rfl
    right_inv := fun e => Subtype.ext rfl }
let E := (fiberOrbit_equiv N m hm d).trans E'
```

The important evaluation lemma `∀ u, (E u).val = (roundEmbedMap N m hm u).trans d` is `rfl` after exposing `fiberOrbit_equiv`, `fiberMap`, `act_d`, `roundEmbedMap`. If `rfl` is slow, prove a separate evaluation lemma at generic `N` with `change` / `simp only [Equiv.trans_apply, Equiv.coe_ofBijective, ...]`. Do not ask Lean to reduce `E` at concrete 99.

### 2.2 Uniform map then forget the proof

Set `U_pair := distProduct (GSR.uniformDist (Equiv.Perm (Fin m))) (GSR.uniformDist (Equiv.Perm (Fin (N-m))))`. Show

```
U_pair.map (fun u => (roundEmbedMap N m hm u).trans d) =
  sourceIdealResetKernel P hP d.
```

Rewrite the product law with `distProduct_uniform_is_uniformProd` (`GSRSegHeadline.lean:68`); or `Optimizer.distProduct_uniformDist_eq_uniformDist`. Provide `Nonempty` for the fiber with `⟨⟨d,rfl⟩⟩`. The exact calculation is the one already compiled in `FiberResetKernel.lean:120-151`:

```
(U_pair as uniform law on pairs).map (fun u => (E u).val)
 = ((uniformDist Pair).map E).map Subtype.val    -- map_map, backwards
 = (uniformDist Fiber).map Subtype.val          -- GSR.map_bijective_uniformDist E
 = FiberDisintegration.fiberLaw obs (obsAlloc_surj P hP) (obs d)
                                                -- uniformFiberMapEqFiberLaw
 = sourceIdealResetKernel P hP d                -- rfl
```

This works for empty piles too, since `Equiv.Perm (Fin 0)` is inhabited by identity. No labels are required for the ideal reset. The general arbitrary-partition fiberFamily theorem is an alternate solution, but requires a pair-to-family conjugation bridge; prefer the existing two-pile orbit for this L5 bottleneck.

**Fallback concrete 99 only:** use `Shufflemath.paK_rho99Ideal_eq_localLift` and the fact that the Commander membership fiber and `obsAlloc` fiber have the same underlying decks (`hiff` plus the Commander left-card bridge in §4). Convert the two uniform conditional laws via subtype equality or `fiberLaw_mass`. This is a valid small fallback, but preserve the generic allocation-level theorem if possible. Do not repeat K1Wall counting.

## 3. The allocation mixture, exact uniform reference, and quantitative theorem

### 3.1 The two law identities

Let `F := rhoRoundFiniteCorrectedU N m hm hLpos hRpos a ha a ha`, `U := rhoRoundIdeal N m hm hLpos hRpos a ha`, `C := randomBlockCutKernel N m hm`, `O := obsAlloc P hP` and `W := twoPileWK N m hm`. `permutationActionKernel_eq_map` already says action row `Frow = F.map (fun q => q.trans d)`. Define generic observed actual and reference distributions with actual kernels, not with the coupling sources:

```
actual := (FiniteKernel.apply (permutationActionKernel F d) C).map O
ideal  := (FiniteKernel.apply (sourceIdealResetKernel P hP d) C).map O
```

`apply_randomBlockCutKernel_map_obs` from `RandomCutMixture` expresses each as `FiniteKernel.apply W (fun kk => preRow.map (fun e => O ((twoPileCut N m hm kk).trans e)))`. Its target type is already the correct Allocation carrier. For actual, rewrite the pre-row as `F.map ...`, unfold just `rhoRoundFiniteCorrectedU`, combine the two maps twice by `Convexity.StdSimplex.map_map`, and observe the fixed-kk RHS is exactly `(distProduct pullL pullR).map (cutObs kk)`. Reuse §1.2, then `funext kk` and `congrArg` to identify the entire mixture. For ideal, use §2 to rewrite the product-uniform row; the same `map_map` identity applies. `precutDestAllocLaw` is **definitionally** the conditional fiber row mapped by cut and obs (`Redistribution.lean:355`). The resulting ideal mixture is `twoPilePrecutMixture N m hm d` (`:3253`). No new Fubini or hypergeometric combinatorics is needed.

A useful alternative if your local `let` definitions make rewriting slow: prove a generic helper `observed_cut_of_embedded_pair` for a completely abstract `V : Dist (Perm(Fin m) × Perm(Fin(N-m)))`:

```
((apply (permutationActionKernel (V.map (roundEmbedMap N m hm)) d) C).map O)
 = apply W (fun kk => V.map (cutObs kk)).
```

Proof `rw [apply_randomBlockCutKernel_map_obs]`; congruence of rows; `rw [permutationActionKernel_eq_map]`; `simp only [Convexity.StdSimplex.map_map]`; `rfl`. Keeping `V` opaque avoids the expensive fair/biased source definitions. Use this helper twice.

### 3.2 Uniformity needs no new choose-factorial identity

`twoPile_randomCut_mixture_mass N m hm d A` gives constant mass `1 / choose(N,m)` for **every** allocation A. `uniformDeck_pushforward_eq_uniformAlloc_isPartition P hP` gives uniform distribution on exactly that carrier. Prove a general lemma that any constant-mass law on a nonempty finite type equals its uniform law. This avoids a new `choose` factorial arithmetic bridge, casts, and the 99-card cardinality reduction. Suggested Lean skeleton:

```lean
theorem dist_eq_uniform_of_constant_mass {X : Type*}
    [Fintype X] [DecidableEq X] [Nonempty X]
    (μ : Dist X) (c : Rat) (hc : ∀ x, μ.mass x = c) :
    μ = GSR.uniformDist X := by
  have hs := Dist.sum_mass μ
  have hsum : (Fintype.card X : Rat) * c = 1 := by
    calc
      _ = ∑ _x : X, c := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x : X, μ.mass x := by simp_rw [hc]
      _ = 1 := hs
  have hcard : (Fintype.card X : Rat) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card X ≠ 0)
  have hc' : c = (Fintype.card X : Rat)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hcard).2 (by simpa [mul_comm] using hsum)
  ext x
  change μ.mass x = (GSR.uniformDist X).mass x
  rw [hc, hc', GSR.mass_uniformDist]
```

Supply `letI := Allocation.nonemptyOfPartition P hP` at the specialization. If `Dist.ext` picks `weights` rather than `mass`, `change Dist.mass ... = ...` (as in `AllocationProjection.lean`). `uniformAlloc` is the same uniform law after unfolding the named definition (proof irrelevance handles its inhabitation witness). This yields the desired equality to `(GSR.uniformDist (Deck N)).map O`. The constant mass alone plus normalization suffices. No need to compute `card Allocation 99 ...` by decision.

### 3.3 Apply the existing bound in the correct direction

Instantiate `twoPile_cutAlloc_tv_le_union_wK_biased` with fair `pL,pR`, common `a`, `pmaxL=pmaxR=(a:Rat)⁻¹`, `hpmaxL=fun _ => le_rfl`, similarly right. **Its LHS is tie/ideal first, plain/actual second.** Either use `Dist.tv_comm` on the target once or `calc ... = ...` before the rewrite. Use §3.1 law identities as separately named equalities and §3.2 uniform identity. End with

```
TV(actual, (uniformDist (Deck N)).map O)
  ≤ (m:Rat) * (a:Rat)⁻¹ / 4 + ((N-m:Nat):Rat) * (a:Rat)⁻¹ / 4.
```

Normalize scalar separately: `have hsize : (m : Rat) + ((N-m : Nat) : Rat) = (N : Rat) := by exact_mod_cast (Nat.add_sub_of_le hm)`; then `rw [← ...]` or `ring` on an intermediate sum; `field_simp` only on the scalar with `ha`. Do not try `ring` on a giant TV term. The theorem may state the sum form, which avoids this entire cast step. For `N=99,m=50,a=2^16` use `norm_num` only on the right side (e.g. a separate `have hbudget : ... = ... := by norm_num`).

The common-alphabet restriction of `TwoPileComposition` is enough for the required 66-riffle witness. Finish it before generalizing the actual allocation-valued lemma to different aL/aR. For that generalization only binder types change; the deterministic agreement takes permutations, not labels, and `tv_maps_le_marginal_mismatch_sum_gen` already supports two types. Reuse the existing `twoPile_prefixTV_le_union` with unequal alphabets for guidance. Do not let this extension block the concrete witness.

## 4. The Commander bridge should be a contraction, not a new equivalence

`RandomCutSchedule.lean` measures `CommanderMembershipKernels.membership`, while the previous theorem measures `Allocation 99 2 ...`. Define a one-way deterministic forgetful function at the actual capacity:

```lean
let P := twoPilePartition 99 50
let hP := twoPilePartition_isPartition 99 50 hm
let O := obsAlloc P hP
let forget : Allocation 99 2 (fun i => (P i).card) →
    CommanderMembershipKernels.Membership :=
  fun A => ⟨pileCard A 0, by
    rw [pileCard_card]
    exact ...⟩ -- use twoPilePartition_card 99 50 hm 0; simp only
```

Check namespace of `Membership` (as used by CommanderMembershipKernels); it is the subtype of 50-element `Finset (Fin 99)`. If it is not namespace-qualified at your import site, use the exact declared name found with `#check`. Show `∀ d, forget (O d) = CommanderMembershipKernels.membership d` by `Subtype.ext`; use `obsAlloc_pileCard`, the pile-0 position equality from §2.1, and the concrete `CommanderPermutation.leftCards` definition (image of `leftPosition` on `Fin 50`). The generic `FiniteDeck.leftPosition` uses `Fin.castLE hm`; the Commander one constructs `⟨i.val, ...⟩`. Their values are identical, by `Fin.ext rfl`. Prove an image equality by `Finset.ext` + `Finset.mem_image` and explicit `Fin 50` witnesses if `rfl` doesn't close. This is not a theorem about all deck permutations; don't use `decide` on the membership function equality.

Now apply exactly:

```lean
have hc := Dist.tv_map_contraction (μ.map O) (Udeck.map O) forget
-- hc : TV((μ.map O).map forget, (Udeck.map O).map forget) ≤ ...
-- replace maps via map_map then the explicit function equality `funext ...`.
```

`FiberDisintegration.marginalLaw membership = Udeck.map membership` is another generic existing formula (not a new enumeration). Prove a lemma `uniformDeck_map_eq_marginalLaw` by `ext x; change Dist.mass ... = ...; rw [ReversibleQuotient.uniformPushforward_mass, FiberDisintegration.marginalLaw_mass]`. Instantiate it with `Deck 99`; apply as an opaque theorem. Do not prove that forget is injective or build a bijection of Commander/generic allocations merely to use `tv_bijective_invariance`; contraction is the needed direction.

For μ = `preCutLaw d hm hLpos hRpos`, unfold **only** `preCutLaw`, `randomCutPreShell`, then `rw [FiniteKernel.apply_pointMass, RiffleSchedule.leftRightsComposite_eq_correctedU]`. This identifies its pre-row with §3.3 at `a=2^16` (both proof terms for `0 < 2^16` irrelevant). If necessary use a separate equality `hpreLaw : preCutLaw ... = ...` and transport it with `congrArg (fun μ => μ.map O)`. The resulting named theorem must be:

```lean
theorem randomCutSchedule_preCut_membership_bound
    (d : Deck 99) (hm : 50 ≤ 99) (hLpos : 0 < 50) (hRpos : 0 < 99 - 50) :
    Dist.tv ((preCutLaw d hm hLpos hRpos).map CommanderMembershipKernels.membership)
      (FiberDisintegration.marginalLaw CommanderMembershipKernels.membership) ≤
      99 / (4 * (2 ^ 16 : Rat)) := by
  -- §3.3, `tv_map_contraction`, and the two map identities above.
  ...
```

Only after this compiles, add an unconditional wrapper around the existing `randomCutSchedule_tv_lt_one_thousandth` (or rename the current conditional theorem `_of_pre_bound`). Do not discard the conditional decomposition; it is useful. Export the real costed theorem for arbitrary declared nonnegative costs, not merely the zero-cost specialization:

```
protocolCost (randomCutSchedule cL cR cC ...) = 33*cL + cC + 33*cR
∧ TV(apply (pointMass d) (kernelOfCosted (randomCutSchedule cL cR cC ...)), Udeck) < 1/1000.
```

For the second conjunct, use `kernelOfCosted_randomCutSchedule` at both the supplied costs and zeros: RHS identical, so rewrite the TV goal to the zero-cost theorem without redoing the triangle. First conjunct `randomCutSchedule_cost`. The actual schedule must contain the finite pre/post kernels and random cut only, not an ideal reset.

## 5. L5 bias and optimizer reporting: no detour into new global optimization

The projection theorem is valid for arbitrary IID labels `pL,pR`, even with zeros, as already proved in the allocation-valued form. Export an actual biased pre-kernel from inverse rank laws mapped by `roundEmbedMap`, using §1.2 without specializing `p`. State its observed-cut comparison to global uniform with `(m*pmaxL + (N-m)*pmaxR)/4` and cap at one if desired. Compare finite fair post-shuffle as in the 99-card triangle, or bound a biased post-stage with the separate full-order collision bound when needed. Do not call IID biased rank-law (not inverse) experiments physical projected TV. The original sensitivity numbers may be retained with their precise orientation; add actual pullback/cut observations as independent exact computations. A deterministic point mass gives a valid, sometimes vacuous, pmax bound; the certificate need not be useful for arbitrary biases.

Use the existing exact report machinery. Add an explicit certified one-cut row and theorem citation, and cost comparisons to the other two families. For nonnegative declared costs:

* 3 exchanges + 16+16: `3*c_exchange + 16*c_left + 16*c_right`.
* 1 random-size cut + 33+33: `c_cut + 33*c_left + 33*c_right`.
* 17 direct full-deck riffles: `17*c_full`.

The one-cut candidate is cheaper than the three-exchange candidate precisely if `c_cut + 17*(c_left+c_right) < 3*c_exchange`. The distinction between exchange/cut/full-riffle cost is important. Reconcile the existing bounded-family report and Pareto fold, and label scalar budgets as sufficient upper bounds, not actual TV. If reporting a cross-family frontier, specify finite enumeration domains and criterion; do not claim global optimum. Compare the 68-riffle full-order pre-bound against the 66-riffle projected pre-bound at the same one-cut cost model. Use `Optimizer.projectedPreError_simple_scalar_99_50_49` for the simple bound rather than substituting a sharper cut-weighted Python number into Lean's certified bound.

## 6. G8 mixing projection: do this independently if §1–4 hits an elaboration wall

This is a short, genuine arbitrary-deck closure result, not auxiliary research. The current source has the exact ingredients and the proof should not depend on L5. Implement a leaf module `MixingProjection.lean` importing `MixingBound`, `AllocationProjection`, `HistogramKernel`, and `FiberDisintegration`. No need for new couplings or spectral estimates.

### 6.1 Prove a pointwise commuting square using conjugation

Let `P : Fin p → Finset (Fin N)` partition positions, `hP : IsPartition P`, `O := obsAlloc P hP`. Write `τ_ab := transposition a b`. All pair samples are ordered, with replacement, so `a=b` is a no-op. The exact pointwise identity is

```
O ((transposition a b).trans d) = swapPiles (O d) (d a) (d b).
```

The card-owner function on the left at x is `pileOwner P hP (τ_ab.symm (d.symm x))`. On the right, `swapOwner_eq_cardTransposition` gives `pileOwner P hP (d.symm (cardTransposition (d a) (d b) x))`. Establish the equality of these inner positions using existing `conjugate_transposition d a b x` and injectivity of `d`:

```lean
have hconj := conjugate_transposition d a b x
-- hconj : d (cardTransposition a b (d.symm x)) =
--         cardTransposition (d a) (d b) x
have hpos := congrArg d.symm hconj
rw [Equiv.symm_apply_apply] at hpos
-- hpos is exactly the needed position identity.
```

Prove `((transposition a b).symm : Deck N) = transposition a b` once by `Equiv.ext` and `cardTransposition_involution` (or use the inverse law via `Equiv.apply_eq_iff_eq_symm_apply`). In particular, no distinctness requirement. `apply Subtype.ext; funext x; change ...`; rewrite `Equiv.symm_trans_apply`, the involution, `transposition_apply`, and `swapOwner_eq_cardTransposition` after exposing only `swapPiles`. Finally `rw [hpos]`. Do not try `simp [obsAlloc, swapPiles]` over `pAlloc` proof fields. Keep `hP` explicit.

### 6.2 Transport the uniform pair and obtain the row and run identities

Use `positionSwapKernel_eq hN d` and `Shufflemath.FiniteDeck.swapKernel` (or `swapKernel_kernel`). The pair noise law is `GSR.uniformDist (Fin N × Fin N)` on both sides. Provide `Nonempty` using `⟨(⟨0,hN⟩,⟨0,hN⟩)⟩`. Applying `O` to the position-swap row pushes the pair noise through `fun ab => swapPiles (O d) (d ab.1) (d ab.2)`. Set `E := Equiv.prodCongr d d`; push the uniform pair through `E`, use `GSR.map_bijective_uniformDist E` and `map_map` in the reverse direction. This gives exactly

```
(positionSwapKernel hN d).map O = swapKernel hN (O d).
```

This proof works for any initial deck without conditioned shuffle assumptions. Now obtain the commuting kernel square by `funext d; change apply ... = apply (pointMass ...) ...; rw [GSR.apply_deterministic, FiniteKernel.apply_pointMass]; exact row_eq`. In `HistogramKernel.lean:96,123`, `GenericQuotient.apply_observation` and `GenericQuotient.run_observation` are generic: supply the square directly; no need to rebuild the quotient kernel or derive lumpability anew.

With `μ : Dist (Deck N)` and `t`, apply

```
Dist.tv_map_contraction
  (FiniteKernel.run (positionSwapKernel hN) t μ)
  (GSR.uniformDist (Deck N)) O
```

Rewrite the actual projected law by `GenericQuotient.run_observation`; reference by `uniformDeck_pushforward_eq_uniformAlloc_isPartition`. Bound the RHS with `positionSwapKernel_tv_run_uniform_le_min hN t μ` (or `_of_law`). This yields

```
TV(run (swapKernel hN) t (μ.map O), uniformAlloc (sum_card_isPartition P hP))
 ≤ min 1 ((N-1 : Nat : Rat) * (1 - 4/(N:Rat)^2)^t).
```

Use the same cast convention as `MixingBound.lean:1051` (`((N - 1 : Nat) : Rat)`). Avoid `N=0` because the ordered pair source is empty; N=1 is valid, and all exchange operations are no-ops with TV zero. State this exact finite-N rate rather than claiming a sharper asymptotic rate.

### 6.3 Export the stronger all-allocation-start theorem

The theorem above should quantify over **every allocation law**, not just an explicitly supplied microscopic law. `obsAlloc_surj` gives a surjection and the existing `fiberLaw_recovers` gives a stochastic right-inverse. For any `ν : Dist Allocation`, define `μ := apply ν (FiberDisintegration.fiberLaw O (obsAlloc_surj P hP))`. Prove `μ.map O = ν`:

```
μ.map O
 = apply (apply ν fiberLaw) (deterministic O)   -- GSR.apply_deterministic, symm
 = apply ν (comp fiberLaw (deterministic O))    -- FiniteKernel.apply_comp
 = apply ν FiniteKernel.identity               -- fiberLaw_recovers
 = ν                                          -- apply identity lemma (find exact name)
```

Alternatively use existing `tv_fiber_lift`/left-inverse helper if there is a direct map recovery theorem. Apply the prior bound to `μ` and rewrite the equality. There is no claim that the actual microscopic starting deck must be randomized before performing a transposition; the lift is only a proof of surjectivity at the law level. At `t=0` the estimate may be loose; cap at one.

For arbitrary histogram starts on `GenericQuotient.ReachObs`, lift through its existing surjective observation in the same way (or use chosen representatives). Then `histObserve_run hN color t ν` rewrites the projected run; `histStationary` is the pushforward of `uniformAlloc`. Use `Dist.tv_map_contraction` again. If the target `Fintype` is tricky, the reachable histogram carrier is finite by construction; do not introduce the parked `ProfileCount` subtype. The theorem `histogram_stationary_mass` already gives multinomial mass on each reached value; combine it with `ReversibleQuotient.uniformPushforward_mass` and a fiber subtype equivalence to obtain a mass statement for `histStationary`. This is the real G8 inherited bound for arbitrary starts. Add a 3-pile example (e.g. N=6, capacities 2,2,2, two colors), evaluate only the scalar rate at a named `t` using `native_decide`, and give a costed `t`-swap schedule (`t*c_swap`). The mathematical family bound, not a numeric sweep, is the main deliverable.

## 7. G5: physical multi-pile exchange and explicit reachable histogram margins

### 7.1 Do not rebuild the allocation kernel

`FixedPairExchange.lean` and `FixedPairQuotient.lean` already prove symmetry, stationarity, exact mass, reachable quotient commuting squares, and uniform fiber lift for **general p,c**. `HistogramCounts.lean:429,450` gives the fiber and stationary count formula, conditional on a realizing A0. `ThreePileTwoColor.lean` and `Piles.twoPile_equivFiber` are already in the tree. The remaining structural tasks are the link to physical position exchange and the margin realizability bridge. Do not reopen the excluded ProfileCount/A1.2 raw-profile proof.

### 7.2 Physical exchange from arbitrary ordered deck (no hidden reset)

Fix position partition `P`, distinct piles i,j, and legal k. Sample independent uniform k-subsets X⊆P i and Y⊆P j of positions, not card sets. For these position sets use the carrier `{X : Finset (Fin N) // X ⊆ P i ∧ X.card = k}` (analogous to `pileCardSet`). Its nonemptiness and cardinality come from `Pick`/powersetCard; use `Fintype.equivFin` on `↥(P i)` and transport k-subsets, or reuse `mapPickEquiv` on the positional allocation `Allocation.ofPartition P hP`. The latter is particularly convenient: `pileCard (Allocation.ofPartition P hP) i = P i` by `pileOwner_preimage`.

Define the sampled position exchange permutation via any deterministic bijection between X and Y (e.g. increasing enumeration, or `Fintype.equivOfCardEq` on the subtypes). Map X -> Y by e, Y -> X by e.symm, fix all other positions. The inverse is itself. Can prove as explicit `Equiv` with `toFun` and `invFun` equal, or partition into X, Y, complement and use `glueBlocks` swapping the first two destination blocks. The card owner after pullback is independent of the chosen matching: for `z : Fin N`, `d.symm z ∈ X` implies owner changes i -> j, membership in Y implies j -> i, elsewhere unchanged. Prove by `Subtype.ext; funext z; rw [Equiv.symm_trans_apply]`; case on `d.symm z ∈ X/Y` and use `pileOwner_iff`. On the RHS, use `fixedPairOwner` / `fixedPairAlloc` with picks `d[X]`, `d[Y]` (cast via `mapPickEquiv`).

Uniformity of the selected *cards* is a separate one-line equivalence transport, not an assumption about within-pile ordering: `X ↦ X.image d` with inverse `U ↦ U.image d.symm`. `Finset.card_image_of_injective` preserves k. `obsAlloc_pileCard` shows containment in `pileCard (O d) i`. Both round trips by `Finset.image_image` and `Equiv.symm_apply_apply`/`apply_symm_apply`. Transport the product of independent uniform choices through these equivalences (`distProduct_map_comp` or a product equivalence + `GSR.map_bijective_uniformDist`). Rewrite `fixedPairKernel` as uniform pair pushed through `fixedPairAlloc` (see its definition); use the explicit `mapPickEquiv` inverse to identify the target card sets with its `Pick` pair. This proves the actual deck-row observation equals `fixedPairKernel (O d) i j k ...` for **all d**. This is distinct from fixed positional block swaps without randomization, which do not in general lump from arbitrary ordered decks. At k=0 both chosen sets are empty; the physical operation is identity. The proof should cover empty unselected piles.

After the row equality, apply `GenericQuotient.run_observation`, then `fixedPairQuotient_comp_square`/`fixedPairHist_comp_square` for a physical deck -> allocation -> histogram chain. If you want the deterministic physical block swap interpretation under ideal pre-reset, use the same argument as §8.1's ideal fiber, observing a uniform k-subset of the positions in each source pile; do not silently substitute this idealized model for a literal finite riffle.

### 7.3 Margin sufficiency without a global profile count

Let `H : Fin p × Fin c → Nat` with row sums `∑ j, H(i,j)=n i` and column sums `∑ i, H(i,j)=(colorPartition color j).card`. Show there exists `A : Allocation N p n` such that `ownerHist color A = H` (or the signed counterpart). For each color j, use `Fintype.equivFin ↥(colorPartition color j)` and the cardinality equality to identify that subtype with `Fin (∑ i, H(i,j))`. Partition this Fin type into consecutive blocks of capacities `H(·,j)` using `blockCap`/`blockIsPartition`. Assign card x to the unique pile owning the local index of `⟨x, color x = j⟩` at `j=color x` (`colorPartition` is the filter by color). This defines the owner function *directly*. Each joint cell `cellSet color A (i,j)` is the image of the corresponding block under the inverse color equiv, hence has card `H(i,j)` by `blockCap_card` and `Finset.card_image_of_injective`. The owner preimage at i is the disjoint union of these cell images over j; prove the card equality with `Finset.card_biUnion`/sum and the row margin. Thus `pAlloc` follows. To avoid circularity (cellSet needs A before `pAlloc`), first prove the count for a raw owner function and raw color/owner filters, then package A and reuse the count definitionally. Zero columns and zero cells use `Fin 0` and empty blocks, no division. This proves margin sufficiency and necessity (row/color partition) without constructing an explicit Fintype for raw margin tables or touching ProfileCount. Use the existing `histogram_fiber_card` and `histogram_stationary_mass` with the constructed witness. Connect this to the reachable subtype; an equiv to raw signed feasible tables is optional unless the acceptance gate needs it. Demonstrate a 3-pile, 2-category matrix with nontrivial entries and one zero cell; prove margins on `Fin 3 × Fin 2`, not by enumerating all decks.

## 8. G6: arbitrary-pile physical riffle kernels and a real finite schedule comparison

The arbitrary-pile *ideal* local reset is now proved in `FiberResetKernel`. Reuse that result rather than rebuilding `MultiPileFiber`. The next task is finite within-pile riffles, with a `Deck N` carrier throughout.

### 8.1 One-pile embedded action first

For `P i` choose `e_i : ↥(P i) ≃ Fin ((P i).card)` via `Fintype.equivFin` and the standard `Fintype.card_coe` cast if needed. If q is a permutation of that Fin type, the local subtype permutation is `e_i.trans q |>.trans e_i.symm`. Other pile j uses `Equiv.refl ↥(P j)`. At generic `j`, define local family by `if h : j = i then ...` with one `subst j` (do not try a complicated dependent `if` rewrite throughout the probability proof). `glueBlocks P P hP hP` embeds the family into `Deck N`. Prove evaluation on P i and on P j≠i by `glueBlocks_apply_member`. This gives a named `embedLocal i q`; prove identity and multiplication/compose laws by `Equiv.ext`, pick the unique containing pile, rewrite by these evaluation lemmas. No probability sum in this step.

Define positive-size finite local law as the pushforward of `BinaryStableSort.pullLaw size a ha hsize` by `embedLocal i`. For size zero define noise as `pointMass (Equiv.refl (Fin N))`; for r=0 binary riffles use a=1 with the existing rank-law identity if available, or `compPow ... 0 = identity` directly. Perfect local law is the uniform permutation law on `Fin size` mapped by the same embed. For size zero and one it is identity. Use `permutationActionKernel_eq_map` to bound each row's finite-vs-perfect TV by contraction through the same `q ↦ (embedLocal i q).trans d`; the collision bound is the existing per-pile bound in `Gate6Corrected`/`BinaryStableSort`/`GSRPermutationLaw` (search for actual theorem). For exact one-pile TV when size≥1 reuse `Shufflemath.FiniteDeck.localTV_eq_tv_pullLaw`; when size=0 return zero rather than invoke that theorem with a false hypothesis. Show both kernels preserve the observed allocation pointwise using `glueBlocks_preservesEveryPile` (identity on nonselected piles). Quantify arbitrary positive alphabet including a=1; distinguish empty pile and zero riffle count.

### 8.2 A whole finite list with an honest reference, not an oracle substitution

Define a single `LocalAction` structure containing pile index and riffle count/alphabet (if powers of two are used, keep count available for cost). An exchange action contains distinct pile indices, count k and legality proofs at fixed P. An ordered list can therefore combine local actions and physical exchange actions. Define actual `kernel` and reference `kernel` by matching on action; same physical exchange for both; replace only finite local actions by perfect local actions. If count=0, both actual/reference must be identity **or** explicitly allow a comparison to a perfect shuffle with a possibly vacuous bound; choose and document one convention. A convenient convention: reference zero-riffle action is identity, so local budget zero. All costs are nonnegative declared model parameters. The run is the existing `Shufflemath.compList`/`kernelOfCosted` and the actual list must be constructed from operations, not a list of repeated placeholder kernels.

Prove generic list telescope once:

```
TV(apply μ (compList actual), apply μ (compList reference)) ≤ ∑ δ_action
```

At one step, `Dist.tv_triangle` with middle `apply μ_ref K_actual` or `apply μ_actual K_ref`. Use `Dist.kernel_contraction` for previous-law difference and `Shufflemath.apply_tv_of_row_bound` for row replacement; then recurse. Be careful that `compList` uses first-then-rest order; induction on cons can first bound head row error then apply common tail contraction and tail perturbation, or define a forward run and use list induction generalizing initial laws. Stronger invariant for arbitrary initial pair is `TV(result μ actual, result ν reference) ≤ TV(μ,ν)+sum δ`. Existing `MultiPhaseTelescope`/`actualProtocolKernel` may already provide the abstract lemma; instantiate it rather than duplicate. If finite and reference lists are identical length, state alignment via one list of actions rather than a `List.zip` with truncation risk.

Full ideal sweep: sequential perfect local shuffles on each pile exactly once = uniform permutation family pushed through `glueBlocks`, hence `sourceIdealResetKernel` by `sourceIdealResetKernel_eq_localPermutationActionKernel`. Establish via composition of independent noises. Easiest is a generic finite product transport over a family of local permutations; prove once that each independent uniform update on one coordinate replaces that marginal by uniform and leaves other coordinates alone (conditional on prior coordinate values, composition by an independent uniform permutation is uniform). Induct over a `Finset` of updated indices or over a list `Fin p` with `Nodup` and complete coverage, starting from all identity. Alternatively define the ideal stage directly as a sampled independent uniform family, and the actual stage as independently sampled finite local noises (same family carrier); the joint product law is then the product of row laws and TV ≤ sum of local TVs by induction on finite index types using `distProduct_tv_subadditive` and a `Fin (p+1)` splitting equivalence. For empty index set the family is singleton. No need to enumerate `Deck N`, and a single arbitrary-pile stage can be an actual action list using the composition theorem. Use `Dist.ofFun` for independent product if necessary; normalize via the generic finite product-of-sums identity, prove in a separate abstract `Fin p` lemma, and never unfold it at N=99. Prefer list of kernels if dependent `Pi` probability is a wall.

Terminal comparison: combine the ideal schedule's allocation/histogram law from G5/G8 with fiber-lift TV isometry and a finite terminal sweep. Export an unconditional row/schedule inequality quantified over legal N,p,P, steps and initial law. A numerical non-Commander example can use unrestricted position swaps (G8) followed by an arbitrary-pile finite local sweep: reference uniform remains uniform under each permutation action; triangle and row budgets give a nontrivial bound. Or take a small positive-size p=3 instance and an ideal exchange schedule whose allocation distribution is explicitly bounded by a small quotient calculation. For the 99-card specialization reuse `RiffleSchedule` and `RandomCutSchedule` rather than re-proving their scalar certificates. Explicitly identify the concrete schedule as an instance; don't claim an abstract conditional δ theorem is by itself the required physical witness.

## 9. G7: ordered changing capacities, implement the position map rather than a dependent action run

Read the existing recovery guide § on fixed carrier if more background is needed. Current `IndexedTransfer` handles arbitrary-length **uniform subset** transfers on allocations. `ChangingPiles`, `DealDraw`, `DealBatch` handle list operations in isolation; `PositionTupleLaw.tuple_uniform_law` gives ordered tuple marginals. The missing part is an actual ordered heterogeneous run with correct assumptions, not another abstract dependent inductive. Keep total N fixed, layout metadata varies. Use `transferCap`, `transferCap_sum`, `blockCap`, `blockIsPartition` and the existing `IndexedRun` / ordinary list run.

### 9.1 One generic ordered transfer via two explicit local maps

`Layout := { n : Fin p → Nat // ∑ i,n i=N }`. Define positions as `Tagged(n) := Σ i : Fin p, Fin (n i)`. Define `flat_n(i,u) := prefixCap p n i + u.val` viewed as Fin N; bounds from `prefixCap_le_total`. Bijection: injectivity because blocks disjoint (`blockUnique`, `memBlockCap_iff`); with same i, `omega` then `Fin.ext`; surjectivity by `blockCover` and subtracting prefix. Use `Equiv.ofBijective` to get `Tagged(n) ≃ Fin N`. No card permutations or list carriers in this proof.

Legal transfer: src ≠ dst, move amount t from src slice starting at s (`s+t ≤ n src`), insert at destination offset b (`b ≤ n dst`). Let n' = transferCap n src dst t. A permutation must be new-position -> old-position (pullback). For a new tagged coordinate `(i,u)`:

* `i=src`: old src index `u` if `u<s`; otherwise `u+t`. This removes the chosen interval while preserving order.
* `i=dst`: if `u<b`, old dst index `u`; if `b ≤ u < b+t`, old src index `s+(u-b)`; if `b+t ≤ u`, old dst index `u-t`.
* other piles: old same pile and index.

The inverse on old tagged `(i,v)`:

* `i=src`: if `v<s`, new src `v`; if `s ≤ v < s+t`, new dst `b+(v-s)`; if `s+t ≤ v`, new src `v-t`.
* `i=dst`: new dst `v` for `v<b`, otherwise `v+t`.
* other piles unchanged.

In Lean, define each map with `by`/`if hi : i=src` then `subst i` (work in a local helper per branch); supply `show ... < n ...` and `omega` from input bounds and `transferCap` branch equalities. For other piles use the exact equality `n' i = n i`. Prove both inverse identities by cases on `i=src`, `i=dst`, then numeric interval cases. Reduce to equal pile tags and equal Nat values, not proof fields; after same tag `congr` / `Sigma.ext` + `Fin.ext`, or express both outputs as `Sigma.mk` and use `simp only [dif_pos, dif_neg]` with explicit local facts. For t=0, middle interval empty, both maps identity at the tag level. This handles empty source with t=0 and empty destination with b=0. This construction passed independent finite checks in previous guides; no new dependent representation discovery is required.

Use `newFlat.symm.trans taggedPullback |>.trans oldFlat` to get `τ : Deck N`. Executing the action on d is `τ.trans d`. Verify explicitly that flattening/reading the result yields the source sequence with slice deleted, destination sequence with slice inserted, others unchanged. For draw/deal use `s=0`; for prepend use `b=0`; for append `b=n dst`; discard is a transfer to the discard pile; recycling is a transfer from discard to draw. If the existing list `deal` reverses or prepends a batch differently, document and match the exact ordered convention or supply both named variants; do not silently claim equality. You may use a tiny direct `Fin N` piecewise map if tagged proof elaboration is difficult, but keep the above explicit inverse and layout invariant.

### 9.2 Reference law, conditional allocation transport, and run

Every `τ` is a permutation, so `fun d => τ.trans d` is a bijection on `Deck N` with inverse `fun e => τ.symm.trans e`. `GSR.map_bijective_uniformDist` proves each deterministic transfer maps global uniform deck law to itself (reference layout changes, not the deck carrier). For arbitrary initial law its TV to uniform is preserved exactly by `Dist.tv_map_eq_injective`/bijective invariance. For shuffled actions that preserve uniform, kernel contraction gives no increase. Define an `Action` with old/new layouts and actual deck kernel, a legality predicate for neighboring layouts, or a time-indexed layout/action sequence with successor computed via `transferSchedule`. A list of fixed-carrier kernels can execute heterogeneous actions; there is no dependent-recursive `Allocation` list. Track layout schedule separately; `indexedRun_reference` with constant `X t = Deck N` proves uniform reference preservation. A perturbation theorem uses §8.2's generic telescope if comparing finite operations to ideal ones. For adaptive policies depending on card values the fixed-position permutation may not be the same for all d; do not claim stationary uniformity without new assumptions.

**Important conditional law:** for a deterministic ordered transfer, the output allocation generally does NOT depend only on the starting allocation. To get the existing `transferKernel`, start with the conditional uniform source-allocation deck fiber (ideal within-pile reset), then take the fixed interval in source. Under the uniform permutation of that source pile, its moved t-subset is uniform among all t-subsets, because for each U there are t!*(n_src-t)! permutations realizing it (derive using the existing two-block fiber count or a pair of restricted bijections). The other piles do not affect the moved subset. The deterministic allocation after transfer equals `transferAllocation A U dst t ...`; prove by owner membership under the tagged map. Push the uniform subset through this map, which is exactly `transferKernel` from `UniformTransport.lean:304`. Thus the transfer observation square is conditioned on the initial fiber reset. **Do not** assert unconditional Markov/lumpability for arbitrary ordered starts. After transfer the conditional within-pile order need not be uniform (e.g. prepended source cards stay as a prefix); if using several uniform-subset transfers, explicitly include required resets or prove the stronger condition anew. For the actual ordered run no such reset is assumed; uniform global law transport and conditional one-step theorem are separate results.

For a concrete toy, use N=12 and four piles capacities `(6,2,2,2)` with draw, hand1, hand2, discard. Start with deck positions `[0..11]`; draw 1 from draw to hand1 at front: `(5,3,2,2)`; deal 2 from draw to hand2 at front: `(3,3,4,2)`; discard 1 from hand1 to discard at front: `(3,2,4,3)`; recycle all 3 discard into draw at end: `(6,2,4,0)`. Compile the legal layouts, actual position permutation / pointwise evaluations, and global uniform transport through this finite list. Use `decide` only for finite arithmetic or position equalities on `Fin 12`, not permutation laws. `PositionTupleLaw.tuple_uniform_law` supplies an ordered dealt tuple law under global uniform. This meets the heterogeneous ordered run acceptance criterion; more elaborate game rules are optional.

## 10. Verification and completion

After each batch compile only the new module, then the reverse importers. Use `lake build Shufflemath.FiniteDeck.RandomCutSchedule` (plus new leaf bridge) first. Then add canonical imports to `Shufflemath.lean` and target list in `dev/verify_next_phase.sh`. At reviewed HEAD, `Shufflemath.lean` imports `RandomCutMixture`, `FiberResetKernel`, `TieRankEquiv`, `TwoPileComposition`, and `RandomCutSchedule`, but `dev/verify_next_phase.sh` lists only `TwoPileComposition` among them. Some dependencies may be built transitively, but the schedule must be an explicit target; `DirectBaseline` is also absent from both lists and has no importer under `Shufflemath/`. Add the direct baseline and all required leaf modules to the canonical import/verification path, or verify an explicit alternative gate that builds them. G5–G8 modules and toy examples must enter the standard verification path, not remain `_Probe` files. Run `./dev/verify_next_phase.sh` at meaningful gate boundaries. The accompanying exact Python checker tests identities independently on small state spaces; it is not a replacement for these proofs.

Refresh `docs/agent_handoff.md`, `docs/planning/2026-11-29-closure-acceptance-matrix.md`, and literature manifest after the unconditional witness lands. The manifest contains multiple historical §4.4 obstruction notes; preserve them as history, not current instructions. In particular, the earlier incorrect claim about needing the selected pair to reconstruct all allocations does not apply to the current coupled same-start deck map; `twoPile_alloc_eq_of_prefix_eq` settles exactly the implication needed. State which lemmas are compiled, which are exact computation, and which assumptions are empirical. No repeated point-mass argmax research, no proposed scope decision for that refuted conjecture.

Check original G0–G8 requirements against actual source: G1–G4 and most G5 counting are already landed; cite existing canonical statements instead of duplicating. Complete nondeferred G5–G8 as specified in the original generalization roadmap §5 and acceptance matrix. Do not reopen excluded ProfileCount/A1.2 or optional G9. For final audit check the **unconditional** 43/32/66 certificates, direct 17-riffle baseline, weighted optimizer and finite-family scope, physical exchange and general finite schedule/mixing/ordered-transfer theorems, exact cost and initial law statements. Run a final transitive axiom audit of the named headline theorems against the reviewed baseline only once after their code lands; capture raw output separately per repo policy. A conditional theorem with a hypothesis equivalent to the missing conclusion, a passing regression suite, or a clean tree does not close an open row. Keep progressing on independent obligations whenever an elaboration problem persists; no voluntary new scope choices. Preserve operator holds and actual harness rules.
