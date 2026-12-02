# Remaining closure constructions after e1d29f5

Review baseline: `e1d29f50c10084ac99da74ab5f997424d44185f4` (December 2). This is proof assistance for the existing operator-confirmed goal 20261128183707-6129jh, not a new goal, a new scope exclusion, or a claim of successful completion. Reconcile with live HEAD before work; use the existing standing autonomous execution policy. All Lean fragments below are **proof sketches, not compiler-verified code**. Exact Python checks accompany the guide. Where a name is not in the source yet it is a proposed name. Do not turn every suggestion into a new independent acceptance requirement; the original contract and master C0-C8 gate table govern completion.

## 0. Stop working on completed mathematics; use this short queue

The following should now be treated as landed, subject to final build/semantic review:

- L1/L3: 43- and 32-riffle certificates; exact Eulerian counts/product TV; direct 17-riffle full-deck baseline. `CommanderBridge.randomCutSchedule_cost_and_tv` also now proves the **unconditional** 66-riffle certificate for every `d : Deck 99`. No `hPre` hypothesis remains there. The three nonnegative costs are only cost declarations, not mixing assumptions. Do not re-prove the 66 witness or its boundary-block theorem.
- L5: `PrefixExpectation` and `TwoPileComposition.twoPile_cutAlloc_tv_le_union_wK_biased` have the quantitative biased projected bound. `RandomCutBridge.actual_mixture_tv_le_fair` and `CommanderBridge.randomCutSchedule_preCut_membership_bound` identify it in the fair physical model. Residual work is physical biased marginal identification/reporting and final semantic audit, not full rank-law TV. The full rank-law conjecture is refuted; the n*pmax/4 theorem is about selected membership.
- G5 feasible margins, realizability, stationary mass and a compiled 3-pile, 2-color example: `FeasibleTable`/`HistogramCounts`/`ThreePileExample`. Do not reconstruct cell counts or resurrect A1.2.
- G7: `TransferSlot` has the actual ordered transfer permutation, `TransferBridge.transfer_obsAlloc_eq` the pointwise observation bridge, `TransferUniformLaw.fiberUniform_transfer_pushforward` the conditional law. `ToySchedule` has all four actual transfer steps, empty-source invalidity, zero-count example and uniform projected reference. `IndexedRunPerturbation` has the general heterogeneous perturbation theorem. Only generic composition packaging (if still needed) is open. Do not expand another 1000-line example.
- G8 mixing: `PositionSwapCommute.swapKernel_tv_run_le_min_ofAlloc_general` and `histSwap_tv_run_le_min_ofHistLaw` already inherit the deck mixing bound for arbitrary initial laws. No new mixing theory needed.
- G6: `LocalEmbed`, `EmbedRowBound`, `PileTelescope` are substantial recent results. Do not repeat their positive-size row-TV argument or telescope induction. The new `pileProtocol_tv_le_telescopeBound_powerTwo` is an alphabet-parameter specialization, not yet a physical repeated-binary execution identity. See sections 1–3.

Priority queue (finish a complete interface, then move on):

1. Correct the physical pullback orientation, add a total empty-pile wrapper, prove embedded binary composition and the actual costed list. Prove that sequential ideal local shuffles equal the existing `sourceIdealResetKernel`.
2. Complete the arbitrary-pile literal random-position exchange square and general mixed schedule/terminal TV certificate. Reuse the two-pile and position-transposition results. Add a short non-Commander certificate.
3. Close the general ordered transfer run and linked fixed-cut comparison as needed; do not let optional sharper bounds stall L2d. The coarse all-finite telescope already exists.
4. Complete the physical biased interpretation and the weighted bounded family/report; use existing selectors, not a new optimizer proof. Reconcile C1/C3/C7 against their original statements.
5. Final canonical export/build path, acceptance matrix, docs, tests and transitive semantic/axiom audit. One closure review, not repeated premature complete checkpoints.

The standing exclusions remain: ProfileCount/A1.2, global actual-TV optimality, optional spectral/asymptotic and empirical human shuffle research, enumeration of Deck 99. Use independent tasks if blocked; no routine operator decisions. The historical handoff has many dated, stale checkpoints (even future-date headings); update the resume pointer and matrix using actual theorem names and commits, not date headings.

## 1. G6: correct orientation and make finite local laws total

### 1.1 Source-level issue: a row bound is not the execution theorem

`EmbedRowBound.pileFiniteNoise` currently pushes `PermutationLaw.gsrPermutationLaw (n i) a ha hn` directly through `embedOneDeck`. `PositionAction.permutationActionKernel` then uses `q.trans d`, meaning `d(q(x))`: a **new-position -> old-position** permutation. But `GSRPermutationLaw.lean` defines the rank map old-position -> new-position. The sorted deck is `rankEquiv.symm`. `BinaryStableSort.pullLaw` is exactly the needed inversion pushforward. See the working precedent `RiffleSchedule.leftNoiseLaw`/`rightNoiseLaw`.

Full-order TV of the rank law against uniform equals that of the pullback law (`perm_inverse_tv`, namespace `Shufflemath`, in `Gate6K1Bridges.lean`). Therefore the existing scalar comparison is mathematically valid for the rank-noise model, but it does not identify the physical stable-sort action. Preserve it as a clearly labelled rank-oriented API if other callers use it. Otherwise change it to pullback and repair its new callers. Do not infer equal laws from equal TV. At n=4,a=2, the permutation `(1,3,0,2)` has one descent, its inverse `(2,0,3,1)` has two; the binary pullback mass and rank mass differ. The accompanying checker verifies this exact case. Some smaller examples mask the error.

Use total noise:

```lean
-- proposed definition; names/implicit args to be checked locally
noncomputable def localPull (s a : Nat) (ha : 0 < a) : Dist (Deck s) :=
  if hs : 0 < s then BinaryStableSort.pullLaw s a ha hs
  else Dist.pointMass (Equiv.refl (Fin s))
```

Use `Deck s` or `Equiv.Perm (Fin s)` consistently. No `hn : forall i, 0 < n i` in the public physical schedule: an empty pile is legal, especially after discard/recycle. `p=0` implies `N=0` under `hsum` but is not the same as having an empty pile with nonempty others. Keep both cases. Positive `a` remains required. For `s=0`, all permutations of `Fin 0` are equal; show uniform law equals pointMass identity via `Dist.ext`, `GSR.mass_uniformDist`, subsingleton card one (or use `GSR.map_bijective_uniformDist` from `PUnit`). For `s=1` the same argument works. No branch on all label words. For `a=1`, use `BinaryStableSort.pullLaw_a1`, giving zero-riffle identity for every s.

`localPull_tv` proof:

```
by_cases hs : 0 < s
  positive: unfold just localPull; rw [dif_pos hs]
            unfold BinaryStableSort.pullLaw
            rw [perm_inverse_tv]
            exact gsrPermutationLaw_tv_bound s a ha hs
  zero:    have s = 0 := by omega; subst s
            rewrite both laws to the identity pointMass
            simp [Dist.tv_self]
```

For embedded noise use exactly the current `embedOneDeck_row_tv_le` proof, replacing the last inequality by `localPull_tv`. `Dist.tv_map_eq_injective` is available; contraction suffices if matching the injectivity theorem costs time. At deck-row level `permutationActionKernel_eq_map`, `Dist.tv_map_contraction`. No changes to probability infrastructure. Create total `physicalPileKernel`/`physicalPileProtocol` and use `pileTelescope_list` for their row sums; old positive-capacity results become wrappers. Avoid propagating positivity casts by defining `localPull` once. Test `a=1`, `s=0`, `s=1`, mixed (3,0,2), p=0.

### 1.2 Embedding homomorphism: one pointwise proof, no probability

Abbreviate `E i q := embedOneDeck N p n hsum i q`. Prove two reusable evaluation lemmas first:

```
E i q (blockPos i j) = blockPos i (q j)
E i q x = x     if x belongs to block k and k != i
```

The first follows from `embedOneDeck_eval` plus the inverse law for `blockEnumeration`. The second is `embedOneDeck_mem` with `embedOneFamily`'s `dif_neg` branch. Keep the dependent if hidden thereafter. If casts in the positive branch are difficult, use `j=i` literally by substituting the block index before invoking the theorem. At every membership proof use the known `hx` rather than recomputing `blockCap` arithmetically. `blockEnumeration` surjectivity says every x in its block is a `blockPos i j`; obtain j with `symm ⟨x,hx⟩`.

Then:

```lean
theorem embedOne_mul (a b : Equiv.Perm (Fin (n i))) :
    E i (a * b) = E i a * E i b := by
  apply Equiv.ext
  intro x
  obtain ⟨k, hx⟩ := (blockIsPartition N p n hsum).1 x
  by_cases h : k = i
  · subst k
    -- represent x as blockPos i j; rewrite both applications
    -- both sides = blockPos i (a (b j))
    -- rewrite perm_mul_eq_trans_flip and Equiv.trans_apply
  · -- b and a both fix x, as does E i (a*b)
```

Use `perm_mul_eq_trans_flip` from `PositionAction` if `simp` cannot expose multiplication: `a*b = b.trans a`. `embedOneDeck_id` gives `E i 1 = 1`. For disjoint piles prove `E i a * E j b = E j b * E i a` by the same three cases: in block i, j fixes x and E_i x (use image-preservation); symmetric for j; other block both fix. Need only this if comparing alternate local schedules, not for the once-per-pile reset.

An alternative that avoids manipulating `Mul` at all: prove `E i (a.trans b) = (E i a).trans (E i b)` with the same proof, then derive multiplication via `perm_mul_eq_trans_flip`. Do not unfold `Equiv.Perm.instMul` or `glueBlocks` repeatedly.

### 1.3 Genuine binary execution and cost

Use already compiled `BinaryStableSort.compPow_pak_eq_pak_powConv`, `powConv_pullLaw`, and `FiniteDeck.convOfPow_map_comp` (the latter takes `f`, multiplication-preservation, identity-preservation, distribution and t). `powConv` and `convOfPow` are the deck-specific/generic convolution recursors, respectively; the source already relates them in the two-pile proof. Use `change` or a short equality by induction if they are not defeq. Desired chain for positive s:

```
compPow (permutationActionKernel ((pullLaw s 2).map E)) t
 = permutationActionKernel (powConv ((pullLaw s 2).map E) t)
 = permutationActionKernel ((powConv (pullLaw s 2) t).map E)
 = permutationActionKernel ((pullLaw s (2^t)).map E)
 = physicalPileKernel ... (2^t)
```

For s=0 show the step itself is `FiniteKernel.identity`, then induct t. For t=0 and any s, `localPull s 1` is identity (including empty). Thus the entire vector `(t : Fin p -> Nat)` has physical semantics, not merely an a=2^t scalar bound.

Construct actual `List (CostedKernel (Deck N))`:

```
(List.finRange p).flatMap (fun i => List.replicate (t i)
  ⟨physicalPileKernel N p n hsum i 2 (by decide), c i, hc i⟩)
```

`c : Fin p -> Rat`, `hc : forall i, 0 <= c i`. The same generic data can represent any legal ordering of local binary operations, not just a sorted list. First prove list append and replicate identities for `ProtocolCertificate.kernelOfCosted` (or its `compList`); similar proofs exist privately in `RandomCutSchedule`/`RiffleSchedule`. Promote/reuse rather than recopy for every witness. Induct over list of indices `xs`, not dependent Fin cardinality:

- cost = `(xs.map (fun i => (t i : Rat) * c i)).sum`, from `List.map_append`, `List.sum_append`, `List.sum_replicate`;
- execution = `pileCompKernels (xs.map (fun i => physicalPileKernel ... (2^t i)))`, by `compList_append`, `compList_replicate`, the power identity above;
- specialize `xs = List.finRange p`; rewrite list sum as Finset.sum if convenient. Keep the two forms separate until theorem boundary.

Then `pileTelescope_list` immediately bounds actual execution vs `pileIdealProtocol` by `sum_i choose(n_i,2)/2^t_i`. Do not charge one cost per collapsed large alphabet. Include t=0 and empty piles in the public statement. For an explicit arbitrary partition P beyond contiguous blockCap, parameterize `e_i : Fin (P i).card ≃ ↥(P i)`; gluing eval and power algebra are identical. If calling it an ordered physical riffle, state e_i is the declared local order, use increasing `blockEnumeration` for contiguous piles. Do not hide a classical arbitrary enumeration in the physical interpretation. The blockCap implementation already handles arbitrary capacity vectors and supplies all fixed contiguous configurations.

## 2. G6: sequential uniform resets equal the existing fiber reset

This is the next important bridge, not a new combinatorial theorem. `FiberResetKernel.sourceIdealResetKernel_eq_localPermutationActionKernel` identifies the full uniformly sampled dependent family `u : (i : Fin p) -> Perm ↥(P i)` with the fiber reset. `pileIdealProtocol` instead composes p independent one-pile uniform laws. Need equality of the two kernels, not just allocation preservation. The following method avoids a dependent product probability definition.

### 2.1 Support-restricted uniform families

Work first on local group types `G i := Equiv.Perm (Fin (n i))` with identity `1`. Define the finite subtype

```
SupportFamily (S : Finset (Fin p)) :=
  {f : (i : Fin p) -> G i // forall j, j ∉ S -> f j = 1}
```

It is nonempty (identity family). Let `glueFamily f` conjugate each f_i via `blockEnumeration` into a block permutation and glue, using the already established `glueBlocks`. Define `familyDeck f d := (glueFamily f).trans d`. Prove once the pointwise evaluation `familyDeck f d (blockPos j x) = d(blockPos j (f j x))`. This is `glueBlocks_apply_member`, then inverse law for blockEnumeration. If you instead use `G i = Perm ↥(P i)`, avoid conjugation completely; use the equivalence `blockEnumeration` to transport the per-pile uniform distributions. Both are fine.

For fresh i notin S, the explicit equivalence

```
SupportFamily S × G i ≃ SupportFamily (insert i S)
(f,q) ↦ update f i q
 g    ↦ (update g i 1, g i)
```

is the entire independence argument. `Function.update` handles dependent function values (`DecidableEq (Fin p)`); if the exact API is awkward, define a local `update` with `if h : j=i then h ▸ ... else f j`, prove the same-index and different-index evaluation lemmas, and stop unfolding it. Prove support via `j ∉ insert i S -> j≠i ∧ j∉S`. Inverse direction uses `i∉S` to know old f_i=1; on all j≠i updates cancel, and on j=i the fresh value is restored. `Subtype.ext` then `funext j`, `by_cases h : j=i`, simp. No cardinal calculation necessary. The checker tests all support subsets of several concrete layouts, including empty pile groups. For a family on all indices use the analogous equiv `SupportFamily univ ≃ ((i:Fin p) -> G i)` by dropping the vacuous proof; empty support is a singleton.

### 2.2 Distribution induction using the existing two-uniform-source theorem

Maintain the invariant: after applying each i in a nodup list xs once, the row is

```
(GSR.uniformDist (SupportFamily xs.toFinset)).map
  (fun f => familyDeck f.val d)
```

Choose induction on a list with **append/snoc** (`List.reverseRecOn`, or a forward fold with invariant for processed prefix) so the new i is fresh. If you prefer ordinary cons induction, apply the fresh-coordinate lemma to the suffix and use disjoint commutation to put the new i last, but snoc is simpler. Prove a small step lemma independent of the induction:

1. Rewrite applying the i-th ideal kernel to the current pushforward as applying it on the underlying uniform `SupportFamily S`; `FiniteKernel.apply_comp`, deterministic kernel, and `GSR.apply_deterministic` or `FiniteKernel.apply_deterministic_eq_map` yield this without mass expansion.
2. At fixed f, the row is `(uniformDist (G i)).map (fun q => familyDeck (update f i q) d)`. Prove sample-level equality first by `Equiv.ext` and block membership: in block i, old f_i=1, so applying E_i q replaces it by q; elsewhere E_i fixes positions and the original family stays. Use the explicit evaluation lemma above. The actual order is `E_i(q).trans ((glueFamily f).trans d)`; at fresh i both expressions agree.
3. `GSR.apply_uniform_uniform_eq_product` rewrites the nested bind into uniform on `SupportFamily S × G i` mapped through the updated-family deck function. This theorem is already compiled in `GSR.lean:677`.
4. Factor the map through the fresh-coordinate equiv and then `familyDeck`. `Convexity.StdSimplex.map_map` + `GSR.map_bijective_uniformDist` produces the invariant for insert i S. If Lean has trouble rewriting the function directly, prove `have hfun : (fun z => ...) = ... := funext ...` with the exact types, then rewrite hfun.

Base S empty: `SupportFamily ∅` contains only identity, so its mapped uniform is pointMass d. `List.finRange p` is nodup and its toFinset = univ (use standard lemma or `ext i; simp`). No giant Fintype reduction. `SupportFamily univ` drop proof, then conjugate the full local family to `∀ i, Perm ↥(P i)` by `Equiv.piCongrRight` (or `Equiv.ofBijective` with pointwise conjugation inverse). Transport uniform across both equivs. Apply `sourceIdealResetKernel_eq_localPermutationActionKernel` row by row:

```
theorem pileIdealProtocol_eq_reset ... :
  pileIdealProtocol N p n hsum =
    sourceIdealResetKernel (blockCap N p n) (blockIsPartition N p n hsum)
```

`funext d` is the final kernel equality. This proof is symbolic for arbitrary p, including p=0. No assumption of uniform input, no factorial arithmetic. The two-pile `RandomCutBridge.uniformPair_map_roundEmbedMap_trans_d` proof is a useful specialization sanity check, not a theorem to generalize by duplicating its casework.

Fallback if list snoc induction stalls: use Finset.induction_on S with an arbitrary enumeration `S.toList`; prove distinct embeddings commute and order doesn't affect the kernel. Or use partial-family restriction on `{i // i∈S}` instead of a subtype with outside identities, but then more dependent casts. Prefer the support-family method first.

### 2.3 Terminal bound once reset identity is proved

For any input deck law μ, `apply_sourceIdealResetKernel_tv_eq_marginal_tv` already states

```
TV(μ H, uniformDeck) = TV(μ.map obsAlloc, marginalLaw obsAlloc).
```

Identify the marginal as uniform allocation using `uniformDeck_pushforward_eq_uniformAlloc_isPartition` (or capacity-vector `uniformDeck_pushforward_eq_uniformAlloc`). Then the only remaining finite-terminal comparison is triangle:

```
TV(μ F, U_D) <= TV(μ F, μ H) + TV(μ H, U_D)
              <= sum_i choose(n_i,2)/2^t_i + TV(μ.map obs, U_A).
```

With the actual costed execution of section 1 this is the requested generic terminal certificate for any arbitrary μ. Cannot drop the allocation residual: local operations never change ownership. From a deterministic allocation with more than one possible allocation, the residual is positive even for perfect shuffles. A theorem purporting to mix the full deck by within-pile shuffles alone is false. See `apply_sourceIdealResetKernel_eq_fiberLaw` and its TV theorem; do not prove fiber cardinality again.

## 3. G5/G6: literal fixed-pair position exchange and mixed schedule certificate

The original fixed-pair allocation kernel, its reversible histogram quotient, and the feasible-table theory are done. The remaining bridge is from an ordered deck action that actually picks positions, not a new definition of a macro kernel.

### 3.1 Specify the physical sampling space before touching probabilities

Fix a partition P of Fin N, distinct piles i,j and legal k <= |P_i|, |P_j|. `FixedPairExchange.Pick s k` already represents the k-subsets of a Finset s. Use the uniform product law on `Pick (P i) k × Pick (P j) k`. Both factors are nonempty by the existing pick existence argument (or `Finset.exists_subset_card_eq`). For each pair U,V, choose an equivalence between their subtypes from their equal cardinalities. An arbitrary fixed matching is sufficient for the allocation statement; if the physical operation specifies sorted-position pairing, use the increasing enumerations to implement that matching instead. State which one is executed; do not identify two distinct ordered-deck kernels merely because their allocation laws agree.

Write e : U ≃ V for the matching. Construct a position permutation s with the following evaluator:

```
s(x) = if hx : x ∈ U then (e ⟨x,hx⟩).val
       else if hy : x ∈ V then (e.symm ⟨x,hy⟩).val
       else x
```

Because U and V belong to disjoint piles, s is an involution. Prove the three evaluation lemmas using `dif_pos` / `dif_neg` and membership of e/e.symm outputs; then `Function.Involutive` by splitting only on x∈U, x∈V, neither. Build `Equiv.ofInvolutive` if available, otherwise the explicit Equiv with toFun=invFun=s. Do not prove injectivity with a six-case pair argument. At k=0 both sets empty and s=id; k equal to capacity allowed. No division by k.

Prove pointwise destination owner for a card x by considering its old position `d.symm x`. Its new position is `s (d.symm x)` because deck action is `s.trans d` and s=s.symm. If old position is in U it now belongs to j, if in V now belongs to i, otherwise owner unchanged. This directly matches `fixedPairOwner` with the card picks `U.image d`, `V.image d`. The following equivalent set equality can be used if the existing observation API is easier with pile sets:

```
image s (P i) = (P i \ U) ∪ V
image s (P j) = (P j \ V) ∪ U
image s (P l) = P l    (l != i,j)
```

Prove by `Finset.ext` and involutivity; membership of x in `image s S` is membership of `s x` in S. Use the partition's disjointness lemma to close the cases. Then `obsAlloc_eq_iff` or equality of owner functions proves

```
obsAlloc P (s.trans d) = fixedPairAlloc (obsAlloc P d) ... U' V'
```

The capacity vector here is definitionally `fun i => (P i).card`. Work at that vector initially. At the block-capacity specialization transport once via `PositionSwapCommute.allocationEquiv`, rather than casting each member of the pick types.

### 3.2 Lift the pointwise identity to a kernel square

For fixed d, the map U ↦ U.image d is a bijection from position picks in P_i to card picks in the i-th fiber of obsAlloc P d. Use `mapPickEquiv` from `FixedPairExchange` if its carrier matches, or compose image-by-d with its inverse image-by-d.symm directly. To show the result lands in the new Pick, use `Finset.image_subset_iff`, the known fiber membership iff, and `Finset.card_image_of_injective`. For inverses use `Finset.image_image`, `Equiv.symm_apply_apply` and `Finset.image_id`. The two local equivalences combine by `Equiv.prodCongr`. Uniform law transports by `GSR.map_bijective_uniformDist`; do NOT calculate the total number of ordered decks or invert a quotient matrix.

Define `physicalFixedPairKernel` on Deck N by mapping the product pick law to `s.trans d`. Then row equality is just `map_map` and the pointwise identity of 3.1, followed by transport of uniform sampling. Package:

```
comp physicalFixedPairKernel (deterministic obsAlloc)
  = comp (deterministic obsAlloc) (fixedPairKernelK i j k hij hki hkj)
```

This is strong lumpability for *random position subset exchange*. It is valid for every deterministic input deck and then all laws. It is NOT the same as a fixed positional block cut without an ideal pre-reset. In the latter case ordering matters, and only the conditional fiber statement applies. Use `PositionSwapCommute.positionSwapKernel_obsAlloc_square` as the template for the proof of the kernel equality (not its with-replacement sampling space).

For the two-pile case, observation to the left-card subset is bijective: the right set is the complement. Under that equivalence the row consists of choosing k from the left and k from the right uniformly and swapping them. Use `fixedPairKernel_mass_choose`, `SubsetExchange` and the existing two-pile membership exchange theorem. At the mass level the only contributing pair is `(oldLeft \\ newLeft, newLeft \\ oldLeft)` if both cardinalities are k; otherwise zero. Thus the nonzero mass is the reciprocal of the product of the two binomial counts. This proves equality with the earlier physical membership exchange model. Keep fixed k and the independently sampled hypergeometric k cut separate.

### 3.3 General heterogeneous schedule: one square lemma, then a list induction

A fixed-layout schedule can contain different physical exchanges, local shuffles, and random position transpositions. Avoid a dependent inductive schedule here. Define a small structure with `deckKernel`, `allocKernel`, `cost` and the proof of the one-step square; or formulate a theorem for a list of kernel pairs with `List.Forall` of the square. Local shuffles have allocKernel=identity because `embedOneDeck` preserves each block, even for finite nonuniform input. Position transpositions have the square already proved, fixed-pair subset exchanges get 3.2. For the nil list the square is identity. For cons, `FiniteKernel.comp_assoc` and the one-step square followed by IH are enough. Apply the resulting square to arbitrary μ. If needed, compose with `fixedPairQuotient_comp_square` and the transposition histogram square for the fixed color observation.

Use `kernelOfCosted` / `costOf` for execution, and prove a lemma projecting the structure list to costed actions. Do not separately redefine an unexecuted ideal protocol for cost. The ideal reset H is used only in the comparison proof. The result from section 2 is

```
TV(μ T F,U_D) <= TV((μ.map obs) Qlist,U_A) + sum_i choose(n_i,2)/2^(t_i)
TV((μ.map obs) Qlist,U_A) <= TV(μ T F,U_D)
```

The lower bound follows by map contraction and the fact F preserves observation. The first follows by actual terminal row bound + reset isometry + list square. It is a certificate for every start, not merely a particular canonical deck. Costs sum the actual operation list. If using exact row budgets rather than collision bounds, use those as an optional refinement; no need to generalize exact product TV to arbitrarily many piles to close this result.

For histogram residual: the histogram projection gives a lower bound for arbitrary allocations. To turn it into an exact allocation residual use the existing `fixedPairQuotient_uniform_fiber_lift` (and analogous swap lift) with a fiber-uniform initial allocation law. For deterministic starts choose colors equal to the initial owner's pile label: the initial histogram with all each-color cards in their initial pile has a singleton allocation fiber. Then use list composition of the existing lift squares, and `fiberLaw` TV isometry. Do not assert arbitrary histogram equality without the conditional-fiber hypothesis.

## 4. G8: short genuine non-Commander application

The quantitative mixing theorem is done; use it rather than proving a better spectral gap. An explicit small certificate is useful for demonstrating the generalized execution theorem:

- N=6, p=3, capacities (2,2,2), all starts.
- 80 independently sampled random position transpositions, with replacement (including diagonal no-ops). `MixingBound.positionSwapKernel hN` is the actual model, not an always-distinct pair model.
- Then 14 actual binary riffles in each pile (42 local operations).
- Exact declared cost `80*c_swap + 14*(c_0+c_1+c_2)` for arbitrary nonnegative declared costs.

The existing `positionSwapKernel_tv_run_uniform_le_min` gives `min 1 ((N-1)*(1-4/N^2)^80)`; at N=6 this is bounded by `5*(8/9)^80`. Or use `swapKernel_tv_run_le_min_ofAlloc_general` after the commuting square. Check the exact Rat expression of the theorem (it may express the coefficient as `(N*N-4)/(N*N)`). Observation contraction suffices to bound the allocation residual. Each 2-card terminal pile has collision bound `1/2^14`. Section 3.3 therefore proves

```
TV(actual run from d, uniformDeck) <= 5*(8/9)^80 + 3/2^14 < 1/1000.
```

For the final scalar arithmetic use `norm_num` or the established exact scalar `native_decide` method, not enumeration of Deck 6; the theorem should instantiate generic results. The accompanying Python script independently verifies 0.000587465487998. This is a sufficient witness, not an optimum. If another already-compiled non-Commander certificate fulfills the same core gate, prefer extending that one rather than introducing redundant examples. `ThreePileExample`'s stationary-mass example alone is not this physical schedule result.

The bound on the residual is allowed to exceed 1 before clipping; do not mistakenly use `min` in the wrong inequality direction (`min_le_right`). For N=0, a transposition sampling law with `hN : 0 < N` is not defined: use an empty run, identity or explicit degenerate no-op definition. Local empty-pile schedules in section 1 already handle N=0. The positive-N generic bound already supports all capacity vectors including zero components.

## 5. G7 and L2d: close generic runs without redoing toy proofs

### 5.1 Ordered changing-capacity schedule

`IndexedTransfer.transferSchedule`, `transferSchedule_sum`, and the allocation-level indexed run are implemented. `TransferBridge.transferDeck` and `transfer_obsAlloc_eq` are implemented; the 12-card ordered run in `ToySchedule` is implemented. The small remaining packaging, if not yet exported, is to use `indexedRun` with a constant ordered carrier `fun _ => Deck N` but changing metadata `cap t := transferSchedule ... t`. The step is literally

```
step t := deterministic (transferDeck (transferSchedule_sum ... t) (hsrc t) (ht t))
```

Supply legal src != dst and count <= current source capacity at each t. `cap(t+1)` definitionally is the transferCap of cap t. Use `transfer_obsAlloc_eq` to relate each deck step's observation to the actual moved-card subset. If the existing `transferDeck` is parameterized by the input deck after the permutation arguments, eta-expand the function. To transport uniform *deck* law through each step, show the underlying map d ↦ s.trans d is an equivalence with inverse d' ↦ s.symm.trans d'; apply `GSR.map_bijective_uniformDist`. Induct through `IndexedRunPerturbation.apply_indexedKernel` / the indexed run uniform transport theorem. Legal heterogeneous draw/deal/discard/return operations can all be instances of this same step, with different designated piles. A costed deterministic list is an alternative wrapper if indexedRun cost is inconvenient: define the list using finRange of length T and the step law, show same execution by simple induction, sum declared per-step costs. This does not require `LegalChain` or rebuilding capacity feasibility.

Important semantic guard: the deterministic ordered transfer of t source-prefix cards does NOT in general send a uniform source allocation fiber to a uniform destination allocation fiber. The inserted cards occupy a particular prefix of the destination. `fiberUniform_transfer_pushforward` proves the conditional allocation transfer law, not closure of all within-pile order under transfers. To iterate allocation Markov kernels with this conditional hypothesis, insert actual ideal resets at the relevant boundaries (or model them as ideal comparisons with errors), or explicitly maintain the stronger invariant. Uniform *full deck* is preserved by the position permutation without such resets, and hence its projected marginal is uniform over each current allocation type. Keep these two claims distinct.

### 5.2 Optional sharper linked-cut telescope, not an excuse to block the existing coarse theorem

`MultiPhaseTelescope.actualProtocol_tv_le_telescopeBound` already covers the full-order all-finite comparison. A sharper projected error may be needed to expose the intended L2d/L5 reuse. Do not claim the projection error controls a raw ordered-deck output. Here is the correct hybrid construction, applicable if a phase's destination partition is the next phase's source partition.

Let the actual phases be F_i D_i (finite local shuffle then cut), and terminal finite F_end. Let H_i be the perfect source reset, H_end perfect terminal reset. The reference is H_1 D_1 ... H_r D_r H_end. If the existing ideal phase is H_i D_i H_dest_i, this reference is equal when the phases are linked, because H_dest_i = H_(i+1) and H is idempotent. Formulate linkedness as equality of the Deck N -> Deck N reset kernels if dependent partition index types make a literal layout equality difficult. Prove idempotence using `apply_sourceIdealResetKernel_eq_fiberLaw` and `fiberLaw_recovers`, no counting.

Replace the actual terminal by the ideal terminal first, costing its row TV bound delta_end. Then work backward: compare the two hybrids differing only in F_i versus H_i. The law entering phase i is still its **actual** prefix μ_i. The two post-cut laws are λ=(μ_i F_i)D_i and ρ=(μ_i H_i)D_i. Their common ideal suffix starts with H_(i+1) (or H_end). Contraction and reset isometry give

```
TV(λ H_(i+1) suffix,ρ H_(i+1) suffix)
 <= TV(λ H_(i+1),ρ H_(i+1))
 = TV(λ.map obsDest_i,ρ.map obsDest_i).
```

Thus total actual-v-reference TV <= delta_end + sum of projected phase errors at actual prefixes. For the distance from uniform add the ideal-reference residual. If row-uniform bounds are available for each phase they bound the prefix-averaged errors by the usual `tv_apply_rowBound`, so no exponential hybrid enumeration. To formalize, ordinary cons induction on the phase list is fine: IH at the actual post-first-cut law compares the actual and ideal suffix, then compare that ideal suffix applied to the actual vs reference first-cut law. Use `comp_assoc` and a helper lemma for the ideal suffix starting with H. Include the empty phase list (just terminal). Use actual input law μ at each step, not uniform or an ideal prefix unless the theorem explicitly states that. If phases aren't linked, fall back to existing full-order telescope or use the next reset's observation, not the arbitrary previous destination observation. The checker includes a small linked finite example; it is not the proof. This refinement is not necessary if the existing coarse physical multi-round theorem meets the precise acceptance gate; prioritize end-to-end generic execution first.

## 6. Finish L5 physical sensitivity and C7/L4 reporting

### 6.1 The physical biased theorem is a short specialization of the existing fair bridge

Do not return to the false full-rank-law conjecture. `RandomCutBridge.map_plainCutAllocMap_eq_map_pullPair` already handles biased pL,pR (same alphabet, arbitrary nonnegative normalized probabilities), and `map_tieCutAllocMap_eq_map_uniformPair` already handles the reference under these same sources. Read those signatures: neither requires fairness! Define the physical biased pre-shuffle by the pushforward of `biasedRankLaw` through inversion, using exactly the two-pile embedding of the fair `rhoRoundFiniteCorrectedU` row. If reusing a generic row constructor, specialize it to the two biased pull laws. Do not use `biasedTwoPileKernel` as the physical action without checking orientation.

The proof of `observed_actual_mixture_eq` and `fair_plain_mixture_eq_pull_pair_mixture` provides the structure. Generalize the pointwise law at each kk to the biased marginal equation already cited. Show `FiniteKernel.apply` of the twoPileWK mixture agrees after `map` using `FiniteKernel.apply_comp` and extensionality over kk. The ideal mixture is unchanged: the tie-broken ranks are uniform for arbitrary IID labels. Therefore `ideal_mixture_eq_uniform_pushforward` applies verbatim. Apply `twoPile_cutAlloc_tv_le_union_wK_biased`, rewrite both sides with these equalities, use TV symmetry if its reference side appears first. The theorem should read:

```
TV((biasedPhysicalPre d >>= physicalRandomCut).map obs,
   uniformDeck.map obs)
 <= min 1 (m*pmaxL/4 + (N-m)*pmaxR/4)
```

Here `>>=` is mathematical bind notation, not intended Lean syntax. Use the library's `FiniteKernel.apply`. Hypotheses: positive two pile sizes, positive alphabet, normalized nonnegative pL and pR, and upper bounds on their atoms. Zero-mass labels allowed. Clipping follows `le_min (Dist.tv_le_one _ _) ...`. Then use the existing terminal reset argument with a finite fair terminal shuffle, adding its exact product TV or its collision row bound. This is a physical sensitivity theorem, not an exact model of how human hands shuffle. The existing fair theorem can remain as-is; don't destabilize the accepted 66 certificate to share two lines. If unequal alphabets are useful, use the existing unequal-alphabet prefix bound, product mismatch, and the individual per-pile marginal rewrites; don't require that extra generalization merely to close the original biased-sensitivity criterion.

### 6.2 Fix a real reporting mismatch in the Python sensitivity checks

`experiments/projected_precut_check.py:rank_perm_from_labels` returns `tuple(sorted(range(n), key=lambda i:(labels[i],i)))`, which is **new position -> old position**, i.e. the pullback, not Lean's old-position -> rank map. `deck_from_perms` uses it as a pullback. `biased_rank_mass` thus measures the physical pullback distribution. `projected_precut_sensitivity.py` calls it consistently but documents the opposite orientation. Keep the computed physical orientation, rename the helper to `pull_perm_from_labels` / `biased_pull_mass` (or leave backwards-compatible aliases with explicit comments), and correct the experiment labels and manifest. If reporting the rank model separately, invert the permutation and actually label the separate law. Do not rely on a TV-only orientation check. The checker has the n=4,a=2 witness where mass differs under inversion.

There is also a concrete bug in `run_scenario`: the `left_bias and biased_rank_mass(...) or pull_law_mass(...)` pattern treats a legitimate zero mass as false and falls back to the fair law. Replace both sides with explicit `if bias is not None` / `else`. The sensitivity module already does this correctly. The bit enumeration in `biased_rank_mass` is correct only for a=2; either assert that restriction with a clear diagnostic or use `itertools.product(range(a), repeat=n)` for the small-deck checker. Verify `len(probs)==a`, nonnegativity, normalization, and zero-mass cases. Do not enumerate label words at N=99. Rerun the two small sensitivity scripts and `rank_law_bound_check.py`; confirm their separate models and correct any ambiguous names. Exact-computation evidence is acceptable for the scenario grid; the bound itself should be the compiled physical theorem above. A biased scenario is not a reason to require empirical fitting or a general full-rank exact TV formula.

### 6.3 Weighted and heterogeneous finite optimization

`Optimizer.foldBestCost_spec` and the weighted selector are done. Don't construct another recursive optimizer. `experiments/optimizer_report.py` still describes only the 43,32,direct witnesses and the equal-count family. The actual 66 witness now has `CommanderBridge.randomCutSchedule_cost_and_tv` and should be included. Use the following five declared costs (in the same units): c_ex for one fixed-k exchange, c_L,c_R per local binary operation, c_cut for one sampled-size block cut (including its sampler, if appropriate), c_full per full-deck riffle. In a constant c_cut model the actual costs are

| witness | cost | sufficient TV budget |
|---|---|---|
| 43 | 3*c_ex+22*c_L+21*c_R | 0.000878582925824 |
| 32 | 3*c_ex+16*(c_L+c_R) | 0.000904836217753 |
| 66 | c_cut+33*(c_L+c_R) | 0.000817193563441 |
| 17 direct | 17*c_full | 0.000861710168073 |

These decimals are for display only: use the exact expressions from the pinned Lean arithmetic for comparisons. The 43 witness has a smaller stated budget than the 32 witness, so it is not automatically dominated on both cost AND bound (though at fixed epsilon and nonnegative costs its cost cannot be smaller). The 66 witness is strictly cheaper than 32 iff `3*c_ex > c_cut+17*(c_L+c_R)`; this is an elementary algebra lemma. If c_cut is a function of sampled k, distinguish worst-case versus expected cost and do not apply the constant declared-cost statement silently. No empirical timings were supplied. Treat costs as inputs; provide scenarios and break-even conditions, not a universal fastest protocol.

For the original fixed-three-exchange finite family, enumerate the chosen finite r,s domain and use the existing weighted optimizer theorem with `cost := fun (r,s) => 3*c_ex + r*c_L + s*c_R` (natural tick costs or exact rational rescaling). Filter using the exact certified budget and prove each accepted candidate's physical schedule theorem as already done. Include the full domain and feasibility counts, Pareto frontier (cost, certified TV upper bound), and argmin tie policy. The 66 and 17 witnesses can be compared with this certified family by extending the finite candidate list with tagged witnesses (or stable numeric IDs); if using the existing pair-only fold, encode index j as `(j,0)` and prove coverage/in-range once. Better only if convenient: generalize its existing proof to a type parameter, preserving its API. The spec then gives feasibility and no cheaper feasible candidate in this *explicit list*. Do not call four-witness comparison a global optimum or claim that the 66-riffle family is all possible random-cut schedules. Include a separate within-family report for bounded pre/post splits if using them as candidates: the physical pre-bound is `m/(4*2^r)+(N-m)/(4*2^s)`, post exact product TV plus it, so the fair bridge and terminal theorem give per-candidate soundness. No additional boundary combinatorics.

For the broader mixed exchange family in C7, reuse the reduced BL chain, not direct deck enumeration. `BernoulliLaplaceGeneral.transitionNumerator`, `transitionWeight` and `blStationary` are executable exact quantities; `BLRefinement.g4MacroIntertwining` connects them to the allocation model. For two piles start with colors equal to original ownership (left count m). Use state x=left-pile original-left-card count in [max(0,2*m-N),m]. At N=99,m=50 this is 1..50 inclusive. For a list of fixed k exchanges, initialize v[x]=indicator(x=m), update v_next[y]=sum_x v[x]*transitionWeight N m m k x y, and compare against blStationary. The transition numerator comes from choosing departing original-left/right cards and arriving ones; reuse it. Varying k changes only the matrix, not the state carrier or observation. The exact microscopic allocation residual equals the BL residual by initial singleton color fiber and the uniform-fiber lift at every step (section 3.3). The verified evaluator pattern in `BernoulliLaplaceSemantic` is a precedent: prove array/list index correspondence to semantic mass by induction on the step list, with valid-state interval and summation over reachable states; impossible states carry zero. Add terminal budget and costs from section 3. This gives a route to certify a bounded varying-k/e family if the original C7 gate demands it. Do not make this into an unbounded optimizer or reopen ProfileCount/A1.2; use the already proved two-color two-pile reduction. A bounded test with heterogeneous k on a small deck is a useful first end-to-end check. Keep existing certified family operational while completing broader gates. The accompanying Python checker verifies the four 99-card arithmetic witnesses and illustrative weighted choices; it is not a proof of optimum over every protocol.

## 7. Final reconciliation and release acceptance (L6)

After the physical execution and reset bridges land, stop generating new isolated lemma collections. Re-read the operator-confirmed contract and the original completion plan C0-C8/G0-G8; compare exact statements rather than headlines. The existing `docs/planning/2026-11-29-closure-acceptance-matrix.md` and `docs/agent_handoff.md` have stale progress text, including the §4.4 history. Consolidate the latest evidence there. Historical refuted conjectures may remain as clearly historical evidence; don't accidentally resurrect one as a goal.

Suggested closeout checklist (names in earlier sections are proposed where not landed):

| Gate | Evidence to require |
|---|---|
| L0 | manifest classifications, source attribution, actual rank/pull convention, correct physical cost assumptions |
| L1 | unconditional 43 and 32 joint actual-kernel cost+TV certificates for every deterministic start |
| L2 | lift isometry, pointwise contingency law, impossible zero, w_star shell identity, support bounds, physical actual finite pre/post and repeated-cut theorems with exact assumptions |
| L3 | label bijection, semantic Eulerian inversion, exact product TV, binary composition, 17 direct execution and cost, 32 execution |
| L4 | executable finite enumeration and selector, every certified candidate sound for its named kernel, exact domain/cost and reproducible frontier |
| L5 | unconditional `CommanderBridge.randomCutSchedule_cost_and_tv`, 68/66 comparison within its declared family, physical biased bound/report; no false full-rank target |
| G5 | feasible-table realization, stationary mass, literal arbitrary fixed-pair physical square and two-pile specialization, histogram quotient/lift |
| G6 | total local-pile pullback kernels, actual binary repetition, generic sequential perfect-reset identity, heterogeneous fixed-layout schedule and finite terminal certificate |
| G7 | actual ordered transfer position action, correct conditional law, arbitrary-length legal run, concrete example; no unjustified fiber-uniform assumption |
| G8 | generic position and histogram mixing theorems already landed; connect to physical schedule, cost and non-Commander example |
| L6 | all nondeferred original gates actually closed; compiled evidence, semantic/axiom audit, documentation and regression checks |

Do not turn optional sharper estimates, empirical cost fitting, arbitrary many-pile exact product arithmetic, or new research questions into blockers unless the original acceptance statement specifically calls for them. Conversely, do not treat a missing physical identification or a merely conditional theorem as complete. A counterexample to an auxiliary conjecture is resolved by correcting the conjecture, not requesting a new scope. If blocked on elaboration, checkpoint the precise error and switch to another ready obligation; return later.

### 7.1 Canonical builds

`Shufflemath.lean` currently lacks `DirectBaseline` and `ThreePileExample`; `dev/verify_next_phase.sh` includes ThreePileExample but not DirectBaseline. Add the missing explicit imports/targets. `FinsetFiberCount` is also absent from the explicit root/verify lists: check its transitive import coverage and the original G0 explicit-build requirement. Add an explicit canonical target rather than relying on accidental transitive inclusion if it is intended to be public. Include all new closure modules in the root and verification script. Do not import probes or ProfileCount. Run `lake build` and the standard `dev/verify_next_phase.sh`; if possible perform a clean canonical build, keeping the pinned dependencies. Run the repository Python tests (79 passed in the review snapshot) and existing independent exact math tests, including `check_new_math.py` and the previous useful regression scripts. Run the new script in this overlay. Record actual commands, exit codes and commit identifiers, not just a count of tests.

### 7.2 Semantic and trust audit

Use `lake env lean` on an audit module importing the canonical library with `#print axioms` for the fully qualified final theorem names. Audit the actual operational certificates, general physical exchange square, local binary composition, generic reset and mixed schedule certificate, changing-capacity run, allocation/histogram mixing, and weighted selection soundness; not only the earlier three headline theorems. Compare with the reviewed existing axiom baseline. `propext`, `Classical.choice`, `Quot.sound` may be expected; if existing arithmetic certificates use `native_decide`, record its precise trust dependency and the small scalar input being checked. Do not conflate a scalar exact arithmetic decision with enumerating Deck 99. No new unreviewed axioms, `sorryAx`, placeholder kernels, or hypotheses that assert the conclusion. Audit the transitive statements, not just grepping for `sorry` (comments and excluded scratch files are different). Inspect quantified inputs and orientation, declared physical sampling spaces, repeated action lists, cost units, and all initial-law assumptions. In particular inspect that the 66 theorem is now unconditional and the new G6 theorem denotes repeated physical pullback binary actions. Use `#print`/`#check` in minimal scratch files rather than guessing names or repeatedly running the same failing tactic.

Refresh documentation with a short current theorem map and pointers to historical guides, no lengthy progress diary in the active task queue. Preserve useful exact regression scripts and prior attribution. The final report should distinguish theorem, exact computation, and modeling assumptions. Do not claim a new mathematical result is novel without a literature assessment. The final completion event belongs after this acceptance matrix has actual canonical theorem names and build evidence for every required nonexcluded item, not after the next single proof milestone.
