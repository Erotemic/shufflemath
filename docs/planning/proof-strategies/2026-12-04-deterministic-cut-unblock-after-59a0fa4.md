# Deterministic-cut proof recovery at 59a0fa41de4e

This is a constructive handoff, **not a new goal, an acceptance revision, or a deferral**. The repository-wide completion contract and operator-owned acceptance fixtures remain binding. Work on main. The paused R1 proof has a concrete route using existing theorems. These Lean snippets are proof drafts, not compiler-verified changes. No production file or operator acceptance file is modified by this overlay. The executable checker is independent of production implementations.

## 0. What is already present

At 59a0fa4, `Shufflemath/FiniteDeck/FiberTransposition.lean` contains `fixedPositionSwap_afterReset_obs_square`. `DeterministicFixedCut.lean` contains `deterministic99MinimalList`, its exact list specification and its cost theorem. Do not redo these proofs. `physicalRiffleList_execution`, `physicalPileProtocol_tv_le_telescopeBound_powerTwo`, `pileIdealProtocol_eq_reset`, `kernelOfCosted_append`, and `TerminalReset.ideal3_anyDeck_tv_le_q3` are present. The independent Python acceptance suite passed 11/11 checks against the snapshot. The current stopping obstruction is not a new probability theorem: it is the identification of the canonical contiguous-cut ideal reference with the already-certified Commander three-round ideal reference.

The old `deterministicCutProtocol` and `deterministic99_minimal_protocol_cost` still describe all cuts first and substitute a cut for a riffle. They are NOT a valid execution model. Use the canonical list. Remove or repair misleading legacy exports/documentation and their downstream references; do not break callers without replacing them. The archived tree does not include the separately mentioned `docs/standards/semantic-acceptance-bar.md`; consult the actual live file if present. Nothing here relaxes that file or the supplied operator consumer.

## 1. The entire mathematical proof in four identities

Use execution-order composition `K ; J := FiniteKernel.comp K J`. Let `P = twoPilePartition 99 50`, `hP = twoPilePartition_isPartition 99 50 (by decide)`, `O = obsAlloc P hP`, `H = sourceIdealResetKernel P hP`, `D = deterministicFixedCutKernel99 25 ...`, `Q A = fixedPairKernel A 0 1 25 ...` (allocation-valued), `M = CommanderMembershipKernels.membership`, `U = CommanderMembershipKernels.localLift`, and `E = CommanderPhysicalExchange.rawExchangeMembership` (deck-to-membership). In the proof keep the distribution carriers distinct.

Prove:

1. `H ; D ; deterministic O = deterministic O ; Q` (concrete contiguous refinement of the landed square).
2. `H = TerminalReset.H = deterministic M ; U` (the two observations have the same fibers) and `H ; D ; deterministic M = E` (transport allocation exchange to the already-proved membership kernel).
3. `H ; D ; H = TerminalReset.L`, by composition with `U` and `TerminalReset.L_eq_idealFullRound`. This implies `H ; D ; H ; D ; H ; D ; H = L ; L ; L` because `H ; H = H`. There is no new mixing calculation: use `TerminalReset.ideal3_anyDeck_tv_le_q3`.
4. Each actual phase `F_t = physicalPileProtocol ... (fun i => 2 ^ t i) ...` is within the per-phase collision budget of H for **any** incoming law. Same-cut applications contract TV. Telescope the four errors, add q3 by triangle inequality, and rewrite the actual action list using its existing execution lemmas.

The proof is not claiming that D equals a random swap, that a deterministic cut preserves the initial allocation, that an arbitrary law has uniform membership, or that a single fixed cut mixes. Only the reset/cut/reset composite agrees with the uniform-subset-exchange/reset composite. `TerminalReset.H` and `TerminalReset.L` are actual position-action kernels, not constant-output kernels. This distinction is critical.

## 2. Contiguous refinement: prove equality of OBSERVATIONS, not permutations

`physicalSwapEquiv P hP i j k hij z` uses `matchingEquiv`, a choice of a bijection of the selected position sets. It need not be the arithmetic pairing `x -> x+k` used by `twoPileSwap`. Trying to prove equality of these two permutations is an invalid target. They have the same effect on allocation, and nothing stronger is needed.

First build the actual two selected position sets for arbitrary legal N,m,k:

```lean
-- Within Shufflemath.FiniteDeck. Add as production lemmas in an appropriate
-- module downstream of FiberTransposition and DeterministicFixedCut.
-- These are drafts, not a precompiled file.
noncomputable def contiguousPicks (N m k : Nat) (hm : m ≤ N)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    physicalPick (twoPilePartition N m) 0 k ×
      physicalPick (twoPilePartition N m) 1 k := by
  classical
  let U : Finset (Fin N) := Finset.univ.filter (fun v => m-k ≤ v.val ∧ v.val < m)
  let V : Finset (Fin N) := Finset.univ.filter (fun v => m ≤ v.val ∧ v.val < m+k)
  refine (⟨U, ?_⟩, ⟨V, ?_⟩)
  · apply Finset.mem_powersetCard.mpr
    constructor
    · intro v hv
      have hh := (Finset.mem_filter.mp hv).2
      exact (twoPilePartition_mem_zero N m hm v).2 hh.2
    · dsimp only [U]
      rw [card_univ_filter_val_interval N (m-k) m (by omega)]
      omega
  · apply Finset.mem_powersetCard.mpr
    constructor
    · intro v hv
      have hh := (Finset.mem_filter.mp hv).2
      exact (twoPilePartition_mem_one N m hm v).2 hh.1
    · dsimp only [V]
      rw [card_univ_filter_val_interval N m (m+k) (by omega)]
      omega
```

If `Finset.mem_filter.mp hv` does not elaborate through U/V, introduce an explicitly typed `change v ∈ Finset.univ.filter ... at hv`. The interval cardinality theorem lives in `Redistribution.lean`; no evaluation of permutations or large powersets is involved. Make two small simp lemmas for membership in the two `.val` sets of `contiguousPicks` (unfold only this definition and use `Finset.mem_filter`). Handle `k=0` without a special branch: both sets are empty.

**Intermediate target** for every v : Fin N:

```lean
pileOwner P hP ((twoPileSwap N m k hm hk0 hk1).symm v) =
  pileOwner P hP ((physicalSwapEquiv P hP 0 1 k (by decide) z).symm v)
```

Here P,hP,z are the above local abbreviations with the generic N,m,k. Rewrite the two inverse applications using `twoPileSwap_symm_eq` and `physicalSwapEquiv_symm_apply`. Split by membership in the lower and upper intervals. In the lower interval, both resulting positions are in P 1; in the upper interval both are in P 0; outside both positions equal v. Use `twoPileSwap_blockA_val`, `twoPileSwap_blockB_val`, `twoPileSwap_of_else`; `physicalSwapEquiv_apply`, `physicalSwapMap_eq_U`, `physicalSwapMap_eq_V`, `physicalSwapMap_eq_outside`; and the selected element's `.property` in the destination subtype. For both sides, derive the same owner using `(pileOwner_iff P hP _ 1).2` or `(pileOwner_iff P hP _ 0).2`. Obtain partition membership via `twoPilePartition_mem_zero`/`one`. All remaining index arithmetic is `omega`. This is three cases over a single position, not over decks.

Then prove for every deck d:

```lean
obsAlloc P hP (fixedCutDeck hm hk0 hk1 d) =
  obsAlloc P hP ((physicalSwapEquiv P hP 0 1 k (by decide) z).trans d)
```

Use `apply Subtype.ext; funext x`, `Equiv.symm_trans_apply` (or the existing `dest_owner` lemma instantiated at `d.symm x`) and the preceding owner equality at `d.symm x`. Do not assume forward-map orientation silently; both swaps are involutions, so their inverses obey the same interval/owner classification.

**Kernel-level consequence:** `(D ; deterministic O) = (D' ; deterministic O)` where D' is the arbitrary-matching deterministic swap at z. Prove `funext d`, change to `FiniteKernel.apply (Dist.pointMass ...) (FiniteKernel.deterministic O)` and `rw [FiniteKernel.apply_pointMass]`; rewrite pointwise observation equality. Then compose with H on the left and reassociate. The RHS of the landed `fixedPositionSwap_afterReset_obs_square P hP 0 1 k ... z` gives exactly the required concrete contiguous square. Supply the `k ≤ (P i).card` proofs with `twoPilePartition_card` and the legal k hypotheses. Export the generic result (not just Commander) and the concrete 99/50/25 specialization.

No dependence on `matchingEquiv` beyond its input/output sets is necessary. If the chosen-matching proof stalls, the alternative is to use `twoPile_obsAlloc_zero_card_eq_startCards_sdiff_union` and `twoPile_obsAlloc_one_card_eq_selected_union_sdiff`, rewrite the two selected sets as the images of U,V (see the proof of `twoPile_leftSelected_card`), then use `fixedPairOwner_filter_i`/`j` and `mapPick_positionCardPick` to show both pile sets agree.

## 3. Connect the allocation observation to the existing Commander kernel

Use `allocationForgetMembership` and `forget_obsAlloc` from `CommanderBridge.lean`. Fix P,hP at 99/50 and set `f = allocationForgetMembership (by decide : 50 ≤ 99)`. Then `f (O d) = M d`. Prove that f is injective. For two piles, the right pile is the complement of the left, so the left set determines the whole owner function. A generic auxiliary lemma is:

```lean
-- n : Fin 2 → Nat, A B : Allocation N 2 n
-- h : pileCard A 0 = pileCard B 0
-- goal: A = B
  apply Subtype.ext
  funext x
  have hmem : x ∈ pileCard A 0 ↔ x ∈ pileCard B 0 := by rw [h]
  have hz : A.val x = 0 ↔ B.val x = 0 := by
    simpa only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  -- either value is 0 or 1; only the two equal cases satisfy hz.
  -- `fin_cases` on the two owner values, or prove both nonzero imply 1
  -- with Fin.eq_of_val_eq / omega, then use hz.
```

In f's injectivity proof, use `congrArg Subtype.val` on `f A = f B` to get h. This small lemma is useful for the next two steps. It is not necessary to construct a full equivalence of the allocation carrier with membership or transport its Fintype instance.

### 3a. Reset equality

`H = TerminalReset.H` is just equality of uniform conditional laws. Use `TerminalReset.H_eq_idealLocalReset`; the RHS is `comp (deterministic M) localLift`. For every d,e, `O e = O d ↔ M e = M d` follows from f's injectivity and `forget_obsAlloc`. In the mass formula for both reset rows, the equality predicates are therefore equivalent and their fiber sets are equal (`Finset.ext`, `simp only [FiberDisintegration.fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]`, the iff). At the row level:

```lean
-- change RHS row to apply (pointMass (M d)) localLift
-- rw [FiniteKernel.apply_pointMass]
-- ext e
-- change Dist.mass (FiberDisintegration.fiberLaw O ... (O d)) e =
--        Dist.mass (CommanderMembershipKernels.localLift (M d)) e
-- rw [FiberDisintegration.fiberLaw_mass,
--     CommanderMembershipKernels.localLift_mass, hiff e, hset]
```

`hset` is `fiberSet O (O d) = fiberSet M (M d)`, not an equality of subtype carriers. This avoids constructing any 99! permutation equivalence or changing probability-law instances. The proposition compares rows at all d, not only uniform starts.

### 3b. Uniform subset-exchange pushforward

Target, for all d:

```lean
(fixedPairKernel (O d) 0 1 25 hij hk0 hk1).map f =
    CommanderPhysicalExchange.rawExchangeMembership d
```

This is a range/count argument, not a new binomial convolution. Let `A = O d`, `g z = f (fixedPairAlloc A 0 1 25 hij z)` on the allocation pick-pair domain `Pick (P 0).card 25 × Pick (P 1).card 25`. Let `b = choiceImage d` on `CommanderPhysicalExchange.exchangeChoice` (defined in namespace `Shufflemath`, `Gate6Row.lean`). Both maps are injective: g by `fixedPairAlloc_injective` followed by f's injectivity; b by `choiceImage_injective`.

Let S = `pileCard A 0`, U = `mapPick A 0 z.1`, V = `mapPick A 1 z.2`. By `fixedPairOwner_filter_i`, the target membership T of g z is `(S \ U) ∪ V`. By `mapPick_subset` and `pileCard_disjoint A hij`, U is a subset of S and V is disjoint from S. Consequently `S \ T = U` and `T \ S = V` (two `Finset.ext` proofs with `Finset.mem_sdiff`, `Finset.mem_union`, subset and disjointness). By `mapPick_card`, both differences have card 25. Rewrite S as `(M d).val` with `forget_obsAlloc`. Thus g z belongs to `reachable25 (M d)` (unfold `reachable25`, `FiniteDeck.ReachSet`, then simplify only membership in `univ.filter`).

Both choice domain sizes are `Nat.choose 50 25 * Nat.choose 49 25`. For g, use `Fintype.card_prod`, `Pick.card`, and `twoPilePartition_card`; for b use `choice_card_nat`. The reach-set card is the same by `choice_card_reachable` or `FiniteDeck.subsetExchangeCount`. Hence use

```lean
range_iff_mem_of_card_eq g (reachable25 (M d)) hg hinclusion hcard y
choice_range d y
```

for every y to get equal support ranges. Then unfold `fixedPairKernel` only as far as the uniform law on its pick type, rewrite `Convexity.StdSimplex.map_map`, and use `rawExchangeMembership`/`choiceImage` to expose the second map. Apply `GSR.map_injective_uniform_mass` to each map (with its own domain), then the equal cardinality and equal ranges. In both `GSR.uniformDist` calls use explicit `Nonempty` instances when necessary: `fixedPair_nonempty A 0 1 25 hij hk0 hk1` and the existing instance for `exchangeChoice`. `uniform_same_image` in `Gate6K1Bridges` assumes a common domain, so don't try to use it without first transporting one domain by an equivalence. The mass formula works directly for different domains. Alternatively transport by `Fintype.equivOfCardEq` and use `GSR.map_bijective_uniformDist`.

No need to prove equality of literal random position permutations under two distinct canonical pairings. The membership row equality is precisely the intended refinement.

## 4. Assemble the ideal leg using kernel algebra

Compose the contiguous observation square with `deterministic f` on the right. The observation factors as `M = f ∘ O` by `forget_obsAlloc`, and the RHS rows are the equality in §3b. This proves:

```lean
FiniteKernel.comp (FiniteKernel.comp H D)
    (FiniteKernel.deterministic CommanderMembershipKernels.membership) =
  CommanderPhysicalExchange.rawExchangeMembership
```

If simplifying the kernel expression is slow, prove it rowwise: `congrArg (fun K => K d)` on the square, then `congrArg (fun μ => μ.map f)`. Convert deterministic applications to maps with `GSR.apply_deterministic`, then `Convexity.StdSimplex.map_map`; use `forget_obsAlloc` pointwise.

Now with `Mker := FiniteKernel.deterministic M`, `U := localLift` and `E := rawExchangeMembership`, we have `H = comp Mker U`, `comp (comp H D) Mker = E` and `TerminalReset.L = comp E U` (`TerminalReset.L_eq_idealFullRound`, definition `idealFullRound`). The algebra is:

```lean
-- hH : H = FiniteKernel.comp Mker U
-- hSquare : FiniteKernel.comp (FiniteKernel.comp H D) Mker = E
-- hL : TerminalReset.L = FiniteKernel.comp E U
have hHDH : FiniteKernel.comp (FiniteKernel.comp H D) H = TerminalReset.L := by
  calc
    _ = FiniteKernel.comp (FiniteKernel.comp H D) (FiniteKernel.comp Mker U) :=
      congrArg (FiniteKernel.comp (FiniteKernel.comp H D)) hH
    _ = FiniteKernel.comp (FiniteKernel.comp (FiniteKernel.comp H D) Mker) U :=
      (FiniteKernel.comp_assoc _ _ _).symm
    _ = FiniteKernel.comp E U := by rw [hSquare]
    _ = _ := hL.symm
```

Also `comp H H = H`: rewrite `H = comp Mker U` and use `localLift_preserves_membership : comp U Mker = identity`, `comp_assoc`, `comp_id_left/right`. Or use `sourceIdealResetKernel_idempotent` on `pointMass d` and `apply_pointMass` rowwise. Generalize the observation square to the full reset lift as `H ; D ; H = Oker ; Q ; fiberLaw O` for all legal two-pile parameters. This is the deck-level Q identity missing from the original roadmap; the Commander specialization is §4's equality with L. Both should be exported.

For the repeated ideal schedule, avoid an induction on 187 binary actions. It has seven ideal macro steps, H,D,H,D,H,D,H. A short kernel equality proof can use the following helper, generic in the state type. This is a precise target and a draft proof:

```lean
-- comp is in execution order.
-- L = H;D;H, H;H = H.
theorem resetCut_three {X : Type*} (H D L : FiniteKernel X X)
    (hid : FiniteKernel.comp H H = H)
    (hstep : FiniteKernel.comp (FiniteKernel.comp H D) H = L) :
    FiniteKernel.comp H (FiniteKernel.comp D (FiniteKernel.comp H
      (FiniteKernel.comp D (FiniteKernel.comp H (FiniteKernel.comp D H))))) =
      FiniteKernel.comp L (FiniteKernel.comp L L) := by
  -- The reverse direction is easier: replace L by H;D;H and combine
  -- the two adjacent H;H factors using associativity. Use two local
  -- lemmas rather than global simp on all concrete kernel definitions.
  have hh (K : FiniteKernel X X) :
      FiniteKernel.comp H (FiniteKernel.comp H K) = FiniteKernel.comp H K := by
    rw [← FiniteKernel.comp_assoc, hid]
  symm
  rw [← hstep]
  simp only [FiniteKernel.comp_assoc, hh]
```

Check this in a scratch module with abstract kernels before specializing (if `rw` substitutes only one occurrence, use `simp only [← hstep]` then `simp only [FiniteKernel.comp_assoc, hh]`). The expression is finite and purely algebraic. Another reliable route is law-level:

- `apply (apply (apply μ H) D) H = apply μ L` via two uses of `apply_comp` and `hHDH`.
- The output of the triple ends in H, so it is H-fixed by `hid`.
- Therefore another D,H pair equals another L step: insert H before D using the H-fixed equality and use the triple identity. Repeat once.

`FiniteKernel.run_succ` unfolds the 3-round `run L 3 μ` to three successive applications; `FiniteKernel.apply_comp` relates that to the macro-kernel expression. Apply `TerminalReset.ideal3_anyDeck_tv_le_q3 d` directly. Do not reprove q3 or weaken the start to a uniform start. For an arbitrary initial law, use the same ideal-kernel equality (already all rows), and, if a uniform q3 bound for all mixtures is needed, `apply_tv_of_row_bound` against the constant uniform-row kernel, since every point-mass row has TV ≤ q3. Prove the application of the constant-row kernel is uniform using mass normalization or the existing constant-kernel lemmas. Keep the consumer's deterministic-start conclusion exactly as written.

## 5. Identify each actual phase, then telescope at PHASE granularity

`twoPileCap99` uses `i.val = 0`, whereas `twoPilePartition 99 50` uses `i = 0`. Do not let the different presentation of the same capacities cause an unnecessary carrier-cast problem. Establish the function equality by `funext i; fin_cases i <;> rfl` (or `simp [twoPileCap99]` with concrete indices). Let `n := fun i : Fin 2 => if i = 0 then 50 else 99-50`. Use `pileIdealProtocol_eq_reset 99 2 n (twoPilePartition_sum 99 50 ...)` and the definition of `twoPilePartition`. Transport the equality along `twoPileCap99 = n` with proof irrelevance. If a dependent `rw` fails on the sum proof, use an auxiliary lemma parameterized by two capacity functions and their equality; `subst` the variable in that auxiliary lemma. The common codomain is always `FiniteKernel (Deck 99) (Deck 99)`, independent of capacities. A dependent pair `⟨n,hsum⟩ : {n : Fin 2 → Nat // (∑ i, n i) = 99}` and `congrArg` of the kernel-valued function is also safe. Do NOT evaluate `blockCap` over the deck-permutation universe. This proves:

```lean
pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum = H
```

Define local abbreviations `F t := physicalPileProtocol 99 2 twoPileCap99 twoPileCap99_sum (fun i => 2 ^ t i) (fun i => by positivity)` and `D` as in §1. For `t = minimalPhaseCounts` and `t = finalPhaseCounts`, `physicalRiffleList_execution` identifies the respective costed phase list with F t, for arbitrary nonnegative declared costs. Combine `kernelOfCosted_append` repeatedly, `ProtocolCertificate.kernelOfCosted_cons/nil`, and `FiniteKernel.comp_id_right` to prove the actual canonical list is exactly the seven-macro-step kernel `F t ; D ; F t ; D ; F t ; D ; F tFinal`. Prefer `simp only` with those lemmas and `deterministic99MinimalList_spec`; keep `physicalRiffleList` itself opaque. Thus costs do not influence the execution kernel. Prove this for all `c`, `hc`, `cCut`, `hCut` as in the consumer.

For each phase at any law μ use the existing theorem

```lean
physicalPileProtocol_tv_le_telescopeBound_powerTwo
  99 2 twoPileCap99 twoPileCap99_sum t μ
```

and rewrite its ideal kernel by the preceding equality. Its RHS is `pileTelescopeBound 2 twoPileCap99 (fun i => 2^t i)`. Prove the scalar equality with `phaseCollisionBudget (t 0) (t 1)` by the two-term list sum (`List.finRange 2 = [0,1]`, `norm_num [pileTelescopeBound, twoPileCap99, phaseCollisionBudget, Nat.choose_two_right]`; for symbolic t use `simp only` for the list/map and explicitly calculate `Nat.choose 50 2 = 1225`, `Nat.choose 49 2 = 1176`). Both sides are rational, not floating point. No permutation enumeration.

### Small reusable perturbation lemma

The following generic lemma removes the need to manipulate the existing weighted telescope's row maxima or Dobrushin coefficients. It is valid for arbitrary finite state space and different incoming actual/ideal laws:

```lean
theorem advance_tv_le {X : Type*} [Fintype X] [DecidableEq X]
    (μ ν : Dist X) (F H : FiniteKernel X X) (ε : Rat)
    (h : Dist.tv (FiniteKernel.apply ν F) (FiniteKernel.apply ν H) ≤ ε) :
    Dist.tv (FiniteKernel.apply μ F) (FiniteKernel.apply ν H) ≤
      Dist.tv μ ν + ε := by
  have hc := Dist.kernel_contraction F μ ν
  have ht := Dist.tv_triangle (FiniteKernel.apply μ F)
    (FiniteKernel.apply ν F) (FiniteKernel.apply ν H)
  exact ht.trans (add_le_add hc h)
```

For a shared cut D use just `Dist.kernel_contraction D μ ν`, with zero additional error. This argument requires the phase bound at the **ideal incoming law** (or the actual law with the triangle order changed). It is why the existing arbitrary-law theorem is so valuable.

Option A: define the actual and ideal laws after each of the seven macro steps, using `let` rather than fully unfolding composition. Start both at μ. Apply `advance_tv_le` for the four F/H pairs and `kernel_contraction` for the three D/D pairs. Chain the inequalities using `add_le_add_right`; the resulting bound is `3*phaseCollisionBudget 24 23 + phaseCollisionBudget 23 23`. The ideal incoming law at each phase is not assumed uniform.

Option B: use a generic induction on a list of `(actualKernel, idealKernel, ε)` triples with the row-law assumption `∀ step ∈ steps, ∀ μ, TV(apply μ step.actual, apply μ step.ideal) ≤ step.ε`. For the head, telescope via the triangle inequality, contract the entire shared tail, and use the IH for the ideal-headed law. Or carry the running actual/ideal distance and use `advance_tv_le` for each step. The explicit four-phase proof is sufficient; don't get distracted generalizing a working short argument.

## 6. Final export: cost and TV of the SAME list

Prove a separate law-level theorem `deterministic99MinimalList_tv_le_fourPhaseCutBudget` about `FiniteKernel.apply (Dist.pointMass d) (ProtocolCertificate.kernelOfCosted (deterministic99MinimalList c hc cCut hCut))` versus `GSR.uniformDist (Deck 99)` with RHS `fourPhaseCutBudget fourPhaseMinimalSchedule`. Apply triangle inequality with ideal macro law, §4 q3 and §5 phase budget; use `fourPhaseMinimalSchedule_map` and `ring`/`linarith` for the scalar rearrangement. Independently checked values:

- q3 = 0.0000257596683780471;
- four-phase collision sum = 0.000925838947296143;
- total = 0.000951598615674190 < 0.001;
- slack = 0.0000484013843258103.

Then the exact consumer export is simply:

```lean
theorem deterministic99MinimalList_cost_and_tv
    (d : Deck 99) (c : Fin 2 → Rat) (hc : ∀ i, 0 ≤ c i)
    (cCut : Rat) (hCut : 0 ≤ cCut) :
    CostedKernel.protocolCost (deterministic99MinimalList c hc cCut hCut) =
      95 * c 0 + 92 * c 1 + 3 * cCut ∧
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
      (ProtocolCertificate.kernelOfCosted (deterministic99MinimalList c hc cCut hCut)))
      (GSR.uniformDist (Deck 99)) < 1 / 1000 := by
  exact ⟨deterministic99MinimalList_cost c hc cCut hCut,
    lt_of_le_of_lt (deterministic99MinimalList_tv_le_fourPhaseCutBudget d c hc cCut hCut)
      fourPhaseCutBudget_minimal_lt_thousandth⟩
```

No cost-specific kernel substitution or alternate schedule is permitted. The same assembly applies to the 188-riffle balanced schedule with its own actual costed list and arithmetic budget. For the broader R1 repeated-list requirement, prove `H ; D_k ; Oker = Oker ; Q_k` for arbitrary legal k as in §2, then the full ideal-list allocation law via induction (the generic `H = Oker ; fiberLaw O` and `fiberLaw_recovers` suffice). Arbitrary finite physical phases are the same perturbation telescope. A one-cut two-phase bound is `TV(actual F1 D F2, ideal H D H) ≤ B1+B2`, and against uniform add the TV of the single-exchange allocation law, NOT q3. This covers the repeated-cut contract without extrapolating a three-round constant to an arbitrary cut list.

## 7. Execution order and verification

1. Land contiguous picks and owner classification, then the concrete observation square. Use `lean_goal` and exact diagnostics for the small cases; do not unfold the full finite distribution definitions to solve an owner equality.
2. Land f injectivity and reset equality. Prove the membership pushforward via support counts. Use explicit intermediate theorem types and `#check` on the named lemmas before attempting long tactic scripts.
3. Land `H;D;H = L`, repeated composition and the q3 ideal leg. This part should reduce to abstract associativity and existing theorems. Verify the one-round equality independent of numerical TV.
4. Land phase execution equality and four-phase discrepancy. Export the exact consumer theorem, audit its expanded statement and dependencies. Reuse `deterministic99MinimalList_cost` unchanged.
5. If imports would create a cycle (e.g. FiberTransposition imports IdealResetCut, which imports DeterministicFixedCut), put the new theorems in a downstream leaf `DeterministicCutCertificate.lean` importing `FiberTransposition`, `TerminalCertificate`, `TerminalReset`, and `CommanderBridge`. Export at `Shufflemath.FiniteDeck`, wire the aggregator and verification gate. Do not put a cyclic import into DeterministicFixedCut.lean.
6. Run the independent checker in this overlay and the actual operator consumer. Inspect all required generic contiguous/two-phase/list evidence, not just consumer compilation. Run the full repository gate and continue the entire repository goal; passing this one witness is not a completion event. The earlier independent acceptance tests passing is positive but not sufficient: e.g. `mixedCertifiedBudget` now computes the true feasibility predicate but still needs a production semantic theorem connecting the reduced executable budget to actual physical mixed-size schedules. Finish all remaining binding rows.

```bash
python3 dev/inkling-hints/2026-12-04-deterministic-cut/check_reset_cut.py
lake build Shufflemath
lake env lean dev/operator_acceptance/DeterministicContract.lean
bash dev/operator_acceptance/run.sh
```

The independent checker enumerates literal named-card position orders and subset exchanges on small decks, including asymmetric, empty-pile and zero/full legal exchanges. It checks 772 exact observation rows, 540 literal full-deck H-D-H versus S-H rows, and 772 repeated three-round laws. It also recomputes q3 from an integer reduced-state recurrence at N=99 and exactly matches the existing rational Lean constant. It does not import the repository's evaluator and does not certify a Lean proof. The draft snippets need to be elaborated and repaired on the VM with Lean 4.34.0. Use the existing source's actual names/signatures and preserve the operator-owned tests. Pausing for a proof obstacle alone is not completion; if this approach encounters a specific elaboration issue, retain the verified mathematical target, try another proof representation, work on independent outstanding obligations and return to it.
