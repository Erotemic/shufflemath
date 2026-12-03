# Bounded closure: operational bridges and mixed-size optimization

Review baseline: `473850ddb837`. This is a proof-assistance document, not an
amendment to the operator's five-deliverable closure contract. Reconcile with
HEAD and skip landed work. The operator accepted Q1, Q3, Q4 and chose Q2(b)
(variable counts and sizes, genuinely mixed-k lists, certified finite family).
Do not reopen the settled pullback orientation, ProfileCount/A1.2, or refuted
full-rank TV conjecture. Use the standing autonomous execution policy. These
proof sketches were not compiled; the independent Python oracle was executed.

## 0. Resume here, not at the old G1-G8 roadmap

Changes since 41eec500: `64f1cd0` wires DirectBaseline into aggregator/gate;
`8764d46` fixes biased zero-mass fallback, pullback naming, and tests;
`c5162dd` proves `pileIdealProtocol_eq_reset`; three later commits record
that proof and audit. The local `tests/` suite passes 84 tests, 2564 subtests.
Do not repeat the support-family induction. Existing review records report
trio-only axioms for the ideal reset. The archived GLLA state is older than
this work: it is NOT a reliable indication of the live goal state.

Recommended order (independent modules can be worked on when blocked):

1. General terminal certificate (section 1), then six-card witness (section 2).
2. Biased physical projection (section 3): short, independent, nearly all
   source-specific transport lemmas exist already.
3. Literal fixed-pair position-swap observation and list composition (section 4).
4. Mixed-k reduction and executable selection (section 5). Reuse G4, not a new
   combinatorial derivation. A working arithmetic implementation is supplied.
5. Integrate the report and one final canonical verification/audit (section 6).

Do not spend another phase producing documentation-only audits while tasks 1-4
remain open. Use Lean LSP `lean_goal` at the exact failure location, `lean_local_search`
for lemma discovery, and `lean_multi_attempt` for a few distinct tactic alternatives.
Use exact source, not compressed theorem signatures when editing. For a failed
rewrite, isolate an equality with explicit types, prove it in a scratch lemma,
then rewrite by that equality. If two substantively different attempts fail,
save the exact obstruction and advance another independent obligation. Never
stop the goal solely because a tactic is difficult. Lake remains the final gate.

## 1. Close generic terminal bound immediately

All the substantial math is present in `PhysicalProtocol.lean`,
`IdealResetBridge.lean`, and `FiberResetKernel.lean`. Let

```
P := blockCap N p n
hP := blockIsPartition N p n hsum
O := obsAlloc P hP
F := physicalPileProtocol N p n hsum (fun i => 2 ^ t i) (fun i => by positivity)
H := pileIdealProtocol N p n hsum
U := GSR.uniformDist (Deck N)
```

For every `μ : Dist (Deck N)`, the target theorem is

```
Dist.tv (FiniteKernel.apply μ F) U ≤
  pileTelescopeBound p n (fun i => 2 ^ t i) +
    Dist.tv (μ.map O) (FiberDisintegration.marginalLaw O)
```

Use the marginalLaw version first. This avoids *all* dependent capacity
transport. A small new module importing PhysicalProtocol + IdealResetBridge
should suffice. Proof skeleton (names of local variables schematic):

```lean
have hfirst := physicalPileProtocol_tv_le_telescopeBound_powerTwo N p n hsum t μ
have hsecond : Dist.tv (FiniteKernel.apply μ H) U =
    Dist.tv (μ.map O) (FiberDisintegration.marginalLaw O) := by
  dsimp only [H, U, O, P, hP]
  rw [pileIdealProtocol_eq_reset N p n hsum]
  exact apply_sourceIdealResetKernel_tv_eq_marginal_tv N p
    (blockCap N p n) (blockIsPartition N p n hsum) μ
calc
  Dist.tv (FiniteKernel.apply μ F) U ≤
      Dist.tv (FiniteKernel.apply μ F) (FiniteKernel.apply μ H) +
        Dist.tv (FiniteKernel.apply μ H) U := Dist.tv_triangle _ _ _
  _ ≤ _ := by rw [hsecond]; exact add_le_add_right hfirst _
```

If `dsimp` tries to reduce expensive definitions, avoid local `let` binders in
that proof and write the two long expressions explicitly. Do NOT unfold
`pileCompKernels`, `sourceIdealResetKernel`, `Dist.tv`, or deck Fintype.
The existing `pileTelescopeBound` is the sum of `choose(n i,2)/(2^t i)`;
expose this only in a separate scalar corollary. Empty and singleton piles
and zero riffles are already supported by PhysicalProtocol.

Uniform target: `marginalLaw O` is `U.map O` by extensionality and
`Dist.map_mass_eq_univ_fiber`, `GSR.uniformDist` mass formula, and
`FiberDisintegration.marginalLaw_mass`. Check for an existing equality first
(e.g. `CommanderBridge.uniformDeck_map_eq_marginalLaw` is the specialized
version). Then `uniformDeck_pushforward_eq_uniformAlloc_isPartition` from
AllocationProjection identifies the allocation target. Prefer using the
partition-card capacity carrier `fun i => (P i).card` in the core theorem.
If the final user API needs `n`, use `allocationEquiv`, `castDist_tv`,
`uniformAlloc_castDist` from PositionSwapCommute. Do not rewrite `n` under
large dependent terms. Prove the equality once via the explicit equivalence.

Costed form: use `physicalRiffleList_execution` to replace `F` by
`ProtocolCertificate.kernelOfCosted (physicalRiffleList ... t c hc)`, and
`physicalRiffleList_cost` for the sum of the declared costs. Prefix this list
by arbitrary costed operations `pre`. Prove once

```
kernelOfCosted (pre ++ post) = comp (kernelOfCosted pre) (kernelOfCosted post)
```

by list induction, `kernelOfCosted_nil`, `kernelOfCosted_cons`, `comp_id_left`,
`comp_assoc` (search for existing `compList` append lemmas first). Apply the
terminal theorem to `apply μ (kernelOfCosted pre)`. Use
`FiniteKernel.apply_comp` and `CostedKernel.protocolCost_append`. This is the
full arbitrary-initial-law terminal certificate even before the prefix has a
reduced model. Section 4 supplies the reduced observation of the prefix.

## 2. Six-card, three-pile physical costed witness

Do this as soon as section 1 lands. Use `n : Fin 3 → Nat := fun _ => 2`,
`N=6`, `hsum` by simp/norm_num, `t := fun _ => 14`. Define the real list:

```
List.replicate 80 ⟨positionSwapKernel (N := 6) (by decide), c_swap, hc⟩ ++
  physicalRiffleList 6 3 n hsum t c hcLocal
```

`positionSwapKernel` samples an ordered pair with replacement, INCLUDING
same-position no-ops. Do not substitute a distinct-only transposition.
The `compList` of a replicated kernel is `compPow`; prove a short general
lemma by induction if necessary, using compPow_succ / comp_assoc or reuse
`compList_schedule` from RiffleSchedule. Then `run_compPow` gives the deck law
before the terminal riffles. Bound its allocation TV using
`positionSwapKernel_obsAlloc_run_eq` and `swapKernel_tv_run_le_min_ofAlloc`
(the partition-card-carrier version in PositionSwapCommute), or directly
use `positionSwapKernel_tv_run_uniform_le_min` + `Dist.tv_map_contraction`.
Both yield the required finite bound; the first demonstrates the generic
projection path. Avoid transport to capacity `n` if no client needs it.

Use section 1 with the actual prefix law. Simplify the terminal budget
separately: each capacity is 2, choose(2,2)=1, so the sum is 3/2^14. The scalar
inequality is `5*(8/9 : Rat)^80 + 3/(2:Rat)^14 < 1/1000`. Compute it by
`norm_num` or a *closed scalar* `native_decide` (document any dependency).
Do not use `native_decide` over the deck or a `Dist` structure.
The result is unconditional in μ, hence also all deterministic starts.
Exact cost is `80*c_swap + 14*(c 0 + c 1 + c 2)`; use `protocolCost_append`,
`List.sum_replicate`, `physicalRiffleList_cost`, and scalar ring arithmetic.
The bound is approximately 0.000587465488, checked in the previous guide.
Wire the module into Shufflemath.lean and the standard gate. This witness is
not an optimal six-card schedule; it checks generality.

## 3. Physical biased sensitivity: almost no new proof mathematics

The Python normalization bug is FIXED at 8764d46. Do not undo the explicit
None tests or rename `biased_pull_mass` back to rank. The remaining obligation
is the actual physical cut theorem, NOT another biased-rank-vs-fair-rank bound.

`RandomCutBridge.lean` already has BOTH general weighted marginal identities:
`map_plainCutAllocMap_eq_map_pullPair` and `map_tieCutAllocMap_eq_map_uniformPair`.
They take arbitrary normalized nonnegative `pL pR : Fin a → Rat`. They do
not require strictly positive atoms. The latter is independent of the biases
because randomized tie-breaking yields uniform ranks. The existing
`twoPile_cutAlloc_tv_le_union_wK_biased` is the quantitative coupling.

Define `biasedPhysicalPreLaw` (noise law on `Equiv.Perm (Fin N)`), for positive
left/right sizes and alphabet, by exactly:

```
(distProduct
  ((biasedRankLaw pL ha hLpos hpL_nonneg hpL_total).map (fun r => r.symm))
  ((biasedRankLaw pR ha hRpos hpR_nonneg hpR_total).map (fun r => r.symm)))
  .map (roundEmbedMap N m hm)
```

Syntax may require parentheses around the product. The physical deck row is
`permutationActionKernel biasedPhysicalPreLaw d`. Do not use the older
`biasedTwoPileKernel` unchanged: it uses rank, not inverse rank.

1. Copy `observed_actual_mixture_eq` (lines 324ff), replacing the fair pull
   laws by the biased inverse-rank laws above. Its proof is essentially
   `rw [apply_randomBlockCutKernel_map_obs]; congr 1; funext kk; simp only
   [permutationActionKernel, biasedPhysicalPreLaw, Convexity.StdSimplex.map_map]; rfl`.
   The RHS is the wK mixture of the product of the two biased pull laws
   mapped through `cutObs`.
2. For each kk rewrite that RHS by the reverse of
   `map_plainCutAllocMap_eq_map_pullPair`. Establish mixture equality with
   `congrArg (FiniteKernel.apply (twoPileWK N m hm))` and `funext kk`.
   Generate the two legal bounds on kk.val once via `kk.isLt` and min_le.
   Avoid attempting a giant `simp` on the entire mixture.
3. For the uniform observed target, use
   `← ideal_mixture_eq_uniform_pushforward`,
   `← observed_ideal_mixture_eq_precutMixture`,
   `observed_ideal_mixture_eq`. Then replace its uniform-pair row by the
   reverse of `map_tieCutAllocMap_eq_map_uniformPair` using the *same* biases.
4. Invoke `twoPile_cutAlloc_tv_le_union_wK_biased`. It compares tie with plain;
   use `Dist.tv_comm` to get the actual-vs-ideal direction. Use explicit
   `@... N m 0 a ...` if the implicit section parameter `k` is ambiguous,
   following `actual_mixture_tv_le_fair`. Finish with `le_min (Dist.tv_le_one ..) hbound`.
5. Export the generic physical theorem (same alphabet a, arbitrary normalized
   IID biases in each pile, all deterministic d) with bound
   `min 1 ((m:Rat)*pmaxL/4 + ((N-m:Nat):Rat)*pmaxR/4)`. The pmax values may
   be arbitrary proved upper bounds. If desired, choose a common alphabet
   and zero-pad unequal alphabets, but that is NOT required for this closure.
   Empty-pile endpoints: the existing theorem assumes positive pile sizes;
   say so. A fully empty side has deterministic membership and zero projected
   error, so if a total API is needed split those endpoints first. No need to
   reconstruct `biasedRankLaw` for n=0.
6. Prove the fair specialization using `biasedRankLaw_uniform`, pullback
   equality, and `rhoRoundFiniteCorrectedU` (or reuse the earlier fair result
   as independent cross-check). Do not change the established 66 certificate.

Important: `projected_precut_check.py` is a FIXED one-card boundary-cut toy;
its projected TV target is its ideal fixed-cut marginal, not necessarily
uniform over all memberships. Label this distinction in the sensitivity
report; the theorem above is the hypergeometric RANDOM-size-cut mixture
with a uniform reference. The fixed-cut coupling also holds against the
fixed-cut ideal marginal; use that for numerical comparisons. Never claim
that the fixed-cut grid numerically evaluates the sampled-cut theorem.

## 4. Literal arbitrary-pile fixed-pair exchange (C2/C3)

### 4.1 Choose noise and position pairing without dependent block arithmetic

Work at a fixed partition `P : Fin p → Finset (Fin N)` with `hP : IsPartition P`,
`cap i := (P i).card`. Use `A0 := obsAlloc P hP (Equiv.refl (Fin N))`, the
allocation of positions themselves. `obsAlloc_pileCard` gives `pileCard A0 i = P i`.
This trick lets you reuse `mapPick`, `mapPickEquiv` and the same `Pick (cap i) k`
used by `fixedPairKernel`. No `blockEnumeration` casts needed. For `i ≠ j`,
`k ≤ cap i`, `k ≤ cap j`, sample uniformly a pair `z` of picks. Define position
sets `L := mapPick A0 i z.1`, `R := mapPick A0 j z.2`. They are disjoint by
`mapPick_subset` + `pileOwner_iff`, and both cardinal k by `mapPick_card`.
Use `Fintype.equivOfCardEq` after `Fintype.card_coe` to obtain
`b : ↥L ≃ ↥R`. Pairing choice is fixed as a function of these sets, not of the
input deck. k=0 works (empty equivalence). No need to sample pairings; the
actual full deck law corresponds to this explicitly declared pairing.

```
swapFn x := if h : x ∈ L then (b ⟨x,h⟩).val
            else if h : x ∈ R then (b.symm ⟨x,h⟩).val
            else x
```

Prove `Function.Involutive swapFn` in exactly three cases. For x∈L, its image
belongs to R and not L; prove this first, use `dif_pos` then `dif_neg`/`dif_pos`,
and `Equiv.symm_apply_apply b ⟨x,h⟩`. For x∈R, disjointness implies not L,
image belongs to L, use `Equiv.apply_symm_apply`. Else it is fixed twice.
Construct a permutation with inverse itself and those proofs; prove its
symm acts by the same fn. This is much shorter than doing index arithmetic
for arbitrary block boundaries. The existing `LiteralSwapKernel.swapFn_involution`
is the two-pile precedent. Do not unfold `Classical.choice` used for b.

Define `literalFixedPairKernel ... d := uniformNoise.map (fun z => (posSwap z).trans d)`.
This is literal exchange, NOT an allocation update followed by `localLift`.
The latter already exists (`A3KernelLaw.rawExchange`) and is not a replacement.

### 4.2 Reindex picks through the actual starting deck

Let `A := obsAlloc P hP d`. By `obsAlloc_pileCard`, the restriction of d gives
an equivalence `↥(pileCard A0 i) ≃ ↥(pileCard A i)`.
Explicit forward `x ↦ ⟨d x.val, ...⟩`, inverse `y ↦ ⟨d.symm y.val,...⟩`,
using finset image membership and injectivity. Alternatively `FiberResetKernel.dRestricted`
provides exactly this restricted deck from P (compose with subtype congruence).
Compose with `pileEquivOf A0 i` and `(pileEquivOf A i).symm`:

```
e_i : Fin (cap i) ≃ Fin (cap i) :=
  (pileEquivOf A0 i).trans (restrictedD.trans (pileEquivOf A i).symm)
```

Lift any equivalence e on Fin s to Pick s k by `u.val.image e`, card preservation
from `Finset.card_image_of_injective`, inverse image e.symm. The two inverse
proofs reduce to `Subtype.ext`, `Finset.image_image`, `Equiv.symm_apply_apply`.
Prove a generic helper `pickCongr` once. Then

```
mapPick A i (pickCongr e_i z.1) = (mapPick A0 i z.1).image d
```

by unfolding only mapPick and pickCongr, using image_image and the explicit
composition cancellation `pileEquivOf A i (e_i v)` = restrictedD (...).
Do the same for j. Another route is to use `mapPickEquiv` and transport
`pileCardSet` by image d; both have explicit inverse and no casts in k.
Use `Equiv.prodCongr` to combine the two pick equivalences into E_d.

### 4.3 Prove the pointwise square, then average

For any card x, write y=d.symm x. The owner on the physical output is
`pileOwner P hP ((posSwap z) y)` since the swap is involutive. Prove it equals
`fixedPairOwner A i j k (E_d z) x` by cases y∈L, y∈R, neither.

- y∈L iff x∈L.image d iff x∈mapPick A i (E_d z).1. The swapped position is
  in R ⊆ P j, so its owner is j (`pileOwner_iff`). The first branch of
  fixedPairOwner also yields j.
- y∈R gives owner i. Disjointness makes the first branch false. The second
  branch of fixedPairOwner gives i.
- neither means posSwap fixes y, neither selected card set contains x, and
  both sides are A.val x.

Make the card membership iff lemmas separate `have`s, not a single massive
simp. `apply Subtype.ext; funext x` reduces the allocation equality to owners.
This gives the pointwise identity without assuming selected pairing is unique
or that d is uniform. It works even with empty other piles.

For the row square, map composition makes the physical observed law
`uniformNoise.map (fun z => fixedPairAlloc A i j k hij (E_d z))`. Rewrite as
`(uniformNoise.map E_d).map (fixedPairAlloc A i j k hij)`; use
`GSR.map_bijective_uniformDist E_d`. Result is definitionally `fixedPairKernel`.
Turn this row equality into
`comp physical (deterministic O) = comp (deterministic O) fixedPairKernelK`
using `funext d`, `GSR.apply_deterministic`, `FiniteKernel.apply_pointMass`.
`PositionSwapCommute.positionSwapKernel_obsAlloc_square` is an exact template.
No giant counting proof is necessary.

### 4.4 Compose legal heterogeneous steps

For fixed block layout, use `obsAlloc` at P=blockCap and actual cardinal
capacities. Define one legal action datatype (or structure packaging a concrete
step with parameters) for:
- literal fixed-pair exchange (i,j,k + legality);
- one physical local binary riffle i;
- optional positionSwap with hN (use existing square).
Interpret each as a costed deck kernel and its allocation kernel; the local
riffle projects to identity by `embedOneDeck_preservesAllocation` and uniform
or arbitrary noise map composition. This result is NOT full-deck identity.
If `physicalPileNoise` uses Fin(n i), no need to cast its noise: the observation
always targets `Allocation N p (fun i => (P i).card)` independently of the
noise type. Declare costs once and attach to the action before interpreting.

Abstract list lemma: for every action `s`, `K s ; det O = det O ; Q s`, prove
`compList (xs.map K) ; det O = det O ; compList (xs.map Q)` by cons induction,
`compList_cons`, `comp_assoc`, and the step square. Write as a calc from
`K s ; (tailK ; det O)` to `K s ; (det O ; tailQ)` to
`(K s ; det O) ; tailQ` to `det O ; (Q s ; tailQ)`. Apply μ to both sides;
`apply_comp`, deterministic apply equals map, yields observed run identity.
Use the same actual costed list in the execution theorem. This covers
arbitrary initial laws, any legal order, including empty list. The projected
terminal theorem from section 1 now gives the target allocation-TV + collision
budget, with reduced law `apply (μ.map O) (compList (xs.map Q))`. Include cost.
Use an explicit mixed small example, but do not require another large toy.

## 5. Mixed-k optimizer: use the old G4 macro intertwining as the main bridge

### 5.1 Two-pile specialization, then a fixed-carrier macro run

Avoid re-proving Bernoulli-Laplace. `BLRefinement.g4MacroIntertwining` is already
proved for **every** `ExchangeAdmissible` p. For 99/50/50 define `p(k)` with
`1 ≤ k ≤ 49`; keep N,m,r fixed and only k changes. `BLState 99 50 50` and
`Membership 99 50` are literally the same types for all k. Use a `Fin 3`
choice index for the concrete alphabet {24,25,26} or a subtype of legal k.
For the reusable theorem quantify over any list of legal positive k. Include
empty list, and if supporting k=0, interpret separately as identity (the
existing ExchangeAdmissible requires k>0). Do not introduce dependent types
for each successive state. Write fixed-N/m/r wrappers around the existing
kernels before proving anything about lists.

Let O2 be the two-pile allocation observation, with P=twoPilePartition (not
blockCap; avoid comparing two layouts). `RandomCutBridge.alloc2_eq_of_zero_eq`
and `twoPilePartition_zero_eq_leftPositions` give the canonical equivalence
from allocations to memberships: take pile 0; construct the reverse with owner
0 iff in S, else 1. Use the membership cardinal and complement cardinal for
capacity; left inverse by `alloc2_eq_of_zero_eq`; right inverse by set ext.
One can instead prove the equality of membership row laws directly:

- Observed row has new left set `(S \\ U) ∪ V` where U,V are independent
  uniform size-k subsets of S and its complement (section 4). `fixedPairOwner_filter_i`
  gives that identity. `mapPickEquiv` gives the uniform subset laws.
- For T reachable, unique pair is U=S\\T, V=T\\S (`SubsetExchange.inv_first`,
  `inv_second`, `subsetExchangeCount`); otherwise zero. Thus point mass is
  `1/(choose(m,k)*choose(N-m,k))` exactly on ReachSet. Reuse
  `fixedPairKernel_mass_choose`, `subsetExchangeMembershipKernel_mass_ite`
  and `SubsetExchange` reachability lemmas. This is the required square
  between the literal physical exchange and `subsetExchangeMembershipKernel (p k)`.
- `p(k)` changes only k and proof fields. `uniformCountFiberMembership (p k)`
  is independent of k: prove by ext x S and `uniformCountFiberMembership_mass_ite`.
  Similarly `blStationaryDist (p k)` is independent by `mass_blStationaryDist`.
  Freeze a reference `p0 := p(25)` and call the lift A, macro stationary π.

Then for each k `A ; K_k = B_k ; A` by `g4MacroIntertwining (p k)`, replacing
its k-specific lift by A via the equality above. Induction on a list gives
`A ; compList Kks = compList Bks ; A`. This is the mirror of the observation
proof in 4.4; use associativity and one local intertwining lemma. Do not
change lift between steps. Applying to point mass at x0 gives the actual
membership law lifted from the macro chain. No need to re-establish detailed
balance or to assume stations at intermediate times.

For identity starting deck, S0=markedSet 99 50, x0=50. Its count fiber is
singleton: S has size 50 and `card(S ∩ markedSet)=50`, hence S⊆markedSet
and equal by cardinality. Use `uniformCountFiberMembership_mass_ite` and
`countFiberMemb_card` to show `A x0 = pointMass S0`; or show unique support.
This must be explicit: an arbitrary deterministic membership need not be
uniform in a fixed marked-count shell. Do NOT infer full membership TV from
macro TV contraction for an arbitrary fixed-mark initial law.

For arbitrary starting deck d, relabel the identity experiment by d. All
literal swaps and pullback local shuffles have noise independent of card
identities; `(σ.trans e).trans d = σ.trans (e.trans d)` pointwise. Prove
one row equivariance and list-level equivariance by `apply_comp` (or adapt
`Gate6Corrected.corrected_run_map_relabel`). `relabel_equiv`,
`uniformDeck_relabel_invariant`, and `tv_bijective_invariance` turn identity
certificate into every-deterministic-start certificate. Alternatively relabel
membership and its stationary law; full deck relabel avoids membership casts.
All target theorems remain valid for mixtures by convexity if needed, but
identity-first + equivariance is simplest for the optimizer.

### 5.2 Finish the exact budget connection without assuming intermediate resets

Use `A3KernelLaw.hU` and `FiberLifting.tv_apply_eq_of_leftInverse` for the
membership-lift TV isometry. Use
`blStationary_ucfm_eq_marginalMembership` for stationary target. Consequently
at identity start the membership TV of the entire physical exchange prefix
is exactly the TV of the macro run vs π. This conclusion is about the
membership law, not necessarily about the within-pile order after the prefix.

For the terminal error use exact two-pile row bound from
`TerminalReset.rowTV_correctedU_exactProductTV` at alphabets `2^r,2^s`,
`leftRightsComposite_eq_correctedU` to identify actual repeated binary
kernels, `uniformPair_map_roundEmbedMap_trans_d` from RandomCutBridge for
the ideal reset row, and `Shufflemath.apply_tv_of_row_bound` (from KernelReset.lean; used
in TerminalReset). Then triangle + `apply_sourceIdealResetKernel_tv_eq_marginal_tv`
(or fiberLaw for membership via the existing localLift) gives

```
TV(actual physical prefix; actual terminal riffles, uniformDeck)
 ≤ macroTV(ks) + productTVNum 50 49 (2^r) (2^s)/productTVDen ... .
```

The allocation-to-membership equivalence identifies the two marginal TVs.
If the exact terminal bridge blocks, land the collision terminal theorem
first and use its budget for an initial sound optimizer. Do not discard the
exact-budget task: the provided 7744-candidate oracle and reference family
use exact product TV. The 16+16 witness needs the exact bound. Do not define
literal exchanges as `rawExchange` (that includes a perfect-order reset).

For actual costed list, use prefix `ks.map (fun k => ⟨physical k, cE k, ...⟩)`
then `List.replicate r` left binary steps and `List.replicate s` right binary
steps (RiffleSchedule). Prove a generic append identity once and compare with
`leftRightsComposite`; cost is `(ks.map cE).sum + r*cL + s*cR`. No fixed 3 in
this generalized theorem. The older three-exchange proof remains as an
independent cross-check.

### 5.3 Executable BL arithmetic: denominator/numerator state vector

The companion script `dev/inkling-hints/2026-12-02-bounded-closure/check_mixed_exchange.py`
is a running implementation of the recurrence below. It uses outgoing (a,b)
pairs independently of the Lean transitionNumerator's summed-a formula.
The semantic state type is already finite (BLState N m r); keep it for the
proof, not for evaluating noncomputable distributions. At N=99, m=r=50,
state values are 1..50, 50 states (NOT 0..50). Explicitly use
`stateFinset`/`blLo`/`blHi` from BernoulliLaplaceGeneral. A first implementation
can be a `Nat → Nat` count-vector, zero outside the legal interval; a `Fin 50 → Nat`
or an Array is an optional execution optimization. Use computable range sums.

Let `H = choose(N,m)` and `h_x = choose(r,x)*choose(N-r,m-x)`.
`T_k(x,y) := transitionNumerator N m r k x y`, `d_k := transitionDenominator N m k`.
Initial D=1 and W(x)=indicator(x=x0). Each step updates

```
D' = D * d_k
W'(y) = sum_{x in legal states} W(x) * T_k(x,y)
```

This is **one shared denominator**, so no Rat normalization per transition.
Induction invariant: D>0, sum W=D, and semantic macro law mass at y = W(y)/D.
For base `pointMass`, use `Dist.mass_pointMass`. For step, `FiniteKernel.apply_mass`,
`mass_blExchangeKernel`, IH, then factor the constant denominators with
`Finset.sum_div` and `Finset.sum_congr`; `push_cast` for Nat products/sums.
Do not apply reverse sum_div to `w*(t/d)` without normalizing the summand:
explicitly make it `(w*t)/d` using `ring`. For normalization, use row stochasticity
or derive from `Dist.sum_mass`. Keep `D≠0`, `d_k≠0` in scope.

For Lean executable implementation, `Finset.range (hi-lo+1)` maps z to lo+z;
prove the correspondence with `Finset.univ : Finset (BLState ...)` via
`Finset.sum_bij` or an explicit `Fin` equivalence. Do this as a standalone
lemma, then reuse for all sums. At concrete 99 use a Fin 50 representation
if faster; prove `Fin 50 ≃ BLState 99 50 50` by z↦z+1, inverse x-1, `omega`.
For a recursive function-valued vector, naive reduction may recompute prior
rows exponentially: **materialize each updated row** into an Array/List
before the next step, or `List.foldl` over a list of integer rows. If first
proving a function recurrence, separate the executable vector from it by a
pointwise agreement lemma. Avoid a full semantic Fintype enumeration in
`native_decide` or `#eval`. For at most four steps, the cached integer
reference is cheap. Use exact integer numerator of TV

```
absDiff u v := (u-v) + (v-u)   -- Nat subtraction
qNumer := sum_y absDiff (W(y)*H) (h_y*D)
qDenom := 2*D*H
q := (qNumer : Rat) / qDenom
```

Prove the equality of this scalar with macro TV using `mass_blStationaryDist`,
`blStationary` definition and the recurrence invariant. For the absolute
difference, case split u≤v once, `Nat.cast_sub` and `abs_of_nonpos`/`abs_of_nonneg`;
for denominator normalization use positive D,H and sum congruence. This is a
small standalone arithmetic lemma worth proving first. Use `Dist.tv` only
at this last scalar bridge; do not unfold the distributions. Confirm fixed
(25,25,25) exactly equals the existing q3 (see `fixed_exchange_tv` pin).

### 5.4 Finite search and selection

A reasonable concrete domain (operator delegated finite-bound choice):
all ordered lists of length 0 through 4 over {24,25,26}, and both terminal
counts in 16..23. That's 121 lists, 64 terminal pairs, 7744 candidates. The
four-exchange case ensures feasible candidates genuinely vary in count, not
merely that infeasible shorter lists are considered. Include all ordered
mixed lists; don't rely on a conjectured commuting family of kernels or
prune on cost before proving completeness. This domain may be changed to a
similarly modest meaningful domain autonomously. Declare it in the theorem
and report. Bounds are not global; the earlier three-exchange optimization
has its own larger domain and theorem.

An executable `listsOfLength` can recurse `0 => [[]]`,
`n+1 => alphabet.flatMap (fun k => (listsOfLength n).map (List.cons k))`;
`listsUpTo` flatMaps lengths. Membership iff proof by induction: nil iff
length 0; cons iff head in alphabet and tail in previous length. Product
with the riffle ranges. `Candidate` fields `ks : List KChoice`, `r s : Nat`;
KChoice := Fin 3 mapped to 24+val gives legality without noncomputable tests.
Costs are arbitrary nonnegative Nat or Rat declared values; allow size-specific
exchange cost, not a hardcoded equal count. The script uses `cE(k)=base+per_card*k`
as a reproducible example, not a constraint on the Lean API.

Reuse existing `Optimizer.foldBestCost_spec` logic. It's currently specialized
at Nat×Nat, so either parameterize the fold in a new generic lemma over α
with decidable feasibility and `cost : α → Nat`, or use candidates indexed by
`Fin domain.length` and transport an index-minimum. Simpler generic non-tail
recursion: best []=none; best (x::xs)= combine x (best xs). `combine` ignores
infeasible x, chooses x on no feasible tail, else compares cost x with cost y.
Prove induction in those three cases, result some implies membership,
feasibility and ≤ cost all feasible list elements; none iff no feasible
candidate. Tie handling deterministic (first on ties); no need for lex order
of dependent lists. If actual implementation uses cached `(Candidate,budget,cost)`
records, prove per-record correctness once and optimize that list instead.

Avoid computing the same expensive product TV 121 times: precompute 64
terminal values, compute 121 macro values, form cross-product with those
values. The exact Python integer version demonstrates the idea. Use `#eval`
or executable evaluation for the search report and generic theorem for
correctness; if a particular numeric winner is formally pinned with
`native_decide`, only over the compact scalar evaluation, and record its
axiom. No need to prove the numerical optimum over every cost model at once:
prove the generic selection theorem and instantiate/report explicit costs.

Export one theorem: best=some z implies z in domain, all accepted candidates
have the actual physical cost+TV theorem (including rejected as not certified,
not claimed impossible), and z has minimal declared cost among certified
members of domain. Threshold strict (<1/1000). For Pareto, `dominates y x` iff
cost_y≤cost_x and bound_y≤bound_x and at least one strict; filter all rows
by not dominated. The filter characterization is immediate from List.mem_filter;
use it rather than re-proving a complex sort algorithm. Group equal points
for presentation; don't silently prune ties with distinct protocols.

## 6. Reporting and final gate

The independent script prints a concrete equal-unit scenario (cE=5, cL=cR=1,
cCut=1, cFull=5, per-card=0). It finds 6888 feasible out of 7744, with best
(25,25,25),16+16, cost 47 and sufficient budget 0.000904836217753. It checks
758 literal subset rows and 231 mixed runs including uniformity *inside each
count shell*. It also compares the grouped terminal arithmetic and q3 against
the old exact oracle. These are regression checks only, not proof of the Lean
bridges. Use a second scenario with nonzero size-specific costs, and show
mixed-size/variable-count candidates, cost/TV frontier, four headline witnesses.
For example `--per-card 1 --full 10` yields mixed-family best (24,24,24), 16+16, cost 119, budget about 0.000988598102434; among the four witnesses plus this family the random-cut witness costs only 67 and wins. These are illustrative hypothetical costs. The bounded
family can have the same optimum as the original, which is a legitimate result.

Integrate the checker logic into `experiments/optimizer_report.py` (retain
existing report and APIs/tests). Add 66-riffle witness budget `99/(4*2^16)` plus
product TV at 17+17 and declared cost `cCut+33*cL+33*cR`. The other costs are
`3*cE(25)+22*cL+21*cR`, `3*cE(25)+16*cL+16*cR`, `17*cFull`. Do not charge
analytical ideal resets as physical operations, or use the same cost for cut
and exchange by default without saying so. Label exact TV vs sufficient
budget. For mixed candidates the scalar budget is a sufficient upper bound,
not exact final deck TV. Costs are declared units, not measured human timings.
Keep Python report explicitly exact computation; match the Lean finite domain
and parameter conventions if using the suggested domain. Check q3, all four
budgets, cardinality and coverage, frontier nondominance, exact mixed-chain
rows, and at least two cost profiles in regression tests.

Only after implementation: wire all new canonical modules into `Shufflemath.lean`
and `dev/verify_next_phase.sh`. DirectBaseline and IdealResetBridge are already
wired: do not duplicate entries. Run `lake build Shufflemath`, the standard
verification gate, the repository Python suite, and independent checkers.
Inspect new theorem statements, not just a name or passing count. Explicitly
include `DirectBaseline.directBaseline_execution_tv` and
`DirectBaseline.directBaseline_99_17_certified` (namespace Shufflemath.FiniteDeck.DirectBaseline),
`pileIdealProtocol_eq_reset`, general terminal cost+TV, literal exchange and
mixed-list square, six-card witness, mixed-k physical certificate, arithmetic
semantic equality, selector/coverage, biased physical projection. `#print axioms`
for each exported headline; distinguish standard trio and documented closed
scalar native axioms. Record raw evidence and commit with co-author convention.
No repeated documentation-only checkpoints while a core theorem is missing.
Refresh the acceptance matrix and handoff to the new current HEAD; mark each
five-deliverable criterion with actual theorem, assumptions, and gate evidence.
An honest unresolved nondeferred obligation is not a successful completion.

Completion is exactly the five bounded deliverables: do not add new research,
search beyond the declared finite domain, reopen ordered transfer/G7, or attempt
full-rank conjectures. Run-to-done means proceed autonomously to implementation,
not request another goal scope decision.
