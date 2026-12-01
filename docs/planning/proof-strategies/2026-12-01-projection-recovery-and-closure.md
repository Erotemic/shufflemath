# December 1 recovery: prove the projected theorem, not a false rank-law theorem

Baseline `431c46b39115` (the December 1 archive contains the same tracked
source as the November 30 review). The operator additionally reports a
new harness pause about a refuted full-rank conjecture and a newly landed
identity-argmax result. That later work is not present in the archive;
reconcile with live HEAD. Do not delete it or repeat it. Read the standing
operator direction in `docs/standards/autonomous-goal-execution.md`.

The previous detailed capstone guide, bundled with this overlay, remains
applicable: `2026-11-30-capstone-after-431c46b.md`. This recovery note narrows
the immediate task, provides an alternate proof route to avoid the next
wall, and gives explicit constructive recipes for the remaining core
work. Proposed Lean syntax below is a proof sketch, not compiler-verified
source. Use existing declarations and local build feedback to adapt names,
arguments, instances and orientations. Do not add a second implementation
of a result already in live HEAD.

## 1. Resolve the reported counterexample without a scope change

There are three different comparisons. Write them out as separate type
signatures before proving any bound.

Let `L_p` be the IID label-word law on `Fin n → Fin a`, `pmax` an upper
bound on the nonnegative label probabilities summing to 1, `R(ell)` the
stable rank permutation old-position → new-position, and `U` the uniform
law on `Equiv.Perm (Fin n)`. Let `U_a` be the fair-label rank law (the
pushforward of the uniform word on `a` letters). `U_a` is NOT `U`.
For a rank permutation define

```
rankPrefix k r := univ.filter (fun i => (r i).val < k)
```

The desired theorem is

```
TV((L_p.map R).map (rankPrefix k), U.map (rankPrefix k))
    ≤ min 1 (n*pmax/4)
```

for `0 ≤ k ≤ n`, with equality of the two laws at either endpoint. This
is a law on subsets of OLD positions, not on permutations. It is valid
for all `n ≥ 1`, `a ≥ 1`, with zeros in `p` permitted. The `n=0` extension
is immediate (the only subset is empty). Suffixes use `rankPrefix (n-k)`
followed by complement. The conditional reference is uniformly distributed
among the `k`-subsets, not uniformly over every element of `Finset (Fin n)`.

Two other questions are not the needed theorem:

* `TV(L_p.map R, U) ≤ n*pmax/4` is false. At `n=3`, point-mass labels have
  stable rank identity almost surely, hence full TV `1-1/6=5/6 > 3/4`.
* `TV(L_p.map R, U_a) ≤ n*pmax/4` is also false. Point-mass labels give
  `TV = 1 - choose(a+n-1,n)/a^n`, since the rank identity fiber consists
  of weakly increasing words. At n=3,a=7 this is `37/49 > 3/4`. The
  formula is the exact point-mass example; it is not a proved global
  maximum over biased p merely because identity maximizes one rank-law mass.

For both examples the projected point-mass TV against uniform k-subsets
is `1 - 1/choose(n,k)`. At n=3,k=1 or 2 it is `2/3 ≤ 3/4`. At n=3,a=7
these are different comparisons on different carriers. The reported
counterexample is mathematically useful, but does not defeat the theorem
needed by L5. DO NOT restrict L5 to a=2,3 or n≤2 or n≥4. A 99-card witness
uses large alphabets (`2^16` and `2^17`). That proposed restriction is not
an acceptable replacement for a valid general projected theorem.

If the later identity-argmax theorem is correct, retain it as an independent
result. Document the refuted unprojected claim and exact example. If the
contract or a proof guide loosely says "rank-law bound", spell out the
observation in that statement, not an unprojected bound. No replacement
goal or operator decision is needed to repair a false proof conjecture.

For a full-order bound that *is* true, use the old collision coupling:

```
TV(L_p.map R, U) ≤ min(1, choose(n,2) * Σ_j p(j)^2).
```

Proof: randomized tie-breaking produces U; no two labels equal means the
full rank maps agree. Union-bound over unordered pairs i<j, each pair
collision has probability Σ p(j)^2 by independence. For fair p this is
choose(n,2)/a, already the known collision-bound family. If comparing bias
to fair a-label rank law instead, data processing of the word laws gives
`TV(R_p,R_fair) ≤ TV(p^⊗n, uniform_a^⊗n)`. A telescoping replacement of one
coordinate at a time yields the easy upper bound `min(1,n*TV(p,uniform_a))`.
Neither alternative is needed for the sharper projected L5 witness.

## 2. The main projected inequality has already been proved

Do not touch the completed boundary-block counting proof unless a concrete
bug is found. In `PrefixExpectation.lean`, the following declarations are
already present in the supplied baseline:

* `prefixes_agree_of_empty_boundary`
* `disagreement_le_boundaryCard_quarter`
* `mismatchMass_le_budget`
* `tv_maps_le_mismatch_budget`
* `twoPile_prefixTV_le_union` and `twoPile_prefixTV_le_union_fair`
* zero-endpoint versions.

The first one-pile law theorem literally says

```
Dist.tv (J.map (fun z => tieRankSelected n a hn k z.1 z.2))
        (J.map (fun z => selectedPrefix n a hn k z.1))
    ≤ (n : Rat) * pmax / 4
```

where J = `jointBiasedSource`. This is the entire quantitative coupling
step. The two-pile theorem already establishes the sum of the two budgets
on a pair of prefix sets. The remaining work is identifying the laws and
mapping that pair to the actual physical observation. Never replace
`tieRankSelected` or `selectedPrefix` with the full rank map in this
inequality. Doing so changes its type and its truth value.

### 2.1. Marginal identification: four small lemmas

Define `rankPrefix` as above on permutations. Establish via `Finset.ext`
and `rankEquiv_apply`:

```
selectedPrefix n a hn k ell = rankPrefix k (rankEquiv n a hn ell)
tieRankSelected n a hn k ell sig = rankPrefix k (tieRank n a hn ell sig)
```

The definitions in `StablePrefix.lean` and `TieRankCoupling.lean` already
filter the same rank inequalities. Use `change` to get membership iff's;
then `simp only [Finset.mem_filter, Finset.mem_univ, true_and, ...]`.
If a dependent equality elaborates poorly, prove just the membership lemma
and then use `Finset.ext` to close the equality. Do not unfold the sorting
algorithm or `rankEquiv` into its `Equiv.ofBijective` proof.

For J = `jointBiasedSource`, let `R_p` be `biasedRankLaw p ...`.
The two law marginals to prove are

```
J.map (fun z => rankEquiv n a hn z.1) = R_p
J.map (fun z => tieRank n a hn z.1 z.2) = U
```

The first is product projection: `J.map Prod.fst = biasedLabels ...`,
followed by `Convexity.StdSimplex.map_map`. Search existing `distProduct`
projection lemmas before adding another. If absent, prove via
`Dist.map_mass_eq_univ_fiber`, `Finset.sum_product`, `distProduct_mass`,
`Dist.sum_mass`. For a fixed word ell, the indicator `x.1 = ell` reduces
all but one outer summand, and the sum over priority mass is 1.

The second is true even for arbitrary biased IID probabilities. Two
routes are available; pick one and stop after it compiles.

**Route A (shortest for the fair 66 witness).** For fair p = 1/a, identify
`biasedLabels` with `GSR.uniformLabels` by mass extensionality. `biasedRankLaw_uniform`
already proves the corresponding rank statement. Use the uniform-product
identity to identify J with the uniform law on the product. Then use
`tieRankLaw_uniform` from `Gate6TieRank.lean`. This delivers the fair
physical certificate without proving any new weighted rank result first.
Add the general biased result after the operational witness.

**Route B (general biased, using the capstone bijection).** Write
`Ω := (Fin n → Fin a) × Equiv.Perm (Fin n)`. Given `(ell,sig)`, set
`eta := fun i => ell (sig.symm i)` and `r := sig.trans (rankEquiv ... eta)`.
This is exactly the definition of `tieRank`. The inverse from `(eta,r)`
is `sig := r.trans (rankEquiv ... eta).symm`, `ell := fun i => eta (sig i)`.
Remember `e.trans f` means f∘e; do not reverse these factors. Implement
as an `Equiv` with the inverse as named functions; prove the permutation
part of each round trip first, using `Equiv.ext` and `simp [Equiv.trans_apply]`.
Prove the word part with `funext`. For left inverse the recovered priority
is `(sig.trans R).trans R.symm = sig`, and for right inverse the reindexed
word is `(eta ∘ sig) ∘ sig.symm = eta`. Use these as explicit rewrite
lemmas rather than one giant `simp` on an `Equiv` with proof fields.

For each input x, J.mass x = `(∏ i, p (x.1 i)) * (1/n!)`. The output word
is just a permutation of its coordinates, so this mass is preserved. For
finite product reindexing use a dedicated lemma

```
(∏ i : Fin n, p (ell (s i))) = ∏ i : Fin n, p (ell i)
```

via the existing permutation/product reindex idiom or `Finset.prod_bij`
with i↦s i, injectivity s.injective and preimage s.symm i. No probability
division by p occurs, so zero label probabilities are safe. Now prove a
small generic finite equivalence transport lemma: if `ρ.mass (e x) =
ρ.mass x`, then `ρ.map e = ρ`. In `map_mass_eq_univ_fiber` there is a single
preimage `e.symm y`; collapse with `Finset.sum_eq_single`, then use
mass preservation and `e.apply_symm_apply`. Finally map Prod.snd through
this equality using `Convexity.StdSimplex.map_map`, project the uniform
second marginal, and unfold the definition of e's second component.
Alternatively adapt `tieRankLaw_rightInvariant` and `uniformDist_of_rightInvariant`
by proving precomposition invariance of the biased product mass. Do not
prove both routes unless the second is actually needed.

Once the marginals are done, obtain the desired law equality with
`map_map` and the two `rankPrefix` identities. Apply
`tv_maps_le_mismatch_budget` (use `Dist.tv_symm` or existing TV symmetry
if its order is opposite). The clipped bound follows from the ordinary
TV ≤ 1 theorem; the unclipped bound suffices for certification. Export the
physical pullback version by inverting R and observing `q.symm`, not q.

### 2.2. Orientation smoke test

For ell=(2,0,1), stable rank is (2,0,1), pullback is (1,2,0). For k=1
the selected old position is `{1}`. `rankPrefix 1 rank` is `{1}`;
`{i | pullback i < 1}` is `{2}` and is wrong. If q is the pullback,
`rankPrefix 1 q.symm` is the correct set. This test should be present
in the module documentation or test suite. Full TV is invariant under
inversion; projection is not. The previous rank-oriented sensitivity
experiment is legitimate but not a proof of this physical orientation.

## 3. Close the physical random-size cut (no new probability theory)

### 3.1. Use a factorization of the existing pair law

For positive m,n with N=m+n, fix a deterministic deck d, and valid k.
`roundEmbedMap N m hm (qL,qR)` is a position permutation with qL,qR as
local pullbacks. If q denotes this embedding, pre-shuffle deck is
`q.trans d` (new position ↦ old position ↦ card). Cutting then yields
`(twoPileCut N m hm k).trans (q.trans d)`.

Let `C_L = rankPrefix (m-k) rL` (left cards staying left),
`C_R = rankPrefix k rR` (right cards moving left), where rL=qL.symm and
rR=qR.symm. The resulting left pile consists precisely of

```
image (d ∘ embedLeft) C_L ∪ image (d ∘ embedRight) C_R.
```

Derive this directly from `twoPile_obsAlloc_zero_mem_start`,
`twoPile_obsAlloc_one_mem_start` and the local embedding evaluation
lemmas. For a card x split its start position d.symm x at m; its local
new rank is rL (if left) or rR (if right) plus offset m. Left ownership
iff rank < m-k on left or rank < k on right. Use `Equiv.trans_apply`,
`roundEmbedMap_symm`, existing two-pile left/right embedding lemmas, then
`omega` on values. State a separate lemma for each input side, rather
than reducing every permutation and dependent `Fin` in a single goal.

Two sound implementations of the TV step:

**A: generalize the existing coupling output.** In `PrefixExpectation.lean`
`mismatchMass_product_le` and `tv_maps_le_marginal_mismatch_sum` take
`F G : α × β → X × Y`. Their proof only uses equality of F/G. Replace
this by an arbitrary Z and add `[DecidableEq Z]` (and `[Fintype Z]` for
TV). Keep PL/QL and PR/QR pair component types unchanged. The existing
pair theorem applications specialize with Z=X×Y. Define F/G by applying
the two actual pre-shuffle laws, fixed cut, and `obsAlloc`, using shared
label+priority pairs. Their equality follows from equality of C_L,C_R
by card-owner extensionality. This avoids constructing invalid allocations
from arbitrary subset pairs.

**B: use the existing pair TV without editing that lemma.** Factor the
observation through a *total* deterministic map `decode : Finset (Fin m)
× Finset (Fin n) → Allocation ...`. For pairs of correct sizes (m-k,k),
construct the left card set by the displayed union and define right as
its complement. The images are disjoint by the left/right embeddings and
d's injectivity, so the union has size m, and the complement size n.
For invalid pairs return `obsAlloc P hP d` (an existing valid allocation).
Prove `decode` gives the actual `obsAlloc` on the two supported maps using
the prefix-card lemmas. Data-processing `Dist.tv_map_contraction` applied
to `twoPile_prefixTV_le_union` gives exactly the desired bound. The
fallback value is not a physical operation and is never sampled; show
that explicitly. Prefer A if constructing this dependent allocation is
a wall. Prefer B if the pair theorem has already been used widely and
editing it would be disruptive.

For each k the desired result is

```
TV(obs_* (Fpre ; cut_k)(d), obs_* (H ; cut_k)(d))
    ≤ m*pmaxL/4 + n*pmaxR/4.
```

`Fpre` is the actual finite pre-shuffle kernel, `H` the independent uniform
local permutations. The actual law comes from stable ranks inverted and
the ideal law from the tie-broken ranks inverted. Rewrite their marginals
using §2, `distProduct_map_comp`, `Convexity.StdSimplex.map_map`, and
`permutationActionKernel_eq_map`. This is the only place where we need
the randomized rank permutation to be uniform. We do not bound the
full-permutation TV by the prefix bound. For fair alphabets set
`pmaxL=1/aL`, `pmaxR=1/aR`.

### 3.2. Identify H with the allocation fiber reset

If an equivalent theorem is not already in live HEAD, use `MultiPileFiber`,
`PileEquiv`, `Partition`, and `AllocationProjection`:

* Given partition P and d, set C_i=(P_i).image d. These form a partition;
  their sizes equal P_i. `obsAlloc_image_eq` provides the same C_i.
* Restriction `d_i : ↥P_i ≃ ↥C_i` is `pileEquiv ... d`.
* Product of local permutation groups `∀ i, Equiv.Perm ↥P_i` is equivalent
  to the product of local bijections `∀ i, ↥P_i ≃ ↥C_i`, by `q_i ↦ q_i.trans d_i`,
  inverse `e_i ↦ e_i.trans d_i.symm`. The two round-trip proofs are `ext`
  and `simp [Equiv.trans_apply]`. Use `Equiv.piCongrRight` or explicitly
  assemble `Equiv` with `funext`.
* Compose with the inverse direction of `multiPile_equivFiber` to get a
  bijection from local permutations to actual realizing decks. Prove its
  value is the physical global pullback `glueBlocks P P ... q` followed
  by d, using `glueBlocks_apply_member` and `partition` coverage. Use
  `Equiv.ext` on positions and `Subtype.ext` at the carrier boundary.
* Transport the uniform law through that equivalence (`GSR.map_bijective_uniformDist`),
  then forget the subtype. This equals the existing `sourceIdealResetKernel`
  / `destIdealResetKernel` row (uniform on the observed fiber). Prove via
  the existing uniform-fiber law definition or mass extensionality: mass
  `1/∏_i (|P_i|!)` for realizing decks and 0 otherwise. `multiPile_card`
  supplies the denominator. Empty blocks contribute exactly one local perm.

For two piles use `roundEmbedMap` and check its evaluation agrees with
this gluing (one lemma for each side). If that comparison is expensive,
first establish the two-pile H equality with the product of two local
bijections directly; retain the general construction for G6. Do not
create a surrogate kernel and then silently call it H.

### 3.3. Mix over actual k, not over independent card subsets

Define the sampled cut law once:

```
cutNoise := (twoPileWK N m hm).map (twoPileCut N m hm)
Cut := permutationActionKernel cutNoise
```

Then `Cut e = (twoPileWK ...).map (fun k => (twoPileCut ... k).trans e)`
by `permutationActionKernel_eq_map` and `map_map`. For input law μ,
`(apply μ Cut).map obs` equals the wK-weighted mixture of
`(μ.map (fun e => obs ((twoPileCut ... k).trans e)))`. Prove by `Dist.mass`
extensionality, `FiniteKernel.apply_mass`, `Dist.map_mass_eq_univ_fiber`,
`Finset.sum_comm`. All sums are finite; do not change the carrier of k.
If the mixture theorem already exists, reuse it. The k variable is
independent of the incoming deck and chosen before applying a deterministic
block swap. Do not replace it by sampling arbitrary independent subsets
from the piles.

For two equally weighted mixtures `Σ_k w(k) P_k` and `Σ_k w(k) Q_k`,
TV ≤ Σ_k w(k) TV(P_k,Q_k). If no library theorem matches the differing
references, prove it once: unfold the mass difference at x, move
subtraction inside the sum (`Finset.sum_sub_distrib`, `mul_sub`),
triangle inequality `Finset.abs_sum_le_sum_abs`, factor nonnegative
w(k), interchange sums. This also follows by applying kernel TV
perturbation to the common wK input. Existing `mixtureTV_le` has a common
constant reference; don't accidentally replace each Q_k by a uniform
allocation (fixed-k allocation is not uniform!). The mixture bound is
≤ the constant prefix budget since the weights sum to 1.

With the ideal pre-shuffle H, identify this mixture with
`twoPilePrecutMixture N m hm d` using H=fiber reset and the definition of
`precutDestAllocLaw`. `twoPile_randomCut_mixture_mass` gives
1/choose(N,m) for every allocation. Use `uniformDeck_pushforward_eq_uniformAlloc_isPartition`
plus the existing allocation cardinality formula to identify it with
`U_deck.map obs`. This is already proved pointwise in the repository;
do not enumerate allocations of 99 cards.

### 3.4. The final triangle is only two terms

Let μ be the law of the actual finite pre-shuffle followed by sampled
cut. Let H be the ideal *terminal* local reset, T the actual finite
terminal shuffle, and U the uniform deck. Establish:

```
TV(μ.map obs, U.map obs) ≤ e_pre
TV(apply μ H, U) = TV(μ.map obs, U.map obs)
∀ d, TV(T d, H d) ≤ e_post
```

The second is the fiber-law identity (deterministic readout and lifting),
using `H` identified above and `U` disintegrated by allocation. The last
is `TerminalReset.rowTV_correctedU_exactProductTV` at N=99,m=50 and
post alphabets `2^17,2^17`; `Gate6Crux.rho99Ideal` is the same H. Use a
row perturbation / common-input weighted TV lemma to get
`TV(apply μ T, apply μ H) ≤ e_post`. Then triangle:

```
TV(apply μ T,U) ≤ e_post + e_pre.
```

No full-order pre-shuffle error appears. No H occurs in the actual
schedule. A common error is to try to bound TV of the actual pre-shuffle
and the ideal pre-shuffle as full decks by e_pre; that is precisely the
false statement that caused the pause. H is only used after the cut,
where the appropriate marginal is sufficient for it.

Concrete witness, using `leftRightsComposite_eq_correctedU` for the
binary repetitions, `projectedPreError_simple_scalar_99_50_49` for the
final arithmetic:

```
16 left, 16 right, one random-size cut, 17 left, 17 right.
TV < 1/1000 from every deterministic d : Deck 99.
Cost = 33*c_left + c_cut + 33*c_right.
```

Use the actual `leftRiffleKernel` and `rightRiffleKernel`, and the above
sampled cut kernel. Make an explicit costed list with four replicate
blocks and one cut. Use the existing `RiffleSchedule` `compList` and
replicate/append algebra (`riffleSchedule_cost` and
`kernelOfCosted_riffleSchedule` are good templates, but do not reuse their
three-exchange prefix). For the new theorem, unfold only the list of
`CostedKernel.step` values, simplify list maps/append/replicate, and
rewrite each pair of local runs with `leftRightsComposite_eq_correctedU`.
Cost additivity is `List.sum_replicate`, `List.sum_append`, `ring`.
A variable cost for sampling k would require a cost model for randomness;
constant per-cut cost is a declared model, not empirical timing evidence.
Keep the already verified bounded optimizer separate until this row-level
certificate is landed. Then add this candidate family with pre/post cost
and certified error, and include it in the reproducible report. The
66-riffle witness improves 68 in the one-cut family, not the unrelated
32-riffle three-exchange schedule or global optimum.

## 4. If this integration stalls, work on G7 now

There is no need to wait for L5 to finish. Use one fixed deck carrier,
plus layouts, rather than another dependent inductive action list.

### 4.1. A constructive arbitrary ordered transfer

A layout is `cap : Fin p → Nat` and `∑ cap = N`. `blockCap` from
`BlockPartition.lean` already defines its position intervals and proves
`blockCap_card`, `memBlockCap_iff`, `blockIsPartition`. For every pile i,
local offset u : Fin (cap i) maps to absolute position prefixCap i+u.
Prove it is an equivalence onto the block subtype: inverse subtracts
prefixCap, `omega` using membership, `Fin.ext`/`Subtype.ext` round trips.
Compose these local maps with `partitionSigmaEquiv` to get a reusable
`(Σ i, Fin (cap i)) ≃ Fin N`. Keep the proof `∑ cap=N` outside the
state type. A transfer is metadata `(src,dst,t,s,d)` with src≠dst,
s+t≤cap src, d≤cap dst. It removes t consecutive ordered cards starting
at local source offset s and inserts them, in their original order,
before old destination offset d. New capacities are `transferCap cap
src dst t`. Use `transferCap_sum` to obtain the new layout's sum proof.

Construct a map NEW local position → OLD local position (pullback).
Here are all branches, with u the new offset:

```
new source:       if u < s, (src,u); else (src,u+t)
new destination:  if u < d, (dst,u)
                  else if u < d+t, (src,s+u-d)
                  else (dst,u-t)
other pile:       (same pile,u)
```

The inverse OLD → NEW is

```
old source:      if u < s, (src,u)
                 else if u < s+t, (dst,d+u-s)
                 else (src,u-t)
old destination: if u < d, (dst,u); else (dst,u+t)
other pile:      (same pile,u)
```

For every branch prove the local bound separately, using the corresponding
`transferCap` evaluation lemma and `omega`. If Sigma equality becomes
difficult, prove equality of first projections with branch identities,
then `subst` the pile label and compare `Fin.val` with `Fin.ext`.
For the round trips use branch inequalities, `simp only [dif_pos,dif_neg,
if_pos,if_neg]` with named local hypotheses and `omega`. Start with
s=d=0 for a front-to-front draw. Add arbitrary slice/insert after that
compiles. Cases t=0 and empty src/dst require no special enumeration;
no branch with a nonexistent local offset is inhabited. Check that t=0
is identity even if s,d differ. For suffix extraction take s=cap src-t;
append has d=cap dst. This is a real ordered physical transfer, not the
uniform-subset oracle.

If the Sigma implementation is still troublesome, use `glueBlocks`
in `Partition.lean` directly. Split the old deck into refined blocks:
(source before, moved source block, source after, destination before,
destination after, each unaffected pile). Construct the corresponding
blocks in the new layout (moved block now occupies destination interval
[d,d+t)). Both families are partitions; each corresponding pair has
identical length. Each local equivalence is translation by the offset
difference, computed as `oldStart + (x-newStart)` for new→old, with inverse
`newStart + (y-oldStart)`. Prove partitions by coverage/unique ownership of
the original blocks and the three disjoint intervals. Then
`glueBlocks newRefined oldRefined ... localEquivs` gives the global
permutation. Use `glueBlocks_apply_member` for evaluations. This route
avoids even explicit Sigma round-trip proof obligations, at the expense
of a few interval partition lemmas. Never use a bare cardinality equivalence
that might reorder the cards arbitrarily: the translation formulas are
essential to the ordered semantics.

Apply the resulting position permutation q to d via `q.trans d`. For
membership, new card at position x is the old card at q(x); state and prove
the local offset evaluation lemmas. They immediately give source list
`take s ++ drop (s+t)`, destination `take d ++ source.slice ++ drop d`,
others unchanged, card conservation (the carrier is a bijection), and
capacity updates. Do not build a list with Nodup and prove Nodup preservation
again for each action; reuse the existing `ChangingPiles`, `DealDraw`, and
`DealBatch` interfaces for any old concrete specializations that need a
bridge. The deck-level representation itself is canonical and invariant.

### 4.2. Heterogeneous run and cost

Use a nondependent action code (draw/deal/discard/return as specializations
of transfer; local shuffle, fixed exchange, no-op if required). Define
layout update from action, recursively `cap(0)=initial`, `cap(t+1)=next
cap(t) (action t)`. Use an explicit legal predicate on the metadata and
hypothesis `∀ t < steps, Legal ...`; do not hide invalid actions as no-ops.
If an infinite `Nat → Action` is inconvenient, use a finite List and a
legal list recursion that threads the layout; keep `Deck N` unchanged.
For kernels at t, legality supplies proof args, and both domain and
codomain are `Deck N`. Reuse `indexedRun` with constant carrier or
`FiniteKernel.compList`. The law on `Deck N` is independent of layout's
type; layout changes are data. For a costed action list prove exactly the
cost sum via structural recursion and existing `CostedKernel` algebra.

Uniform reference preservation for every deterministic ordered transfer
is immediate: q is a permutation, and d↦q.trans d is an equiv on `Deck N`
with inverse d'↦q.symm.trans d'. Push uniform through this equiv. A random
mixture of such position permutations is also stationary. Hence
`indexedRun_reference` / induction proves uniform deck stationarity for
the heterogeneous schedule. At each layout, observation of the uniform
deck is uniform allocation by `uniformDeck_pushforward_eq_uniformAlloc_isPartition`.

Do NOT claim the ordered transfer kernel strongly lumps through allocation
for arbitrary input law. Two decks with same allocation and different
source ordering can have different top cards. What is true: conditional
on a uniform source allocation fiber, the top t cards form a uniform
ordered t-tuple without replacement; the unordered selected set is a
uniform t-subset. Proof via the existing `PositionTupleLaw` or directly
via the local permutation product equivalence in §3.2. For a specified
ordered tuple of distinct source cards, fix t positions and permute the
remaining s-t positions freely. Count `(s-t)!/s!`; for a t-set, sum the
t! orders to get `1/choose(s,t)`. The remaining source order and moved
order are independent uniform conditional on the selected set. This
recovers `transferKernel` at the observed allocation level under the
appropriate uniform-source hypothesis. The destination's concatenated
order need not be uniform conditional on its new membership; explicit
local reset is needed before invoking that hypothesis on later transfers.
Do not assert repeated unordered oracle equivalence for arbitrary ordered
runs. The stationary *global* uniform-deck statement is valid without
such a reset, and is sufficient for a reference-law run theorem.

Add a concrete mixed run with ≥3 piles, drawing, dealing, discarding,
returning/recycling, including empty endpoint piles. Give the actual
ordered state and final layout, plus uniform reference proof. Test the
inverse on a small deck by the exact checker. This is not the entire G7
acceptance criterion; export a generic run theorem and the special case.

## 5. Parallel G5/G6/G8 paths (do not re-prove completed core lemmas)

Reconcile live HEAD against `2026-11-29-closure-acceptance-matrix.md`.
Read the capstone guide's G5–G8 sections and the master plan A/B/C for
remaining exact obligations, not a newer narrower goal. The following
are implementation recipes, not authorization to skip other rows.

**G5 physical fixed-pair exchange.** `FixedPairExchange.lean` already
has `mapPickEquiv`, `fixedPairAlloc`, `fixedPairKernel`, strong histogram
lumpability and the histogram commuting square. Construct uniform
position picks of size t in piles i,j. Map each pick to named-card
subsets using the two restrictions of d; `mapPickEquiv` and product
bijection preserve uniform measure. Pair selected positions using their
increasing local offsets; create t disjoint swaps (or `glueBlocks` on
selected blocks and identity complements). Regardless of pairing, new
membership moves precisely the two selected subsets. Prove pointwise
owner identity and then compare the two pushforwards using `map_map`.
This is the operational Deck→Deck bridge; do not count histogram fibers
again. If the planned physical operation is a *fixed* positional swap
with no random position sampling, the same membership law requires a
preceding uniform within-pile shuffle. Keep those models distinct.
For general histogram reachability use one independent finite equivalence
per color between the corresponding partitions of its cards, then glue
color cells. The reachable law's mass follows by fiber counting: for
compatible capacities and colors, number of allocations is
`∏_c colorTotal(c)! / ∏_{i,c} count(i,c)!`. Use existing
`HistogramCounts`, `FixedPairExchange.cellSet_partition`, and related
transport facts. Avoid the parked raw ProfileCount/A1.2 bijection; if a
particular pending gate depends on it, isolate that dependency and
complete its independent structural part first.

**G6 arbitrary-pile local operations.** With `blockCap` and the local
position equivalences above, embed a local permutation at pile i by
`glueBlocks` with identity on all other blocks. More generally glue the
whole family of local permutations. Prove the global map is multiplicative
by ext on positions, finding the unique owner and using the local
`glueBlocks_apply_member` twice. Prove independent piles commute by
pointwise evaluation (no group-normal-form tactic needed). Membership
preservation follows because each local map stays in its block. Define
finite local shuffle kernels by `permutationActionKernel` of the actual
local pullback law; for cap i=0 use identity directly, cap i=1 also identity.
For positive sizes use `BinaryStableSort` and `compPow_pullLaw` for
zero or more binary steps (a=1 yields identity). The general H law is the
fiber-reset equivalence in §3.2. Per-pile row error is exact single-pile
TV for fair labels, or the known collision bound. For product of many
independent local laws, use the finite product replacement telescope
`TV(⊗P_i, ⊗Q_i) ≤ Σ TV(P_i,Q_i)` (prove two-factor replacement once,
induct over finite list or `Fin (p+1)` splitting). Applying a common
embedding/starting deck contracts TV. Use actual row theorems in the
existing schedule/perturbation infrastructure. Empty piles contribute
zero, no need to demand all capacities positive. Add a genuinely
non-Commander example with unequal piles and an empty pile. Avoid
inventing an abstract membership-preserving kernel as a substitute for
these concrete local shuffles.

**G8 mixing projection is independent of L5.** `MixingBound.lean` already
has `positionSwapKernel_tv_run_uniform_le_min` for arbitrary initial
deck law. The kernel samples an ordered pair of positions (u,v) uniformly
with replacement, including u=v. For current deck d, the map
`(u,v) ↦ (d u,d v)` is an equivalence on ordered pairs, so the named-card
pair law is also uniform. Define the allocation kernel by drawing this
card pair and exchanging its owners (swap the input argument of `owner`);
cardinalities remain fixed because the owner function was precomposed
with a bijection. Pointwise identity:

```
obsAlloc P (swap(u,v).trans d)
  = swapOwners (obsAlloc P d) (d u) (d v).
```

Prove by a card x, `swap` involutivity and `Equiv.trans_apply`; the owner
of x after the positional swap is the former owner of `swap(d u,d v) x`.
Then row equality after projection follows from the pair pushforward
equivalence and `map_map`. Extend to arbitrary initial μ by applying the
kernel composition square (`apply_mass` + finite sum if necessary), and
induct over t. Stationary allocation reference is `U.map obs`, identified
with `uniformAlloc` by the existing theorem. Apply
`Dist.tv_map_contraction` to the full deck run bound, rewrite both laws
through the commuting square. No new mixing-rate proof is needed.

Histogram version: for histogram H_{i,c}, sampling an ordered card pair
from cells (i,c),(j,e) has probability `H_{i,c} H_{j,e}/N^2` (including
the same cell and same card); if i=j or c=e there is no count change.
Otherwise update the four affected entries: remove one from (i,c),(j,e)
and add one to (i,e),(j,c). For positive cell counts the subtraction is
legal. For zero mass cell-pairs a total decode may return the original
histogram, explicitly proving the branch contributes zero. Alternatively
use the existing color-preserving relabel equivalence (`sigmaEquiv` in
`FixedPairExchange.lean`) to prove strong lumpability of the allocation
swap kernel, then `HistogramKernel`'s quotient machinery. This route
avoids arithmetic on dependent reachable histogram carriers. The
histogram stationary law is the allocation law's pushforward, not
uniform over histogram matrices. Compose the two observation squares,
apply contraction again. This projection of the existing quantitative
mixing theorem is a real core G8 result and can be completed now.

## 6. Execution order and closure

1. Resolve the current paused decision by recording §1, keep the goal.
   Resume authorized work; don't ask for a restricted alphabet theorem.
2. Compile the four small marginal/observation lemmas in §2 (fair first
   if needed). Then one fixed-k bound (§3.1), one H=fiber identity (§3.2),
   one random-size mixture (§3.3), one finite terminal triangle/cost
   certificate (§3.4). Update the acceptance matrix with actual theorem
   names only after they compile. This is the next end-to-end milestone.
3. G8 commuting square and G7 fixed-carrier implementation are independent
   fallback branches if an elaboration issue blocks §3. Finish them and
   the rest of G5/G6/G8; return to every still-open nondeferred row.
4. Bias: use the general biased projected theorem against U, explicitly
   label rank vs pullback. Run the synthetic sensitivity grid with exact
   arithmetic (zeros and point masses included). Don't require a false
   full-rank bound, don't silently apply fair GSR formulas to biased
   labels, and don't claim a numerical experiment is a Lean theorem.
   Biased repeated binary rounds require a correctly oriented history-law
   composition theorem, or clearly describe the single a-ary model.
5. Integrate the 66-riffle family and report with the existing optimizer.
   A valid negative result on an extra strengthening is acceptable; a
   failed tactic is not a negative mathematical result. The original
   43/32/17 operational certificates remain valid and must be preserved.
6. Finish the remaining nondeferred G0–G8 obligations, documentation,
   exports, tests, manifest and final audit. Use the acceptance matrix,
   not a count of successful tests, as completion authority. Only the
   operator's existing exclusions are nonblocking. Respect the normal
   harness completion and audit mechanism.

Run the two bundled checkers (`dev/inkling-hints/2026-11-30-capstone/`
and `dev/inkling-hints/2026-12-01-recovery/`). They independently test
finite identities and exact numeric witnesses. Run targeted Lean builds
for the actual theorems on the live checkout; the sketches here were not
compiled. No modification of `.pi-glla` is proposed by this guide.
