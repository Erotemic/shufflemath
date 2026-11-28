# A. Finish G5 and general physical fixed-capacity shuffling (C1–C3)

Read the master plan first. These are proposed proof instructions on top of `05ddae6`, not completed Lean declarations. Do not resume the two-color `ExchangeFiber` proof: it is complete at its own scope. The following argument avoids its dependent Sigma obstruction altogether.

## 1. C1a: prove the profile-count theorem on an arbitrary finite subset

Goal (schematic Lean; use your usual `classical`, `open Finset`):

```
-- `s` is a pile's card identities, NOT the entire deck.
-- `a` is a proposed vector of outgoing color counts.
profile S color U j := (U.filter (fun x => color x = j)).card
chooseProfileFamily S color k a :=
  (S.powersetCard k).filter (fun U => ∀ j, profile S color U j = a j)

-- for `∑ j, a j = k`:
(profileFamily S color k a).card =
  ∏ j, Nat.choose ((S.filter (fun x => color x = j)).card) (a j)
```

Use this *same* lemma for both outgoing piles, with S specialized to `pileCard A i` and `pileCard A j`. This is not a theorem requiring `p=2` or `c=2`. No proof by induction on the number of colors is necessary. The construction below is the actual proof.

### A1.1. A family of ordinary finite sets, no dependent types

Let `C j = S.filter (fun x => color x = j)` and `B j = (C j).powersetCard (a j)`; every B j is a `Finset (Finset (Fin N))`. Define

```
T := (Finset.univ : Finset (Fin c)).pi B
```

`Finset.pi`'s elements may be functions on the membership subtype of `univ`; use its actual signature in pinned mathlib. DO NOT switch to a Fintype of a dependent product of subtype inhabitants. `Histograms.allocPi_card` already uses exactly this `Finset.pi` pattern. For each family u in T, form `union u := univ.biUnion (fun j => u j (mem_univ j))` (adjust the accessor according to `#check Finset.pi`). For each U in the profile family, form `split U j _ := U.filter (fun x => color x = j)`.

1. Membership in T gives `u_j ⊆ C_j`, `card u_j = a_j` by `Finset.mem_powersetCard`.
2. Distinct C_j disjoint: if x belongs to C_j and C_l, `color x = j` and `color x = l`. Therefore the u_j disjoint. Use `Finset.card_biUnion` and the hypothesis `sum a=k`. The union lies in S.
3. The filtered union at color j is exactly u_j. `ext x; constructor`; for forward membership get index l from `Finset.mem_biUnion`, show `color x = l` by its subset, compare to `color x=j`, substitute. Reverse uses the j term. This proves union is in the required profile family.
4. If U belongs to the profile family, then each filter is a subset of C_j with the prescribed size, so split U is in T.
5. `union (split U) = U` by extensionality: each x∈U is in its actual color cell, and all filters are subsets of U. `split (union u) = u` by the filtered-union lemma and function extensionality (include proof argument if necessary).
6. Use `Finset.card_bij` between T and profile family, using the two round trips above. Alternative: prove `T.image union = profileFamily …` and `Set.InjOn union ↑T`; then `Finset.card_image_of_injOn`. If the `Finset.pi` binder frustrates you, use `Finset.univ.filter` over ordinary functions `Fin c → Finset (Fin N)` with membership in B at each j, and relate it to `Finset.pi` by forgetting membership proof. No dependent Fintype.
7. `Finset.card_pi` and `Finset.card_powersetCard` immediately yield the product. Empty colors and zero a work; if a_j>|C_j|, the powersetCard is empty and choose is zero, so the identity still holds. The condition `sum a=k` matters; without it the product can be nonzero while no legal subset exists.

The slightly more generic version for a finite type X and index type I has exactly the same proof and is reusable for transfers. Keep it small and independent of `Allocation`, even if a first implementation uses `Fin N` and `Fin c`. Suggested module `FiniteDeck/ProfileCount.lean` importing only relevant combinatorics. Build just that first.

### A1.2. Transport along the already-proved choice equivalence

`mapPickEquiv A i k : Pick (n i) k ≃ pileCardSet A i k`. Define profile of a pick as profile of `mapPick A i u`. The set of picks with a given profile has the same cardinality as the subset family in A1.1: restrict the equivalence to profile predicate, or map `Finset.univ.filter` through `mapPick` using `Finset.card_image_of_injective`. Surjectivity uses `mapPick_pickOfCardSet'` (do NOT write another inverse witness). Then `card(profile fiber) = ∏_j choose(ownerHist color A (i,j), a_j)` after `ext` on the color-filtered pile and `ownerHist`. The denominator is `Pick.card (n i) k`; nonempty via `Pick.nonempty` or `fixedPair_nonempty`. Use `GenericPairObservation.uniformMap_mass_card` for uniform pick law; its codomain need not be finite. First prove the cardinality lemma, then rational mass lemma. No normalize sum by hand.

If you use `Fin c → Fin (k+1)` for profile, the bound `card(U.filter …) ≤ k` follows from `Finset.card_le_card (filter_subset …)` and `mapPick_card`. For an arbitrary vector, use natural counts first, and transport the bounded vector only at the bridge to `histogramTransitionC`. Prove a `profile_total` lemma via `card_biUnion` for ∑ counts = k; use it to discard irrelevant vectors. The fallback is to use raw functions `Fin c → Nat` and a finite `Finset.image` of observed profiles, then extend to all bounded vectors with zero outside the image. Never give raw Nat or Int a Fintype instance.

## 2. C1b: factor the full kernel into independent profiles and a deterministic update

Let H be the full signed histogram and a,b outgoing profiles for piles i,j. Define a function on any signed H, any vectors of Nat counts:

```
profileUpdate H i j a b (l,h) :=
  H(l,h) + (if l=i then (b h : Int) - a h else 0)
         + (if l=j then (a h : Int) - b h else 0)
```

Define on raw `Int` tables first. Prove the pointwise update for `fixedPairAlloc`:

- `fixedPairOwner_filter_i` gives `(pileCard A i \ U) ∪ V`.
- Filter at arbitrary color h, distribute filter over sdiff and union by `ext` and `simp only [mem_filter, mem_union, mem_sdiff]`. The filtered U is a subset of filtered pile i, V disjoint from it, so use `Finset.card_sdiff_of_subset`, `card_union_of_disjoint`. Cast to Int only after subtracting a known smaller number (`Int.ofNat_sub` with bound; or `omega`).
- `fixedPairOwner_filter_j` is the symmetric equation. Other pile from `fixedPairOwner_filter_other` unchanged. Split on l=i, l=j, neither, using hij. This is precisely the generalization of `TwoPileHist.exch_pile0_colorZero` and `HistogramKernel.signedHist_swap_update`. No pointwise arithmetic on illegal selections is needed.

Let P_i and P_j be actual pushforwards of uniform picks to their respective profile types. For a legal A prove

```
(fixedPairKernel A i j k …).map (signedHist color)
  = (distProduct P_i P_j).map (fun (a,b) => profileUpdate (signedHist color A) i j a b)
```

If profiles are raw Nat vectors use `distProductFinsupp` instead of `distProduct`. Better: bounded vectors as above, use `distProduct` and the existing `Finite.distProduct_map_comp`. Steps:

1. Express uniform on `Pick_i × Pick_j` as product of uniforms. Look for the existing uniform-product lemma in `GSR`, `HistogramKernel` or use mass equality with `distProduct_mass`, `mass_uniformDist`, `Fintype.card_prod`; denominators nonzero by legality. Prove this generically on arbitrary finite inhabited types.
2. Use `Convexity.StdSimplex.map_map` to push the noise through profile-pair map. The equality of composed functions is the signed update just proved. Keep the `map` carrier abstract; no rewrite over allocation Fintype.
3. Apply product map composition to factor independent profiles. This is the distribution-level bridge. **Do not prove equality of two newly normalized scalar sums by comparing their total mass.**
4. To derive point mass at destination raw H', use `GSR.map_uniform_mass` or mass-map sum over finite domain (`Dist.map_mass_eq_univ_fiber` requires uniform? inspect exact signature). For general product law use `FiniteKernel.map_det_join_eq_map` plus `apply_mass_dom` (domain finite, codomain not necessarily). Expand product mass and use A1.2. Restrict to profiles with `sum a = sum b = k` because outside has zero mass. The resulting exact formula is

```
Q(H,H') = sum_{a,b : sum a=sum b=k, profileUpdate(H,i,j,a,b)=H'}
    [ prod_h choose(H_i,h,a_h) * choose(H_j,h,b_h) ]
      / (choose(n_i,k) * choose(n_j,k)).
```

Proof of `0` outside support: if any outgoing count is greater than the current cell count, its choose factor vanishes. Therefore we can either include explicit guards or let impossible terms vanish. The guard is compulsory if using `Nat` subtraction *inside a reindexing*; the signed update avoids that issue. Zero exchange `k=0` gives exactly identity; all selected cards exchanged between equal full piles gives swap of rows; same category both directions may leave H unchanged even when allocation changes. Include these regression cases.

5. **Reachable quotient:** `fixedPairQuotient_at` states row pushforward through `histObserve`, which is a subtype of raw signed table. Map it through Subtype.val; reduce via `map_map`. Obtain `Dist.mass` on raw H' equals quotient mass at h' by injectivity (`cancel_map_leftInverse` for law equality, mass injective map lemma or `uniformMap_mass_card` on noise). Do not construct a quotient using a second `Classical.choose` of the same representative; use existing `fixedPairQuotient`. All stationarity, stochasticity and reversibility theorems already apply. This step is a corollary of existing APIs, not another combinatorial proof.

Acceptance: a public generic normalized row-mass formula with arbitrary p,c,N,n and feasible k. Compile and show 3 piles/3 colors, k=0, empty colors, m=0 as examples. A standalone scalar kernel formula is not this gate. The latest 2-pile/2-color theorem can be derived as a corollary, optionally migrate old proof after clients compile.

## 3. C1c: feasible margin tables and actual stationary masses

Existing `histogram_fiber_card` and `histogram_stationary_mass` need a reachable witness A0. Do not re-prove the factorial identities. Prove reachability for **every** natural table H with row margins n_i and column margins r_j (`r_j = card(colorPartition color j)`). The proof is constructive using the library already built:

1. For each j, `∑ i, H(i,j) = r_j`. Use `blockCap r_j p (fun i => H(i,j))` and `blockIsPartition`/`blockCap_card`. This partitions Fin r_j into p piles of target sizes.
2. Choose an equivalence `Fin r_j ≃ {x // x∈colorPartition color j}` by equal cardinality; transport each block to actual card IDs using `.image (fun z => (e_j z).val)`. Within each j disjoint and covers color class; distinct j disjoint. All cell sets have prescribed H(i,j).
3. Define C_i = `univ.biUnion (fun j => cell i j)`; then C is partition of Fin N. `card C_i=∑ j H(i,j)=n_i` by disjoint-union count. Use `Allocation.ofPartition` and transport capacities with a single `funext` equality. Alternative define owner by unique cell's i and prove capacity, avoiding a cast. Prove `ownerHist color A (i,j) = H(i,j)` because C_i filtered by j equals cell(i,j). Empty cells valid. If N=0,c=0, vacuous partition and `0!` = 1; if N>0 and c=0, no color map exists.
4. Conversely, existing `lump_pileTotal`, `lump_categoryTotal`, and `ownerHist` show all observed H have valid margins. Use raw Nat function equality and signed casts once. Thus an equivalence between reachable hist subtype and margin-valid bounded table subtype exists. Define equivalence using `Equiv.ofBijective` and the two round trips, rather than independently normalized state spaces.
5. Given reachable h, choose A0 from h.property. `histStationary = uniformAlloc.map histObserve`. `ReversibleQuotient.uniformPushforward_mass` (or generic uniform pushforward) gives fiber-card/total-card. Equivalence between fiber of `histObserve` at h and fiber of signedHist at h.val is simply `Subtype.ext`. `histogram_stationary_mass` now gives

```
mass histStationary h = (prod_i n_i! * prod_j r_j!) / (N! * prod_{i,j} H(i,j)!).
```

Convert cell counts to H via h.property. Keep division-free identities as Nat and only cast in last proof. No huge factorial evaluation. This is actual `Dist.mass`, not just an equality between two ratios. No witness A0 parameter in final theorem except the reachability proof already stored in h. Stationarity and balance exported by `fixedPairQuotient_stationary` and `_reversible` immediately specialize. Normalization automatic.

## 4. C1d: recover the two-pile/general-c and Bernoulli–Laplace models by restriction

For p=2 with left capacity m and color totals r, a full valid table is determined by X_j=H(0,j), because H(1,j)=r_j-X_j. Build equivalence to subtype of `validHistSetC c m r` using C1c. Map existing general quotient under it. C1b gives exactly `histogramTransitionC` by substituting rows, reducing signed update to Nat on legal profiles. Bounds X_j≤r_j and a_j≤X_j permit subtraction; discard zero-product invalid terms **before** `omega`. `validHistPiC` agrees with factorial stationary formula by choose-factorial theorem (use division-free multiplication). This makes the scalar `MultivariateVandermonde` theorem a correct computational view; retain until bridges compile.

For c=2, fixed pile m and marked population r0, X determined by x=X_0; X_1=m-x. Show x is in support max(0,m-(N-r0)) ≤ x ≤ min(m,r0). Use `BLState` encoding as in `BLRefinement`, not an invented new Fin index. In C1b sum over outgoing profiles `(a0,k-a0),(b0,k-b0)`, collapse sum by `b0 = y-(x-a0)` with validity guards. Use general transition numerator theorem, or directly reindex to its legal outgoing range. `k=0` and degenerate population cases not covered by an `ExchangeAdmissible` premise are separate trivial chains. Do not state all BL admissibility for cases outside it.

Check that the prior 2-pile numerator theorem is *not* needed for the general proof; it is a useful regression. Reuse its local filter identity only if helpful. Goal is all three representations equal, not another normalization proof.

## 5. C2a: local permutation embedding and the arbitrary-pile orbit

Use a fixed position partition `P : Fin p → Finset (Fin N)` with `hP : IsPartition P`, n_i = card(P i). `obsAlloc P hP d` already maps d to the allocation. Choose e_i : Fin n_i ≃ ↥(P i) by card equality. If positions are contiguous and physical order matters, e_i **must be increasing** (use `blockCap`, `prefixCap`, addition on Fin); a classical arbitrary bijection gives an abstract indexed stable sort, not necessarily physical contiguous GSR. Prove increasing enumeration for arbitrary P by sorted positions, or first implement contiguous blocks and then explicitly parameterize the ordered pile enumerations. Do not hide order in `Fintype.equivOfCardEq` when claiming physical riffles.

For σ_i : Perm(Fin n_i), define local perm on ↥(P i) by `e_i.symm.trans (σ_i.trans e_i)`. Glue family via `glueBlocks P P hP hP`. For a single pile i use identity on all others. Define this family with dependent `if j=i` and equality recursor only at the definition; expose the two evaluation lemmas on membership, then never unfold the recursor in probability proofs. Alternatively define noise on `Equiv.Perm ↥(P i)` and transport from Fin n_i only once.

Required pointwise lemmas:

- each image P_i preserved (`glueBlocks_preservesEveryPile`); obsAlloc invariant via `obsAlloc_eq_iff`;
- embedFamily sends identity to identity; sends multiplication of families to product in same order; single embed similarly; disjoint embeddings commute. Prove by `Equiv.ext` and for each x choose its unique pile from hP, then use `glueBlocks_apply_member` twice. Test orientation with `(act σ d) x = d(σ x)`. This is pullback, so do not reverse convolution order accidentally.
- uniform local orbit covers exactly obsAlloc fiber: for d and d' same allocation, `g = d'.trans d.symm` (maps a new position x to old position d⁻¹(d'(x))) preserves each P_i and `g.trans d=d'`. Restrict g to every P_i, transport to Fin n_i by e_i. Injectivity of glued-family action follows by canceling d and pointwise evaluating on P_i. Package as equivalence `((i : Fin p) → Perm (Fin n_i)) ≃ {d' // obsAlloc d'=obsAlloc d}`. `multiPile_equivFiber` already provides an equivalence via local bijections; compose with each fixed restriction of d rather than manually proving inverse if easier. Either route gives a generic proof, independent of N=99.
- Uniform product/per-pile laws correspond to uniform orbit, hence `H = comp (deterministic obsAlloc) (fiberLaw obsAlloc hsurj)`. Follow `UniformOrbitLaw.uniformOrbitLaw` literally: map by equiv, map by subtype val, use `uniformFiberMapEqFiberLaw`. Surjectivity of obsAlloc follows from `obsAlloc_fiber_equiv` and `multiPile_equivFiber` plus equal-size e_i to cards; avoid re-proving cardinality. If dependent product distribution elaborates poorly, use sequential one-pile uniform resets: after each independent noise, the joint tuple of chosen local perms is uniform (induction on finite index list; product theorem). Prove the deterministic equivalence first, probabilistic law second; the proof must stay symbolic in N,p.

## 6. C2b: arbitrary-pile GSR collision bound and real binary schedule

For pile size zero, define noise to be pointMass identity, error 0; for n=1 likewise error 0 (or use `BinaryStableSort.pullLaw` with positive n). For positive n use `BinaryStableSort.pullLaw n (2^t) …`. By `powConv_pullLaw`, this equals t independent binary pullback shuffles, including t=0 identity (check the existing a=1 lemma). Lift using embed single-pile homomorphism and `convOfPow_map_comp`, `compPow_pak_eq_pak_powConv`. For the two-pile case reuse `_22_21_eq_perPilePowConv` instead of re-proving binary composition.

Use `gsrPermutationLaw_tv_bound` then inversion TV invariance (`Gate6K1Bridges.perm_inverse_tv`), deterministic map contraction, and action on arbitrary current d. For each pile i, TV(row finite i,row ideal i) ≤ choose(n_i,2)/2^t_i. No Fintype on a gigantic product is needed. Compose one pile at a time over `List.finRange p` using `FiniteKernel.apply_comp`, `KernelReset.apply_tv_of_row_bound`, `Dist.kernel_contraction` (or support contraction and `tv_eq_tvFinsupp`). Prove by induction on list: compare running first same input through two kernels, add row bound; then apply common suffix (contraction). Either order works if telescope matches step convention. Sum only the per-pile errors. Clip at 1 with `Dist.tv_le_one`. Keep `rowBound` generic, then instantiate N and P. `TV` under injective embedding is even equal; inequality suffices.

Cost schedule: one action per binary riffle, not one per large alphabet. `List.replicate t_i (binaryStep i)` flattened in order, exact cost ∑ t_i c_i (include zero costs). Proof by list induction. `compList` executes in list order. Prove collapsed large-label law equals explicit repeated binary list. Different pile actions commute but do not require rearranging list unless proving equivalence to simultaneous schedule. Use deterministic kernel algebra on generic types rather than expanding distributions at `Fin 99`.

Acceptance C2: exported arbitrary partition local kernel with explicit ordered enumeration, physical (inverse-GSR) t-fold semantics, uniform reset identity, all-d TV comparison, p=0/N=0 and n_i=0 legal. Show specializations to 50/49 and 6/4/2. Forward GSR separate B §1.

## 7. C3a: literal random position exchange on arbitrary P

Let i≠j and legal k. Sample fixed noise `Pick(n_i,k) × Pick(n_j,k)` uniformly. Enumerate selected positions in each pile via e_i,e_j; pair them by increasing index (or any deterministic bijection of the two selected sets). Define permutation on positions as product of k disjoint transpositions; identity outside selections. Use equivalence between two k-card selected subtypes (`Fintype.equivOfCardEq` allowed here since matching choice has no effect on membership); define swap as mapping first subtype via bijection, second via inverse, all other positions fixed. Show involution by three cases. This pointwise proof does not need a matrix or permutations enumerated. Ensure k=0 yields identity. `LiteralSwapKernel`/`PhysicalSwap` provide two-pile precedent.

Fix d. Map selected positions to card sets by d. This gives a bijection of pick sets onto k-subsets of `pileCard (obsAlloc d) i` because `obsAlloc_pileCard` identifies it with P_i.image d. Compose this with `(mapPickEquiv A i k).symm` to obtain an equivalence on the SAME noise type. Its uniform law is unchanged. Apply `GSR.map_bijective_uniformDist` with product of these pick reparametrizations. The literal swap's observed owner function equals `fixedPairAlloc A i j k` at the reparametrized pick, by case analysis on x membership of U,V, outside. Use `Subtype.ext`, `funext x` and `fixedPairOwner_filter_i/j/other`; never compare `pileEquivOf` choices definitionally. Consequently the *deck* swap S and allocation Q satisfy `S Pobs = Pobs Q` (kernel composition in execution order). This is the only difficult membership bridge. No probability factor depends on the initial ordering within each pile. Q already has symmetry, quotient, stationarity.

## 8. C3b: generic terminal reset, exact macro-TV and finite schedule

Use row-composition notation: P = deterministic observation Deck→Allocation; U = uniform fiber lift Allocation→Deck; H=P U; U P=I (`fiberLaw_recovers`). Let each S_i actual random swap and Q_i its allocation quotient. `S_i P=P Q_i`. Let J any membership-preserving local kernel, so `J P=P`. For any finite interleaving T of swaps S_i and locals J, prove by list induction

```
T P = P Qlist
T H = P Qlist U = Slist H.
```

At each head, use `comp_assoc` and the square, or local preservation; empty list identity. This proves terminal reset deletion for *varying i,j,k*, not just 25-card repeats. H is a special J; no need to prove `H S_i=S_i H` (usually false). Do not delete locals from finite schedule when there is no final H / local-error bound. Use the genuine state-dependent kernels; intermediate locals can be arbitrary even if nonuniform, as long as their membership square holds. Here physical swaps use uniform independent selections, not deterministic fixed cuts (B §5).

`uniformDeck = uniformAlloc U` by uniform allocation projection and uniform fiber disintegration (`FiberDisintegration.marginal_comp_fiber_eq_uniform`, `AllocationProjection.uniformDeck_pushforward_eq_uniformAlloc`). Lift is TV isometry by `FiberLifting.tv_apply_eq_of_leftInverse`: contraction U one way, P back other way. Thus exact equality

```
TV(mu T H, uniformDeck) = TV((mu.map obsAlloc) Qlist, uniformAlloc).
```

Replace final H by finite arbitrary-pile F with row TV ≤ δ (C2). For any μ and T, triangle plus `KernelReset.apply_tv_of_row_bound` yields ≤ allocation residual + δ. This is master theorem. Prove first for generic X,Y,P,U and schedule square, then instantiate, no explicit sums on full decks.

### A further powerful reduction: arbitrary starting allocations need only p categories

For fixed deterministic deck d0, use categories = original allocation owner A0.val (c=p). Its initial histogram H0 is diagonal with H0(i,i)=n_i and all other entries zero. Any allocation with this histogram must put every card into its original pile, so fiber at H0 is singleton {A0}. Proof: for card x with category j, if its new owner l≠j the (l,j) cell contains x and hence has positive count, contradicting H0 off-diagonal zero. Conversely A0 in its own fiber. Thus uniform histogram fiber lift at H0 is exactly pointMass A0.

Each Q_i is strongly lumpable and reversible with uniform allocation stationary; `fixedPairQuotient_uniform_fiber_lift` gives `U_hist Q_i = R_i U_hist`. Compose these for arbitrary lists (not only powers of same Q). Thus allocation output from A0 is precisely the histogram run from H0 lifted uniformly. Uniform target is histogram stationary lifted. Apply TV isometry again. **For arbitrary many fixed piles, exact ideal full-deck TV from a deterministic start is the TV of a histogram chain with p original-pile categories**, using C1 explicit formula. This is the multi-pile generalization of the 50-state Bernoulli–Laplace reduction. No need to introduce each card as its own category unless desired. Because random position permutations are relabeling-equivariant, deterministic-start distance independent of identities; worst-case = reference-start, mixtures bounded by convexity. Arbitrary initial μ can use allocation bound directly; cannot claim equality for arbitrary histogram projection of μ unless its allocation law is fiber-uniform.

This theorem makes concrete finite optimization feasible without factorial-size state spaces. Examples: 3 piles capacities (2,2,2), two swaps (0,1),(1,2); prove exact formula equality in small example. Then general n. Do not infer mixing for all schedules from stationary quotient (e.g. a pile never touched). C5 gives one unconditional mixing family.
