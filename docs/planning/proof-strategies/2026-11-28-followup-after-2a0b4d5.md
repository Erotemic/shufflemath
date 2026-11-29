# Follow-up proof engineering handoff: after `2a0b4d53843e`

Basis: the source snapshot at `2a0b4d53843e` and the accepted L0–L6 replacement goal. This is an additive strategy guide, not a replacement goal or a new acceptance contract. Read the current HEAD before applying any suggestion. The parent guides D/E/F and A/B/C remain useful. Exact Python checks accompany this guide; none of the proposed new Lean declarations have been compiled by the reviewer. Names marked **target** are suggestions, not existing API.

## 0. Status and ordering

The source and commits record substantial progress: L1 `RiffleSchedule.riffleSchedule_22_21_cost_and_certificate` (8a109aa); L2a `FiberDisintegration.tv_lift_isometry` (005d9de); general cell-fiber counting, post-reset shell, and `ideal_tv_eq_tv_wStar` (90f763b); `fiberLaw_apply_tv_eq_marginal_tv` and `postResetLaw_tv_eq_precutDestAllocLaw_tv` (4965f86); general-start allocation-conditioned triangle bound (b47a5cf); E.1 `rankEquiv_symm_iff_keyMono` / `rankEquiv_symm_iff_sorted` (53fe8dc). The scalar E.3/E.4 evaluator is `FiniteDeck/ExactTV.lean`. Do not reconstruct any of these results.

Next batches in dependency order:

1. E.2 generic mask sequence ↔ fixed-cardinality subset; semantic label-fiber count.
2. E.3 group by descents, prove triangular prefix invariant. E.4 local and product TV identity.
3. Reuse existing row transport and schedule algebra to certify 16+16 and direct 17-riffle baselines. Close the existing 43-riffle theorem's direct execution corollary as well.
4. In parallel, finish the actual block-cut mixture and ordered-deck finite kernel correction (section 4). Assemble fixed-cut repeated rounds via the existing membership/BL law (section 5).
5. First bounded optimizer on plain executable scalar schedules; then projected prefix/suffix error for the existing inverse stable-sort model (section 6), with a new 66-riffle sufficient witness. Expand finite families and biased scenarios once the base theorem is sound.
6. Finish nondeferred C1–C8/G0–G8 obligations. ProfileCount/A1.2 stays parked; use the alternate cell-fiber counting route in section 8 where needed.

The packaged `.pi-glla/active.jsonl` appears to end in November 24 state for the older goal. It does not establish the live harness state or Inkling's current wall. Do not alter goal state based on this snapshot. The source/commits are better progress evidence. The snapshot's `AGENTS.md` and handoff also contain historical pointers; reconcile the pointer, not the goal. User-authorized replacement goal remains authoritative.

## 1. E.2: isolate the combinatorial equivalence and avoid dependent subtraction

### 1.1 Reuse the exact rank criterion

`GSRF42.rankEquiv_symm_iff_sorted` (check namespace in source) already gives, for `b i = ell (p i)`, global weak monotonicity and strict adjacent growth at descents. `BinaryStableSort.precompEquiv` gives the reindexing equivalence on all label functions. `ExactTV.maskCum` and `maskCum_le_self`, `maskCum_mono`, `maskCum_full` are present. Do not touch the rank implementation.

Define a single mask `e : Fin (n-1) → Bool`; its `true` positions are `(p i).val > (p (i+1)).val`. For the implementation, it is easier to instantiate the generic combinatorics at `n = t+1`, so edges are `Fin t`, with endpoints `Fin.castSucc` and `Fin.succ`. Transport back to general positive n only at the boundary. Use the same mask to define semantic `desc p = maskCum e (n-1)`; prove the bound `desc p ≤ n-1` immediately. Avoid two independently defined descent counts.

**Target `maskCum_succ`:** for `i < n-1`, `c(i+1)=c(i)+if e i then 1 else 0`. The filtered univ at i+1 is the filtered univ at i with exactly the new index inserted. Prove filter equality by `Finset.ext` and `omega`; the new index is not in the old filter, so `Finset.sum_insert` applies. Prove `c(0)=0` separately. This is the only new prefix-count combinatorics needed.

**Target `admissible_iff_adjacent`:** use adjacent inequality `b_(i+1).val ≥ b_i.val + (if e i then 1 else 0)`. It implies global weak monotonicity by induction on the gap and implies strict growth when mask true. Conversely these conditions follow from the existing sorted criterion by cases on e. Work at the Nat-value level; prove global inequalities as a separate generic chain lemma, not while building the subtype equivalence.

### 1.2 Two branches; make the feasible map arithmetic-friendly

Let `d=c(n-1)`. Prove `b_i ≥ c(i)` by adjacent induction for any admissible b. At the last position this proves `a>d` if an admissible b exists. When `a≤d`, the subtype is empty, and `a+n-1-d<n` because `d≤n-1`. The target binomial is zero. Do not attempt to construct an inverse map in the empty branch.

For `a>d`, define `M=a+n-1-d`. An equivalent forward expression to the previous E.2 guide is

```
z(i) = b(i).val + (i.val - c(i.val)).
```

This avoids subtracting a variable prefix count from a label. The complementary prefix `h(i)=i-c(i)` satisfies `h(i+1)=h(i)+(1-e_i)`. Hence `z(i+1)≥z(i)+1`. The last z is at most `(a-1)+(n-1-d)=M-1`; monotonicity bounds every z by it. Construct `Fin M` only after those Nat lemmas are in hand. No arithmetic facts should depend on unfolding an equivalence or a Fintype instance.

For a strictly increasing z: `Fin n → Fin M`, show

```
z(i) ≥ i
z(j) ≥ z(i) + (j-i)     (i≤j)
z(i) - i ≤ M-n = a-1-d.
```

Use the same generic adjacent-gap induction for the second inequality, first from zero for the first, and then the last index for the third. Inverse:

```
b(i).val = z(i).val - i.val + c(i.val).
```

It is below a since `c(i)≤d`; its adjacent growth is at least e because `z(i+1)-z(i)≥1`. `omega` solves both pointwise round trips after importing `b≥c`, `c≤i` and `z≥i`. Use `Subtype.ext`, `funext`, `Fin.ext`. First construct `admissible ≃ {z : Fin n → Fin M // StrictMono z}`. Then do the subset equivalence separately. This isolates most Lean elaboration risks.

### 1.3 Subset carrier: reuse `FixedPairExchange.Pick M n`

`Pick M n` already is the subtype of `univ.powersetCard n`; its `Pick.card` is exactly `Nat.choose M n`. No new Fintype of subsets, no powerset count proof needed.

Forward `z ↦ image z univ`; card equals n by strict monotonicity/injectivity. Reverse the increasing enumeration of the subset. Search pinned Mathlib for `Finset.orderIsoOfFin`, `orderEmbOfFin`, `orderEmbOfFin_mem`, `range` and uniqueness lemmas; use `#check` or `rg` locally (the reviewer does not have the pinned Mathlib installed). Prove a single reusable `strictMonoEquivPick` (**target**) rather than putting sorting logic in the label proof. Require the enumeration to be order-preserving and cover exactly the subset; not arbitrary `Fintype.equivFin`.

If Mathlib's order-iso API is troublesome: use the existing rank machinery to enumerate S. Give elements of S label 0 and other elements label 1, sort by `(label,index)` using `rankEquiv M 2`. For `x∈S` its rank is exactly `#{y∈S | y<x}`, hence `<n`; for `x∉S`, all n elements of S are below its key, hence rank≥n. This follows from the `keyNat_lex` / rank-count lemmas. Restrict inverse rank to the first n slots. It enumerates S in increasing order by `rank_orderReflect` on equally labeled members. Deal with M=0 separately or avoid it here (`a>d`, `n>0` imply `M≥n>0`). No recursion through list sorting required.

Uniqueness of increasing enumerations: if z and w have same image, use the order-isomorphism between their indices induced by equal values. This is a strictly monotone self-bijection of Fin n, so reuse `finVal_strictMono_self_id` from E.1. This avoids a separate first-difference proof. Alternatively compare the count of S-elements below z(i) and w(i), which must both equal i.

### 1.4 Compose the exact cardinality and mass bridge

Restrict `precompEquiv` to the rank fiber by `rankEquiv_symm_iff_sorted`, then the adjacent predicate equivalence, then the two equivalences above. Apply `Fintype.card_congr` and `Pick.card`. The target statement is the cardinality of `{ell : Fin n → Fin a // (rankEquiv n a hn ell).symm = p}` equals `labelFiberNum n a (desc p)` for all positive n,a; no assumptions on descents besides those derived from p. Keep cardinality in Nat. Define a small theorem that `pullLaw` equals `uniformLabels.map (fun ell => (rankEquiv ... ell).symm)` using `Convexity.StdSimplex.map_map`. Apply `FiberDisintegration.mapUniformFiberMass` (already compiled), rewrite `Fintype.card_fun` / `Fintype.card_fin`, and use the cardinality theorem. Rank orientation uses inverse p. Explicitly prove both statements; test a non-involutive permutation (two 3-cycles or n=4 unequal descent/inverse descent), not only identity/reversal.

If subtype instances produce WHNF problems, freeze them via explicit `Fintype.subtype` from filtered univ, use a generic finite-domain theorem before instantiating Fin, and prefer explicit `Fintype.card_congr` to simplifier-driven dependent reduction. Do not raise global recursion limits or start enumerating labels.

## 2. E.3 and E.4: one grouping abstraction for all proofs

The computational definitions in `ExactTV.lean` are already the right ones. Keep the pure arithmetic module independent of permutation theory. Place semantic theorems in a separate importing module to avoid large imports for evaluator compilation.

### 2.1 Worpitzky triangular induction, not permutation insertion

Define semantic `descentIndex : Deck n → Fin n` using `desc≤n-1` for positive n, and `Esem d = Fintype.card {p // descentIndex p=d}`. Use bounded Fin for semantic grouping, Nat for executable prefix. The existing `HistogramCounts.card_as_fiber_sum` is a pattern for the **target** generic grouping theorem:

```
Σ x:X, f(g x) = Σ y:Y, card {x:X // g x=y} • f y
```

Prove via `X ≃ Σ y, {x // g x=y}` (same equivalence already written in `card_as_fiber_sum`), summing through the equivalence and over sigma. Or insert `if g x=y then ... else 0` and exchange sums, using `FiberDisintegration.sum_if_constant`. Specialize Nat/Rat versions as needed; do not derive different giant proofs for both. Check `Finset.sum_fiberwise` in the pinned library first. Handle empty fibers by sum zero.

Apply `card_as_fiber_sum` to ell↦inverse rank, then the exact cardinality, then group permutations by descentIndex. Result in Nat for a≥1:

```
a^n = Σ j : Fin n, Esem j * choose(a+n-1-j,n).
```

With `a=t+1` and `t<n`, prove three coefficient cases before doing sum manipulation: j>t→zero by `Nat.choose_eq_zero_of_lt`; j=t→one (`Nat.choose_self`); j<t→`choose(n+t-j,n)`. Convert the Fin sum to a Nat range using `Fin.sum_univ_eq_sum_range` if available, or a single explicit bijection. Split via `Finset.sum_range_succ`; no enumeration of permutation instances. The result is

```
Esem t + Σ j<t, Esem j * choose(n+t-j,n) = (t+1)^n.
```

**Target prefix invariant** `∀ t≤n, ∀ j<t, (eulerianPrefix n t).getD j 0 = Esem ⟨j,...⟩`. Induct on t, not j. In successor step old j<t values are unchanged by append (`eulerianPrefix_length` is already proved); at j=t, replace each prefix term using IH and the triangular equation. In Nat, `X+Y=Z` directly gives `Z-Y=X`; use `omega` with the sum named, not nonlinear normalization of choose/powers. Prove `countDesc` correctness as a final corollary; out-of-range getD=0 follows from length. Empty n has `eulerianCounts_zero`; handle its singleton law separately. The module docstring currently says semantic bridge open; update only after build.

### 2.2 Exact TV identity via a generic rational algebra lemma

`TotalVariation.vectorTV` is literally half the sum of absolute mass differences, so no overlap/finsupp machinery is necessary. First prove for arbitrary Nat X,Y and positive Nat A,F:

```
|(X:Rat)/A - (Y:Rat)/F| = (absDiff (F*X) (A*Y) : Rat) / (F*A).
```

Show `↑(absDiff x y)=|↑x-↑y|` by cases x≤y, `Nat.cast_sub` with bound, `abs_of_nonneg`/`abs_of_nonpos`. Clear positive denominators once, then distribute across finite sums with `Finset.sum_div` and `Finset.mul_sum`. Specialize Y=1. Uniform mass uses `GSR.mass_uniformDist` and `Fintype.card_perm` + `card_fin`. Group by descentIndex using the same lemma as E.3; replace Esem with `countDesc`. The final formula is `Dist.tv ... = (localTVNum n a : Rat) / localTVDen n a`. Positivity is proved from factorial/powers with a>0, not inferred from a nonzero numerical test.

Product: unfold `distProduct_mass` (check exact lemma spelling) and use `Finset.sum_product`. Group the left and right indices successively, or apply grouping once to their product; the fiber is a product of descent fibers, proved by a pointwise subtype equivalence. In both cases use the same rational algebra lemma with `X=C_left*C_right`, `A=a^m*b^n`, `F=m!*n!`. Export exact `productTVNum/productTVDen` identity. This is not the sum of marginal TV. Uniform product equals uniform on pair type by pointwise masses; do not assume it definitionally. Empty piles: either prove direct singleton product isometry or state positive-pile theorem and later add explicit branches. Keep n=0 scalar regression.

### 2.3 Semantic laws vs executable computation

`native_decide` only on closed numeric terms, or prefer kernel-checked arithmetic if acceptable cost. The closure audit must record native-evaluation trust/axiom footprint relative to the reviewed baseline; it is not automatically kernel-only proof. If large evaluator checks become slow, implement integer cross-products `qnum*den*1000 + ... < ...`; prove equivalence once and evaluate only that. Cache Eulerian rows, not giant type instances. Do not feed `Deck 99`, `Fin (2^16) → Fin ...`, semantic `Dist.tv`, or opaque `Fintype.card` to evaluation.

## 3. E.4 operational transport: make the headline theorem about execution

`Gate6Corrected.rhoRoundFiniteCorrectedU` is already the pushforward of independent left/right pull laws along `roundEmbedMap`. The ideal law is the corresponding product of uniform laws (see `rhoRoundIdealCorrected` and current corrected/ideal identity). `WithinPileOrbit.embed_m_pairInjective` proves the underlying pair embedding injective. Construct a generic injective-map TV isometry via `Function.invFun`/left inverse and two `Dist.tv_map_contraction` inequalities. A finite nonempty source supplies an arbitrary value outside the image; or transport to the image subtype. For the upper-bound certificate alone, existing `Dist.tv_map_contraction` suffices; do not block it on equality. `RelabelInvariance.tv_bijective_invariance` handles composition with deterministic starting deck. Inspect `TerminalReset.rowTV_22_21` for the precise action-map and ideal-H transport. Replace only the collision-bound step with exact product TV.

Use `TerminalReset.terminal_anyDeck_of_row_bound` with the corrected 16/16 law and exact scalar δ. It already carries q3 through all starts. `RiffleSchedule.kernelOfCosted_riffleSchedule` and `leftRightsComposite_eq_correctedU` assemble the literal schedule. Existing `riffleSchedule_22_21_cost_and_certificate` states cost, kernel equality, and TV of the explicitly associated run; add an easy corollary about `FiniteKernel.apply (pointMass d) (kernelOfCosted schedule)` by rewriting comp/run/apply (both 43 and 32). Make the r/s row bound generic so L4 can reuse it. Likewise direct full-deck `BinaryStableSort.compPow_pullLaw` plus relabel invariance yields 17 binary steps and exact TV. For physical **forward** GSR, prove the word/packet rank formula and inverse-convolution composition separately per E.5. Inversion preserves uniform TV but is not permission to substitute forward for inverse in mixed operations.

Independent reference values: q3+product TV(50,49,2^16,2^16) ≈ 0.000904836218; direct TV(99,2^17) ≈ 0.000861710168. The scalar script `check_new_math.py` is the exact source of these values. The sum is a sufficient upper bound, not an equality for the actual three-exchange schedule. RiffleSchedule costs are rational; fixed integer costs can be embedded, or scaled by a common positive denominator without changing minimizer.

## 4. L2/L5 semantic correction: finite shuffles operate on ordered decks

`Redistribution.finiteActualLaw` currently accepts `F_P : Allocation → Dist Deck` and `F_Q : Allocation → Dist Deck`. It is a legitimate model for allocation-conditioned reset operations. However, genuine finite GSR rows from decks with identical allocations generally differ. The simplest regression is zero riffles (point masses at two different within-pile orders). A physical post-phase must not throw away the ordered deck before applying finite riffles.

Add a separate actual ordered-deck API (target names):

```
H_P(d) := fiberLaw (obsAlloc P) ... (obsAlloc P d)
cut_D(d) := pointMass (D.trans d)
actual(d) := apply (apply (F_P d) cut_D) F_Q
ideal(d)  := apply (apply (H_P d) cut_D) H_Q
```

Here both finite F are `FiniteKernel (Deck N) (Deck N)`. Ideal H factors through observation; finite F need not. The existing `postResetLaw` is equal to this ideal row by `apply_comp` + deterministic-map bridge. With row errors δP,δQ use kernel contraction and `apply_tv_of_row_bound` to get the ordinary triangle bound. Stronger: replace terminal F_Q first by H_Q, and then compare F_P vs H_P only after cut and allocation projection, using `tv_fiber_lift`. Exact equality of the projected error to the ideal-suffix TV is F.1. State the row theorem at arbitrary d and lift through mixtures if needed. Do not delete the existing allocation API.

For random cut law independent of order, use the same kernel in actual/reference, average its per-k projected error (`mixtureTV_le` or same-weight kernel row bound); terminal error only once. With no terminal ideal reset, equality with membership TV is not justified, only the projection lower bound and perturbation upper bound.

### 4.1 Close all-start shell and concrete random-size law

`twoPile_randomSizeCut_ideal_apply` is presently an application of `ideal_apply_wStarLaw` to an abstract table-indexed ideal fiber law. It does not mention sampling k or `twoPileSwap`. The Vandermonde normalization and two-pile table characterization are already available. Assemble, do not reprove:

1. For arbitrary start d show `obsTable ... d (D.trans d)` is the movement table of D. On each cell the card set is image under d of the position cell (use `Finset.ext` and `d.injective`, or existing `cell_image_iff`); image card is unchanged. Use the general shell pointwise law to show `postResetLaw ... d D` equals `idealFiberLaw ... d` at that observed table. `constant_fiber_mass` is applicable after identifying shell=fiber and mass constant/zero. This is the generalization of `postResetLaw_eq_idealFiberLaw_refl`, without new orbit counting.
2. Let K=`Fin (min m (N-m)+1)`, define weights by the exact hypergeometric mass and use `twoPile_choose_carrier_sum` for normalization. Prove `k ↦ obsTable ... d ((twoPileSwap k).trans d)` is bijective onto `ReachTable`: inject via entry (1,0), surj via `twoPile_obsTable_eq` and its bounds. `twoPile_wStarMass_obs` proves pointwise that the pushforward of the k-law is wStarLaw.
3. Use `apply_comp`, map/apply law and row equality from step 1 to prove a theorem that the *actual ideal ordered-deck* schedule H; sampled concrete `twoPileSwap`; H is uniform for every d. This also proves that the sampler law has the correct marginals, not just that an abstract ideal table law exists. Be explicit about exact external randomness and sampling/counting costs.
4. Test N=4,m=2, k=0 and k=2; fixed-cut TV is 5/6, not zero. Sampled sizes have weights (1/6,2/3,1/6) and ideal mixture is uniform. Include a nonidentity d and a non-involutive general D so inversion errors cannot hide behind swap involution.

## 5. Finish repeated fixed-cut certificates without expensive deck enumeration

For a fixed partition, define `A_k` on allocations as `apply H` then map concrete cut to next allocation (source allocation input); `H` as fiber lift from allocation; `C_k` as deterministic deck kernel. The commuting identity is `comp H (comp C_k obs) = A_k`, and `comp A_k H = comp H (comp C_k H_obs)` where H_obs is deck-level ideal reset. Prove the equality on rows with `apply_comp`. For any list ks, starting at `obs d`, induct over the list to get final ideal deck law = membership run lifted through H. The fiber-TV identity proves equality to the corresponding allocation TV. Do not use finite actual local phases in this exact identity.

For two piles, the per-allocation row is uniform on all allocations obtained by exchanging exactly k cards, by `twoPile_preReset_mass_closed` (1/(choose(m,k)choose(N-m,k))) and the mismatch theorem. Bridge this to the existing independent-subset kernel **at the allocation level**; the literal positional cut without H is not that kernel. Use `FixedPairExchange.mapPickEquiv`, `fixedPairAlloc_injective`, `fixedPairKernel_mass` and the two-pile membership/alloc equivalence; `BLRefinement.subsetExchangeMembershipKernel_mass[_ite]` gives a matching row on left sets. Prefer this pointwise mass proof to transporting an entire giant Fintype. Explicitly show each left-set S' has unique outgoing subsets S\S', S'\S and size k; inverse union. This gives exact BL chain by already compiled `g4MacroIntertwining` / `uniformFiber_intertwines` and category=initial left set. For 50/49, k=25 three rounds use q3, but prove varying k and general capacities before claiming generic scheduling. Macro state x=#initial left cards remaining left; `x' = x-a+b` with two hypergeometric pick factors. The ideal allocation law is uniform conditional on x by color-preserving relabeling; exact macro TV follows from `fiberLaw_apply_tv_eq_marginal_tv` or the existing quotient square. For arbitrary initial deck use relabeling; for arbitrary mixture use uniform row bound, not an arbitrary initial macro law with an unjustified fiber-uniform hypothesis.

Finite actual ordered-deck phases: telescope replacing last phase first, then each pre-cut phase with its immediately following ideal reset in the suffix. Each row error bounded on all ordered decks; after that contract through rest of suffix. Thus terminal full-order error + sum projected pre-cut errors + exact reference membership error. This closes D.5/F.1 and supplies optimizer candidates. Do not treat ideal reference membership error as an actual lower bound when finite pre-cuts can change membership; only actual projected law provides that lower bound.

## 6. New result for L5: inverse stable-sort prefix/suffix projection (finite counting proof)

The F guide's cross-group bound is for **forward rank**; the existing `pullLaw` is **inverse rank**. This section gives a different, strictly finite proof that applies directly to the existing inverse stable-sort operation with a block exchange. No continuous distribution, asymptotic approximation, or new empirical assumptions are needed. This is a proposed mathematical proof, independently checked in small exact examples, not a compiled Lean theorem. Attribute the underlying GSR and tie-break method to the established literature; do not make a novelty claim for the following elementary bound without a literature check.

### 6.1 Statement and coupling

For n≥2, a≥1, `0<k<n`, let ℓ be iid uniform labels on a symbols. Let p be inverse rank under stable ties (sort by `(ell i,i)`); let p_u be inverse rank with independent uniform priority permutation u (sort by `(ell i,u i)`). Define the selected set `S(p,k) = {p(i): i<k}`. Then

```
TV(law(S(p,k)), Uniform k-subset)
 ≤ min(1, n/(4a) + choose(n,3)/(2 a^2)).           (★)
```

For k=0 or k=n the error is exactly 0. The same bound holds for a suffix of any size by complement (use prefix n-k and the complement equivalence). It is uniform in starting deck because mapping selected positions to card identities is bijective. It does not apply to arbitrary noncontiguous selected rank sets without an additional boundary argument, nor to forward rank merely by inversion.

Reuse `Gate6TieRank.tieRank`, `tieRankLaw_uniform`, `ΩTieRank`, and the common-source construction in `Gate6F.gsrPermutationLaw_tv_le_badLabels`. Map both rank laws through inversion and `selectedPrefix`. Random tie-break inverse permutation is uniform; its prefix image is uniform on `Pick n k`. Prove uniformity by uniform permutations' prefix fibers have size k!(n-k)! via `multiPile_card`, or reuse the existing two-pile membership projection. No enumeration of n! terms.

Let T be the event that the labels at sorted ranks k-1 and k agree. Let B be the event that any three distinct indices have the same label. If not T, every label block is entirely on one side of the prefix boundary: tie-breaking changes order within each block, never selected membership. If T and not B, the boundary block consists of exactly two cards, one selected and one not. Uniform random priority puts each of these two first with probability 1/2, so mismatch probability conditional on this fixed ℓ is exactly 1/2. If T and B, use ≤1. Consequently

```
Pr(mismatch) ≤ (Pr(T) + Pr(B))/2.
```

Prove the uniform half by pairing every priority u with the priority obtained by swapping u-values at these two indices. This is a fixed-point-free bijection interchanging the two strict order events. Do not prove an independence assertion about all priority comparisons; only this one pair is needed. Use `Dist.tv_maps_le_mismatch` for the first inequality.

For B, union bound over unordered three-element subsets. For each triple, probability that its three independent uniform labels agree is `1/a^2`. Count functions on remaining n-3 indices or generalize the existing pair-label counting lemma. The triple carrier can use `FixedPairExchange.Pick n 3` / `Pick.card`. If the unordered version is an elaboration wall, count ordered distinct triples, divide by 6 (prove symmetry) or temporarily use the weaker ordered-triple upper bound. With n<3, B impossible. Cap probabilities at 1 as appropriate.

### 6.2 Key lemma: boundary-tie probability ≤ n/(2a)

**This is the new shortcut; it avoids summing over the a possible labels or proving continuous order-statistic laws.**

For any tied word ℓ, let x=p(k-1), y=p(k); x≠y and ℓ(x)=ℓ(y). Encode the word twice, deleting x in one encoding and y in the other. The target is the set of pairs `(i, labels on all indices except i)`; it has size `n*a^(n-1)`.

For either deletion, the label at zero-based sorted index k-1 of the remaining n-1 labels is exactly the deleted label: before deletion the two adjacent entries at k-1 and k have the same value; deleting either leaves that value at k-1. This statement is about the sorted **label values**, not the arbitrary order of equal labels.

Thus from `(i, remaining labels)` recover the missing label as the (k-1)-th order statistic of remaining labels. Recover the original word and determine which encoding was chosen, since x≠y. The two-encoding function from `T × Bool` to the deletion carrier is injective. Therefore

```
2 * |T| ≤ n*a^(n-1),
Pr(T) = |T|/a^n ≤ n/(2a).
```

This works even when the boundary tie block has more than two elements. B is needed only for the conditional 1/2 mismatch improvement. Combine the two estimates with the coupling to get (★).

**Lean implementation, avoid List deletion if possible:**

- Implement a generic deletion encoding as `Σ i : Fin n, ({j : Fin n // j ≠ i} → Fin a)`. For each i the subtype has card n-1 via `Finset.card_erase_of_mem` or an explicit equivalence with `Fin (n-1)` using `Fin.succAbove`. `Fintype.card_sigma` + card_fun gives n*a^(n-1). Freeze the Fintype locally; no permutation enumeration.
- Prove the injection via uniqueness of the missing label, not a computable inverse. If ℓ has boundary tie value v and we delete one of x,y, among the remaining labels strictly fewer than v are ≤ k-1 in number, and those ≤v are ≥k in number. These two conditions characterize v uniquely: if v<w both met the conditions, `#{label≤v} ≤ #{label<w} ≤ k-1` contradicts `#{label≤v}≥k`. The remaining labels are the same in two colliding encodings, hence v agrees, and the original words agree by function extensionality. Finally the deleted index determines the Bool tag. This eliminates any need to sort the restricted domain or build a dependent list inverse.
- To establish the two counts, use `rankEquiv_symm_iff_sorted` or monotonicity of label values along inverse rank. In the original word at most k-1 labels are strictly below v (ranks <k-1); at least k+1 labels are ≤v (ranks 0..k). Deleting a v removes no strictly smaller label and reduces the second count by exactly one. Map rank-prefix sets through the permutation, use card_image and finite filter inclusions. This is just cardinality of intervals; `Redistribution.card_univ_filter_val_lt` is available (or use Mathlib's Fin interval counts). Keep Nat counts until converting to Rat probabilities.
- For triple-label counting, a helpful generic lemma: for a specified set of t≥1 indices, the number of labelings constant on that set is `a * a^(n-t)` by choosing common label and arbitrary labels on the complement. Prove once with a simple function restriction/gluing equivalence. Gives pair and triple probability, and works for a=1, n=t.
- Conditional mismatch: prove rank-block membership first. `Gate6TieRank.tieRank` is `σ.trans (rankEquiv ... (ell ∘ σ.symm))`; the inverse sorted label order follows by conjugated E.1. Each label block occupies the interval `[#{ell<l}, #{ell≤l})`; prove both ranks and selected-set consequences generically. When exactly two tied at boundary, stable and random order differ iff σ reverses that pair. Count priorities via the involution, then sum over ℓ by `Finset.sum_product`. Do not use the full-permutation equality (it is false when there are same-side ties).

### 6.3 Apply to the canonical block exchange and finite cost optimizer

`twoPileSwap` exchanges a contiguous suffix of the left pile and a contiguous prefix of the right pile. If both local pre-phases are independent inverse stable-sort binary riffles with r,s steps, alphabets a=2^r, b=2^s, the projected membership error is bounded by

```
P(m,n,r,s) = min(1, B(m,2^r)+B(n,2^s)),
B(n,a) = min(1,n/(4a)+choose(n,3)/(2a^2)).
```

If a chosen k is 0 or a whole local pile, replace that side by 0. For a random size, the uniform bound over k suffices, or take its exact average (same independent sampler in actual/reference). Show the local product selection laws push forward to the corresponding destination allocation by the outgoing-pair-to-allocation map. Apply `distProduct_tv_subadditive`; injectivity gives equality for exact product-subset error if later computed, but is not necessary for this upper bound. Compose with ideal terminal reset by the isometry of L2a. Actual finite terminal phase adds its exact **full-order product TV**. This yields an actual ordered-deck finite protocol upper bound only after the section 4 and E.4 bridges compile.

**Exact numerical evidence:** in the one-cut 99-card family (pile sizes 50/49, independent hypergeometric-size deterministic block swap, ideal inverse stable-sort pre/post model, equal unit local-riffle costs and common fixed cut/sample overhead), the old full-order pre+post certificate required 68 riffles. With (★), the new sufficient-bound optimum in that bounded family is 66. A balanced witness is pre 16+16 and post 17+17:

```
B(50,65536)+B(49,65536)              ≈ 0.000382081605494
exact product TV(50,49,131072,131072) ≈ 0.000439538534145
sum                                  ≈ 0.000821620139639 < 0.001.
```

The old certificate's minimum 68 (pre 17+17, post 17+17) has bound ≈0.000879077068289. These are exact arithmetic comparisons, not actual full-protocol TV or compiled bounds. The new independent script checks all 40 small `(n,a,k)` projected laws (n=2..5, a=1..4), 6,520 injective encodings, and 650,748 common-source coupling samples, then checks the bounded search for totals ≤68 with exact Fractions. Run:

```
python dev/inkling-hints/2026-11-28-followup/check_inverse_projection.py
```

The search's pruning is only about feasibility of the sufficient bounds: full-order product TV ≥ either marginal TV, and the projected candidate's bound is known exactly. It never asserts infeasibility of actual shuffle laws. The 66 vs 68 result is a gain within one-cut inverse-model protocols, not a global time or riffle optimum. A direct 17-riffle full-deck competitor may win if physically admissible; the 3 independent uniform-subset exchanges + 32 local riffles may win under another cost model. Do not compare only riffle counts when operations have differing time costs.

### 6.4 Bias and orientation later

Do not apply the uniform-word deletion count with nonuniform word weights. For biased independent labels, a possible weighted deletion argument uses max label atom: each original word mass ≤ p_max times its deleted-word mass, giving `Pr(T)≤n*p_max/2`. Triple ties have probability `sum_l p_l^3`, so the same conditional uniform-priority argument supplies `n*p_max/4 + choose(n,3)*sum p_l^3/2` capped at 1, for iid labels with arbitrary probability vector. This is an optional derivation; check it independently before promotion. If composing independent biased history labels, show the actual lex-history law and multiplication of max atoms and collision moments. For forward-rank fixed selected positions, use F.2's separate cross-group bound and exact full-order TV when available. Do not reuse (★) for forward rank. The fair GSR exact TV formula does not apply to biased labels with an 'effective alphabet'. Conservative pair-collision bound with `sum p_l^2` and independent rounds is enough for first bias sensitivity scenario; preserve model assumptions and do not infer physical performance from synthetic probabilities.

## 7. L4: make the optimizer small, executable, and checkable

Begin with a finite family having a clear scalar representation: direct full-deck riffle powers; terminal-only independent-subset exchanges with documented allowed sizes/counts (the existing three-exchange 50/49 family is a good first instance); one random-size block cut with separate finite pre/post local phases; fixed-cut lists once section 5 compiles. Do not claim all arbitrary pile partitions are handled by this first family. Expand per the active contract and tag any unresolved obligations explicitly. Include zero riffles; include direct candidate only if physical capacity permits. No free perfect resets in the executed candidates, only ideal comparison laws.

Use a plain candidate datatype with Nat counts, operation/model/orientation tags, and scalar config. Example: `direct(r)`, `subsetTerminal(t,k,r,s)`, `randomBlock(preL,preR,postL,postR)`, `fixedBlocks(ks,counts)`; restrict each to actual theorems available. Semantic interpreter (noncomputable if needed) is separate from executable search. Cost: exact integer time units, or rational time table multiplied by common positive denominator; if sampling k changes cost, explicitly choose expected or worst-case contract, add count/sample/setup time. Do not fold the stochastic law into a deterministic average schedule. Verify each `cost` matches `CostedKernel.protocolCost` or the stated expected cost; existing `RiffleSchedule` is a pattern. Return separate error components and which proof justifies each.

Prove `enumerate` coverage for bounds on counts (List.range/Finset.range, nested comprehensions). Define certified predicate as `valid ∧ budget < eps` (strict). The first executable optimizer can be exhaustive; no reason to formalize a complex LP or DP before selection theorem. Fold an option candidate across the list; invariant for `none`: no feasible element seen; for `some b`: b is seen and feasible and every feasible seen c has cost≥cost(b). Prove by induction in a generic scalar module, then specialize to candidates. Include deterministic tie break (lex order or first enumerated) and empty/no-feasible result. Prove Pareto definition: not dominated in (cost,error); for pruning prove replacement domination and coverage of the feasible minimizer, not just that reported frontier points are incomparable. Pareto pruning is safe under additive independent phase costs and errors. When costs depend on prior operation or partition, carry state or use full enumeration.

For big arithmetic, compare rational cross-products with proven positive denominators; native evaluation on counts and integer bounds only. The exact Python script can propose candidates, but Lean must certify selected row soundness and minimum over the declared family. Do not assert actual-TV optimality from sufficient-bound search. Tests: 0/1 candidate, all invalid, ties, exact threshold (infeasible if equality), asymmetry costs, no direct/full deck capacity, one-cut 66 witness, direct 17, terminal 16+16. If reports differ from existing Python, first check orientation, strict inequality, setup/cut overhead and cost scaling.

## 8. L6 foreseeable obstacles: complete core tasks without resurrecting ProfileCount/A1.2

Refer to the A/B/C master plan and active roadmap. The exclusions apply to the specific raw-form ProfileCount route, not an excuse to mark all general histogram results complete. If an actual nondeferred theorem is mathematically dependent on an excluded method, use a new route, not a silent scope change. In particular:

- **C1 explicit general color quotient:** count selected subsets directly by color-cell intersections. For source pile set S and color map, use fibers `S_c = S.filter(color=c)`; selection with count vector x corresponds to a family of finite subsets U_c⊆S_c with |U_c|=x_c. Map U to filters, inverse via disjoint `biUnion`; show filter-of-union recovers each U_c using disjoint color predicates, and union-of-filters recovers U. Count `∏ choose(|S_c|,x_c)` by per-cell `Pick.card` after transporting each S_c to `Fin |S_c|`. This uses the same intersection-cell proof style that already worked in Redistribution, not the parked ProfileCount raw-form subtype equivalence. Guard impossible x and sums explicitly. For pair exchange enumerate outgoing profiles u,v with valid sums k and target `Y_i=X_i-u+v`, `Y_j=X_j-v+u` in Int (or guarded Nat); product count for two picks, disjoint union over profiles. Divide by choose(n_i,k)choose(n_j,k). Reuse `fixedPairQuotient` mass, `mapPickEquiv` and `allocPi_card`. If this clashes with existing APIs, prove directly as a generic partition-of-subsets cardinality lemma in a small module, then map into existing quotient. Do not import the parked module merely because it once compiled.
- **C2 arbitrary piles:** use `multiPile_equivFiber` / `glueBlocks` and local per-pile permutation product; prove all pile actions commute on disjoint positions by evaluating owner and using `Equiv.ext`. Empty piles and zero riffles act as identity; perfect reset is uniform over the fiber by product bijection. Use iterative product-TV subadditivity for arbitrary p; exact product TV for two-pile optimization, not exponential tuple sums as required default for arbitrary p.
- **C3 schedules:** use a generic intertwining lemma for `obs : Deck → Alloc`, `map (K d) obs = Q(obs d)` to lift pointwise to `apply` then lists. Ideal reset absorption/deletion follows from the lift and actual membership law. Avoid a custom recursion for every pair/schedule length. Generic distinct-pair physical swaps require realizability of actual position action and independence of arbitrary pairing *for membership*, not equality of deck laws. Current snapshot has an old `lswk_involution_wip.lean` with dependent Fin branches: if needed, use an equivalence with sum of selected left, selected right, and complement, and conjugate the swap of the two paired subtype summands, fixing complement. This proves involution/bijection without expanding nested `if` proof terms. Or package four region lemmas and apply `congrArg`/`Subtype.ext` before rewriting. Do not infer current Inkling wall from this old scratch file.
- **C5 mixing projections:** prove general position-kernel commuting square by image of positions/card relabel; apply existing mixing bound by contraction. Exact quotient law and sufficient mixing bound are distinct. Non-Commander small cases are essential regression.
- **C6 ordered changing capacity:** keep order in state (indexed transfer, ordered tuple/joint hand), use uniform reference kernels and prove projection to unordered on conditional uniform fibers only. Use `IndexedRun`/`IndexedTransfer`/`JointHand` existing APIs. A deterministic top draw from arbitrary decks is not lumpable to membership: two permutations of same cards can expose different top cards. Show this as a tiny counterexample and then prove the correct conditional statement. For heterogeneous runs use apply_comp and reference perturbation rather than duplicating the whole deck proof for each draw count. Prove capacity conservation explicitly, including empty piles and draw zero.
- **C8/closure:** `Shufflemath.lean` imports `RiffleSchedule`, `Redistribution`, `ExactTV` at this snapshot, but `dev/verify_next_phase.sh` explicitly names RiffleSchedule and not the other two; check whether umbrella build already reaches them and ensure explicit targeted verification of newly promoted semantic modules. Reconcile stale status in `AGENTS.md`/`docs/lean_plan.md` and `docs/agent_handoff.md` in a small documentation commit. Source snapshot includes old/future-dated notes: use commit IDs for progress. Do not mutate active harness state or archive files as part of proof work. End-of-campaign manifest must tie actual exported theorem names and assumptions to each nondeferred contract item; an abstract shell theorem, arithmetic check, or generic conditional bound is not a substitute for its missing operational instantiation.

## 9. Execution and acceptance discipline

For every new batch, name the precise bridge and the smallest proof obligation. Work in a generic abstract finite type before instantiating `Deck N`; separate executable arithmetic from noncomputable law; isolate casts and cardinality before unfolding dependent structures. If a `simp` or `rw` repeatedly tries to evaluate a giant Fintype, freeze the type/equiv, establish pointwise theorem in smaller context, and use `exact` or `calc`. After two substantively identical failures, switch to the alternate representation specified above; checkpoint and work independently if still blocked. Preserve all user work; follow the exact toolchain and coauthor policy. Do not add untested hints to production imports.

Suggested immediate build targets (adjust for newly named modules): `Shufflemath.GSRF42`, `Shufflemath.FiniteDeck.ExactTV`, new semantic module, `Shufflemath.FiniteDeck.RiffleSchedule`, `Shufflemath.FiniteDeck.Redistribution`, and affected importers. Run `lake exe cache get` as documented, no `lake update`. Then standard `./dev/verify_next_phase.sh`, `python dev/inkling-hints/2026-11-28-literature/check_new_math.py`, the new script, and relevant Python tests. Capture actual diagnostics locally. At closure perform full semantic and transitive axiom-dependency audit of headline theorems (compare allowed baseline, including native computation if used). During development do not add routine bulk axiom scans. No global actual-TV optimum, no empirical claims or novelty claims, no Deck99 enumeration.

The reviewer ran the new exact Python checks successfully against the source snapshot. The reviewer did not have Lean/Lake or the pinned Mathlib build cache, so no new Lean proof code is claimed compiled. All theorem sketches above are targets and mathematical hints to implement and check, not new canonical results.
