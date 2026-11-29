# E. Exact Bayer--Diaconis GSR: count labels, then invert the triangular identity

Attribution: `bayer1992dovetail` for exact riffle probabilities and composition; `aldous1986stopping` for the collision method; `fulman1998biased` for unequal label probabilities. The Eulerian/Worpitzky identities are classical; the point of this guide is a proof-engineering route to exact finite certificates. Do not prove an asymptotic cutoff theorem as a prerequisite. All calculations are exact integer/rational; 99! states are never enumerated.

## E.0 Orientation, domains and theorem interfaces

In the actual library `rankEquiv n a hn ell : Equiv.Perm (Fin n)` sends old index to rank in lex order `(ell(i),i)`. `PermutationLaw.gsrPermutationLaw` is its distribution; `BinaryStableSort.pullLaw` is its inverse, the sorted-list new->old permutation. For a physical forward GSR interleave, draw a word of a labels of length n, use its label counts as packet lengths, and output the next unused card of the indicated packet at each position. The old index at output position i equals `rankEquiv ell i` (number of positions of smaller label, plus number of earlier positions of that label). Thus the forward physical position pullback is the rank law. Both laws have the same TV to uniform (inversion bijection), but their actions in a mixed schedule differ. Prove this equivalence once with the source-word convention; don't silently relabel the existing stable-sort certificates.

For n>0, a>0 and permutation p in new->old stable-sort orientation, let d(p) count adjacent descents `p(i) > p(i+1)` (i=0..n-2). Main target:

```
Dist.mass (BinaryStableSort.pullLaw n a ha hn) p
 = (Nat.choose (a+n-1-desc p) n : Rat) / (a:Rat)^n.
```

For the rank law at permutation sigma use `desc sigma.symm`. For n=0, only empty deck, TV=0; add the trivial branch separately rather than forcing old rank lemmas with `hn`. n=1, d=0, choose(a,1)/a=1. a=1, identity only. Since d<=n-1, a+n-1-d>=a>=1, so the upper choose argument is nonnegative (may be <n, giving zero). Be very deliberate about parentheses in Nat subtraction. In particular `a-1-d` can saturate for d>=a; branch before using it. Never divide by a zero alphabet.

## E.1 Sorted-key characterization (no List permutation manipulations)

For fixed p and labels ell, abbreviate b_i=(ell(p i)).val. Prove:

```
(rankEquiv n a hn ell).symm = p
  <-> forall adjacent i, b_i <= b_(i+1)
          AND (p(i)>p(i+1) -> b_i < b_(i+1)).
```

Recommended Lean steps:
1. Prove equality of the rank inverse iff `∀ i j, i<j -> keyNat ... (p i)<keyNat ... (p j)`. Forward: `rankOrderKeys_monotone` or `rank_orderReflect` with `rankVal_rankEquivSymm`. Reverse: the function `r ↦ rankEquiv ell (p r)` is a strictly monotone self-bijection of `Fin n` by `rank_orderPreserve`. A strictly increasing self-bijection of a finite initial interval is identity. Prove the latter elementary lemma once: `f(i)>=i` by induction using strict increase, `f(i)<=i` by apply same to inverse (inverse strict monotone follows by order reflection), or prove all values via cardinality of initial segments. Search pin for `OrderIso` lemmas before making new infrastructure. This avoids requiring equality of lists or reproducing rank sort.
2. Adjacent strict key inequalities imply all strict inequalities by induction on j-i. Use Nat-indexed intermediate lemma `i<j<n`; convert to `Fin` only at endpoints (`Fin.castSucc` and `Fin.succ` on `Fin (n-1)` or use `n=t+1`). `omega` handles bounds; transitivity handles order. Avoid dependent rewriting of Fin proof terms with `simp` across arbitrary n.
3. `keyNat_lex` says adjacent key order iff smaller label or (equal label and smaller card index). Since p injective, adjacent p values differ. Split `p(i)<p(i+1)` vs `>`; convert to weak label inequality plus forced strictness at descents. This is the entire semantic characterization; the labels are in ordinary `Fin a`.
4. Use a coordinate reindexing equivalence `ell ↦ fun i => ell (p i)`, inverse `b ↦ fun x => b (p.symm x)`. Existing `BinaryStableSort.precompEquiv` can be reused. Restrict equiv to subtype satisfying adjacent inequalities. Proof of round trips pointwise `Equiv.apply_symm_apply`; no Fintype unfolding.
5. If inverse rank law map composition obstructs mass theorem, first prove `pullLaw = uniformLabels.map (fun ell => (rankEquiv ... ell).symm)` using `StdSimplex.map_map`. Apply `mapUniformFiberMass_seed` (D.1). No numerical label enumeration in Lean.

## E.2 Count admissible label sequences by shifted subsets

Use one generic combinatorial lemma for arbitrary required-increase mask e_i in {0,1}, i=0..n-2. Define cumulative count

```
c(i) = sum_{j<i} e_j,   d=c(n-1),   c(0)=0.
```

For p, e_i=1 iff descent. In Lean define via `Finset.range i` filtering mask (or recursive prefix sum over bounded positions); prove `c(i+1)=c(i)+e_i`, `c(i)<=c(j)` for i<=j, `c(i)<=i`, and final `c(n-1)=desc p`. State lemmas for `i<n`, use Nat indices. If using `Finset.filter` define desc via same mask to prevent count-cast mismatch.

Admissible b has `0<=b_i<a`, weakly increasing and `b_(i+1)>=b_i+e_i`. Induction shows `b_i>=c(i)`. If a<=d, then `b_(n-1)>=d>=a` impossible; choose(a+n-1-d,n)=0 since upper<n. Prove this branch by empty subtype (`Fintype.card_eq_zero_iff`, or `IsEmpty`) and `Nat.choose_eq_zero_of_lt`. In the feasible branch a>d:

**Forward map:**

```
y_i = b_i-c(i)           (weakly increasing)
z_i = y_i+i              (strictly increasing)
M   = a+n-1-d
```

Because `y_i<=y_(n-1)<=a-1-d`, `z_i<M` for every i. Therefore z is a strictly monotone `Fin n -> Fin M`, with image a subset S of size n. Use `Finset.card_image_of_injective` and `Finset.univ` to show cardinality. Inverse map: for S subset of Fin M of size n, let z_i be its increasing enumeration. Strictness implies `z_i>=i` and `z_(n-1)>=z_i+(n-1-i)` by elementary adjacent induction. Set `y_i=z_i-i`, weak increasing and `0<=y_i<=M-n=a-1-d`, and `b_i=y_i+c(i)`; then `b_i<=a-1`, required adjacent increases hold. Reindex b to ell as E.1 step 4.

**Important Lean implementation choice:** use `Finset.orderIsoOfFin` / increasing enumeration of `Finset` if available in the pinned Mathlib; inspect #check and source. Fallback: `S.sort (· ≤ ·)` gives a sorted nodup list of length n; `List.get` on `Fin n` via length equality. Prove strictly increasing because sorted + nodup; membership and rank characterize its values. Or equivalently use `Finset.orderEmbOfFin` and the inverse rank of a finite subset. Keep only one lemma `strictMono_image_enum_inverse` over arbitrary finite initial intervals, then use it for the shift map. Avoid assuming `Equiv.finCongr` preserves order unless proved via values. You need the increasing enumeration, not an arbitrary `Fintype.equivFin` on the subset.

Forward/inverse identities:
- Given b, z is increasing, so enumerating its image gives precisely z (uniqueness of increasing enumeration; prove by first differing index or order-isomorphism uniqueness). Then z_i-i+c_i=b_i using the established bounds.
- Given S, new z recovers old z pointwise, hence image S. `Subtype.ext` to ignore proof fields. All Nat subtractions justified first; `omega` can handle the linear equalities once c and z bounds are hypotheses. If using Int to express differences, first prove nonnegativity then `Int.toNat` at the boundary. Do not use saturating subtraction in an unguarded inverse map.

Cardinality of size-n subsets of Fin M equals `Nat.choose M n`, via `Finset.powersetCard` cardinality (see `Histograms.allocPi_card`, `FixedPairExchange.Pick`, `TwoPileFiber.membershipCount` for actual pin usage). Use subtype↔membership equivalence, `Fintype.card_congr`, no `native_decide`. This is the full descent fiber count. Add regression: all 24 permutations of Fin 4 for a=1..4 (Python), and a few Lean closed scalar checks after generic theorem.

## E.3 Eulerian counts without proving the insertion recurrence

The usual recurrence inserting maximum into a permutation is valid, but introducing deletion/insertion into `Equiv.Perm (Fin n)` is a separate lengthy combinatorial proof. Avoid it on the critical path. We only need a computable count of descents, so use the triangular Worpitzky identity implied by E.2.

Let `E_sem(n,j) = card {p : Deck n // desc p=j}`. For n>0, all desc in 0..n-1. Label functions partition by sorted permutation; regroup their fiber counts by desc. Apply `Fintype.card_fun`/Pi (a^n) and `HistogramCounts.card_as_fiber_sum` (or `Dist.sum_mass` of exact law and multiply through by `(a:Rat)^n`). Gives for *all* a>=1:

```
a^n = sum_{j=0}^{n-1} E_sem(n,j) * choose(a+n-1-j,n).
```

The normalized mass proof might be shorter than another nested subtype equivalence. Define generic grouping lemma `sum_fiber_constant`: for f:X->Fin n and g:Fin n->M (additive comm monoid, Nat/Rat), sum_x g(f x) = sum_j card {x // f x=j} • g(j). Reuse `Finset.sum_comm` and `sum_if_constant` or card-as-fiber sum. In Nat use multiplication instead of scalar smul; no subtraction in this theorem. If converting from Rat do `exact_mod_cast` on both sides after clearing positive denominator.

Now set a=d+1. For j>d, upper argument n+d-j<n and choose=0. For j=d, choose(n,n)=1. This gives a triangular system:

```
E_sem(n,d) + sum_{j<d} E_sem(n,j)*choose(n+d-j,n) = (d+1)^n.
```

Define an executable list of length n by forward substitution. Prefer integer coefficients for clarity (`Int` with nonnegative result theorem), or Nat subtraction *with proof*: computed prefix sum <= (d+1)^n by the semantic identity. Example pseudocode:

```
counts := []
for d in range(n):
    c := (d+1)^n - sum_{j<d} counts[j]*choose(n+d-j,n)
    counts.append(c)
```

Lean options: recursively define `eulerianPrefix n t` of length t, using previous list entries (`getD j 0` + `Finset.range t`); or define well-founded `count n d` calling smaller d inside `Finset` sum (more termination obligations). **Use list prefix recursion first.** Proof invariant: length=t and for every j<t, `getD j 0 = E_sem(n,j)` (assuming t<=n). Base empty; step prove old prefix values preserved by append, new value via triangular identity. For n=0 return `[1]` and handle desc index separately. The n>0 list algorithm is executable and O(n^2) scalar arithmetic. `E(n,0)=1`, sum_j E=n!, symmetry E(n,d)=E(n,n-1-d) are regression tests, not assumptions. An independent Python insertion recurrence cross-checks the triangular computation; a full Lean proof of insertion recurrence is optional later. Can also use inclusion-exclusion `E(n,d)=sum_{j=0}^{d+1}(-1)^j choose(n+1,j)(d+1-j)^n`, but proving it adds no required functionality.

This step yields a certified evaluator without ever reducing the Fintype instance for `Deck n`. Avoid defining the computational counts by `Fintype.card {p // ...}` and then expecting `native_decide` to scale. The semantic and computational definitions must be separate with a proven bridge.

## E.4 Exact TV on one or several independent piles

**Status (2026-11-28): the single-pile row is LANDED** in `Shufflemath/FiniteDeck/EulerianBridge.lean`
(`gsrPermutationLaw_mass` — the exact rank-law mass `choose (a + n - 1 - d) n / a^n`;
`pullLaw_mass` — the same mass in the pullback orientation; `tv_pullLaw_uniform` /
`tv_pullLaw_uniform_range` — the closed exact-TV identity; `localTV_eq_tv_pullLaw` — the
bridge `localTVNum`/`localTVDen` (executable) = `Dist.tv (pullLaw n a ha hn) (uniformDist (Equiv.Perm (Fin n)))`).
Only the product two-pile TV identity (`productTVNum`/`productTVDen` vs `Dist.tv`) remains open.

For each d, C_n,a(d)=choose(a+n-1-d,n), F=n!, A=a^n. Use an integer numerator to avoid huge intermediate Rat gcd computations:

```
TV(n,a) = sum_{d=0}^{n-1} E(n,d)*abs(F*C(d)-A)/(2*F*A).
```

In Lean write abs difference in Int (or `max x y - min x y` in Nat, prove equals Int absolute). The grouping lemma from E.3 proves equality to semantic TV by unfolding `Dist.tv`/`vectorTV` once on generic types. Clear denominators after proving F>0,A>0. For n=0 return 0. This formula works a=1 (TV=1-1/n!), no assumed asymptotic relation between a and n.

For independent left and right piles (sizes m,n, alphabets a,b), let F=m!*n!, A=a^m*b^n. The product-TV numerator is

```
sum_{d,e} E(m,d)*E(n,e) * abs(F*C_m,a(d)*C_n,b(e) - A).
```

Divide by 2*F*A. This is the **exact** TV of the product local law relative to the product uniform law, not sum of marginal TVs. For arbitrary piles, tuple of descents, product of Eulerian multiplicities and C's, analogously; start with two piles then reuse `Finset.sum_product`/Pi grouping. Empty piles contribute a singleton (count 1, C=1, alphabet^0=1, factorial=1). Complexity grows with product of descent counts, not N!. Use sum of local errors as cheap fallback for large pile count. Do not present sum as an exact product value.

Transport to an actual local reset row: (i) map product laws through injective `roundEmbedMap` / general local embedding, (ii) map via `p ↦ p.trans d`, a bijection. TV isometry for injective maps between finite types (use left inverse and contraction, or support and `Finset.sum_image`); see `RelabelInvariance.tv_bijective_invariance`, `UniformFiber.uniformFiberMapEqFiberLaw`, `TVLiftSeeds.lean`. Both actual/ideal laws use same embedding. Invert rank per pile for stable-sort vs forward (inversion maps uniform to uniform); mixed local orientations also preserve product TV, but do not change protocol semantics.

Existing `TerminalReset.terminal_anyDeck_of_row_bound` now gives `q3+exactProductTV(50,49,2^r,2^s)` upper bound (no change to exchange q3). D.4 similarly certifies randomized cut with exact pre/post errors. `q3+productTV` is an upper bound on actual protocol TV, not necessarily equality. For all deterministic start d, local row error independent of d. Use mixture for arbitrary starting law.

Numerical regression from exact Python: three uniform-subset exchanges with 16+16 terminal binary riffles yields q3+productTV about 0.0009048362; 31 total does not pass this sufficient criterion even under best split. One full 99-card forward riffle phase is also a competitor if physically feasible: the exact law passes 0.001 at 17 binary riffles (TV 0.0008617101681). One hypergeometric-size deterministic cut with full-order product bounds passes at 68 total riffles, 17+17 before and 17+17 after (sum 0.0008790770683); 67 does not pass this certificate. These are exact-arithmetic candidate benchmarks, not Lean theorems yet. Check the scalar value with the supplied evaluator, not a hand-copied decimal. To formally certify the 32-riffle witness use exact integer comparison by clearing denominators and `native_decide` on executable counts and small index ranges. To prove minimal total under this criterion, show all pairs r+s<32 fail using bounded enumeration or monotonicity in each r,s from convolution and contraction (can check exactly r+s=31, any smaller dominated). This is not a lower bound on actual minimum TV of every allowed physical protocol.

## E.5 Forward physical law and composition, separately

For any a-word w on output positions, the counts define cut packet sizes (multinomial under independent uniform w). At output position i with w_i=j, read old card index `sum_{h<j} count(w=h) + count_{u<i}(w_u=j)` = rankVal w i by key order. Prove with disjoint partition of keyBelow into smaller labels and earlier equal labels, using `keyNat_lex`. Rank law is the exact forward GSR pullback; for a=2 this is the usual binomial cut and uniform interleaving. In the ideal model, no extra randomness in the cut given w. Fixed cut interleaving uniformly over words with prescribed counts is a different law. Do not assume it composes as a^r.

Prove rank law convolution powers by inversion. For noise multiplication use actual `conv` convention and test on two noncommuting permutations. Inverting product reverses order: `(p*q).symm = q.symm*p.symm` (as group inverse). Pushforward product through pair inversion and swap; generic statement `invMap (conv μ ν) = conv (invMap ν) (invMap μ)`. Show same for powers using `compPow`/`powConv` and associativity (identical factor commutes with its own powers). Since pullLaw is invMap rankLaw, and inverse stable-sort power established by `BinaryStableSort.powConv_pullLaw`, apply inversion twice to obtain rankLaw of `2^r`. For independent nonidentical alphabets a,b, a*b=b*a so reverse composition also yields correct forward GSR for those specific factors. For nonidentical biased/correlated law histories, do not reorder without a proof. Export both orientation variants and tests on tiny decks. A row TV bound alone transfers under inversion, not every existing kernel equality.

## E.6 Practical failure modes

- d>=a means zero feasible labels; an unguarded Nat subtraction can turn this into spurious labels. Handle this explicitly.
- Different descent statistic for rank vs inverse: the canonical formula for stable-sort output uses desc of p; for forward output q use desc q.symm. Test all n=3 perms, particularly 3-cycles.
- Worpitzky uses a≥1, j from 0 to n-1. At a=d+1 the coefficient on d is exactly one, not choose(n+1,n). Recheck indices for n=1, a=1.
- Keep `exactProductTV` as a computable arithmetic function with proof equals semantic law. Proving nonneg, ≤1, monotonicity can reuse `Dist` theorems after bridge; no need to prove intricate binomial inequalities separately.
- For `native_decide`, use only closed scalar computations; never unfold `uniformDist Deck99`, `Fintype.card` of explicit permutation space or type-level `Fin (2^r)` enumeration. Prefer `norm_num` for tiny values, `decide`/verified evaluation for big scalar expressions according to repository proof policy; check exported axioms and trust requirements.
- If E.2 is blocked by sort/list API, isolate the generic monotone enumeration lemma first; other tasks can proceed. Do not rewrite old rankEquiv development or construct huge lists of permutations.
