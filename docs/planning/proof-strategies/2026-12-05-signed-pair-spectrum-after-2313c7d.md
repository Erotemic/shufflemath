# Qwen follow-up at 2313c7d8b82a: use signed pair eigenfunctions

The operator inspected this snapshot and independently reran both Python
acceptance suites (11/11 and 7/7), the exact spectral checker (566 cases),
and dependency-helper tests. The TauCetiBridge production code now has the
required faithful interpretation. All original operator executable fixtures
are unchanged; the original semantic-acceptance standard has been restored.
Do not redo these accomplishments. The canonical Lean build/probe and axiom
results are reported by the commits; this review environment has no Lean.
Continue the existing whole-repository goal, not a new milestone.

## 1. First specialize the completed bridge

In a downstream module importing `Shufflemath.TauCetiBridge`,
`Shufflemath.BernoulliLaplaceFiber`, and
`TauCeti.Probability.Kernel.Matrix.Spectral`, specialize
`TauCetiBridge.isReversible_toKernel_iff` to `blStationaryDist p` and
`blExchangeKernel p`. The right-hand real-cast identity follows from
`blDetailedBalance p x y` by `exact_mod_cast` (or cast the rational identity
using `Rat.cast_mul`). Prove the positive singleton masses with
`mass_blStationaryDist`, `blStationary`, and `Nat.choose_pos`; the bounds on
`x : BLState p.N p.m p.r` give `x.val <= r`, `x.val <= m`, and
`m - x.val <= N - r`. The denominator is positive from `p.hmn`.

The `toKernel` definition is `Kernel.ofPMF` applied to the actual row masses.
If instance search cannot see its `IsMarkovKernel` instance, add a bridge
instance proved by unfolding `toKernel` and using upstream's existing
`IsMarkovKernel (Kernel.ofPMF _)` instance. Do not reconstruct the kernel.
The existing `toMeasure` instance already provides `IsProbabilityMeasure`.
Apply upstream `Kernel.exists_orthonormal_eigenbasis`, and export its
specialization to the real production transition matrix. Preserve the
normalized TV bridge. This gives genuine upstream theorem reuse early.

## 2. A shorter higher-mode proof: use signed pair indicators

This is an alternative to the polynomial-degree route in the integration
guide. It avoids proving arbitrary polynomial moment formulas, polynomial
root bounds, Gram-Schmidt, and the Johnson/Hahn theory from scratch. It is
especially well suited to the existing `BLRefinement` and `SubsetExchange`
modules. Choose whichever route yields the cleanest completed proof; do not
restart working proofs solely to follow this suggestion.

Let n=N-m, and let S range over `Membership N m` (m-subsets of named cards).
Let j <= d=min(m,n,r,N-r). Choose disjoint ordered pairs `(a_i,b_i)` for
`i : Fin j` with a_i marked, b_i unmarked. Since `markedSet` is the first r
cards, use `a_i=i` and `b_i=r+i`, with bounds from j<=r and j<=N-r.
Define the exact rational function

    F_j(S) = product_i (indicator(a_i in S) - indicator(b_i in S)).

It is 0 unless every pair is split across the two piles, and otherwise is
+1 or -1. j=0 gives the constant 1. All selected pairs are disjoint.

### 2.1 Microscopic eigenfunction identity

Let P be `subsetExchangeMembershipKernel p`. Prove

    applyFn P F_j S = lambda_j(N,m,k) * F_j(S)

for every S, where

    lambda_j = sum_{a=0}^j (-1)^a C(j,a) C(m-j,k-a) C(n-j,k-a)
               / (C(m,k) C(n,k)).

Use a signed rational sum and explicitly make terms zero for a>k; Nat
truncated subtraction is NOT a valid way to represent a negative lower
binomial index. `Nat.choose` already vanishes if the lower index exceeds the
upper index. `transitionDenominator_pos p` supplies the nonzero denominator.

Case 1: some pair has both members in S or both outside S. Its transposition
fixes S, preserves the row of P, and negates F_j(T) for every destination T.
Reindex the finite expectation along that permutation. The sum equals its
negative, hence is zero. The RHS is zero as well. Reuse the already-proved
`subsetExchangeKernel_equivariant` and `subsetExchangeMembershipKernel_mass`.
No counting of the zero terms is necessary.

Case 2: every pair is split in S. Only destinations in which all pairs are
still split contribute to the sum. In such a destination, each pair is
unchanged (neither member is exchanged) or flipped (both members exchanged).
Let A be the subset of flipped pairs; a=|A|. Exactly one member of each pair
was left and one right. After fixing A there are m-j unpaired cards on the
left and n-j on the right, and exactly k-a of each must be selected. The
number of destinations in this class is

    C(m-j,k-a) C(n-j,k-a),

and each contributes F_j(S) (-1)^a. If a>k the class is empty. Partition the
nonzero-support destinations by A and sum over cardinality a; the number of
A of size a is C(j,a). The desired signed binomial formula follows.

Existing source handles the crucial combinatorial machinery:

- `SubsetExchange.lean`: `ReachSet`, `Lset`, `Rset`, `decomp`, `newpile_card`,
  `inv_first`, `inv_second`, `newpile_reach`, `subsetExchangeCount`,
  `subsetExchangeKernel_equivariant`.
- `BLRefinement.lean`: `subsetExchangeMembershipKernel_mass_ite` expresses
  each row as the uniform law on reachable memberships. `ReachSet` is
  symmetric in the source and destination; take care of the argument order
  in that existing mass lemma.
- Use `Finset.powersetCard`, `Finset.card_powersetCard`, and finite sum
  bijections already used in these files. For the split case, the most useful
  intermediate bijection is from destinations with nonzero F_j(T) to
  triples (A, B_left, B_right), where B_left/right are subsets of the two
  unpaired source piles of size k-|A|. Construct the leaving and entering
  sets by adding the selected left/right paired members. Inverse: read the
  flipped pair indices from T and remove the paired members from the two
  set differences. The existing reach-set bijection handles the rest.

### 2.2 Transfer the eigenfunction without doing more counting

Let U = `uniformCountFiberMembership p`, Q = `blExchangeKernel p`.
Define the macrostate function `f_j = applyFn U F_j` (conditional mean on a
count fiber). Existing `g4MacroIntertwining p` gives `comp U P = comp Q U`.

Prove the small reusable row-operator composition lemma using
`FiniteKernel.apply_mass` and `Finset.sum_comm`:

    applyFn (FiniteKernel.comp K L) f x = applyFn K (applyFn L f) x.

Prove linearity under multiplication by a scalar similarly. Apply the two
lemmas and congruence to the existing intertwining equality:

    Q f_j = Q U F_j = U P F_j = lambda_j U F_j = lambda_j f_j.

Here composition of function operators is written algebraically; the actual
`FiniteKernel.comp` convention is execute first argument first. Do not create
another macrostate transition model. All functions in this identity are on
the existing production spaces.

The definition of U depends only on N,m,r, not k. To avoid dependent record
transport problems, factor its mass formula into a definition depending on
N,m,r and admissibility of the interval, or prove equality after fixing
those three parameters and varying k. `uniformCountFiberMembership_mass_ite`
exposes the mass and contains no k. This supplies common f_j for every k.

### 2.3 Nonzero and complete modes: the one-card kernel shortcut

At x=hi=min(m,r), every fiber membership has either all marked cards in
S (r<=m) or no unmarked cards in S (m<=r). Consequently F_j is nonnegative
on that fiber. There is a membership in the fiber containing all a_i and
none of the b_i: choose the other cards using powersetCard or the existing
`countFiberMemb_equiv` with the selected cards removed. The bounds
j<=m,n,r,N-r guarantee enough cards. Its F_j is 1 and its U mass is positive.
Thus f_j(hi)>0. This proves non-vacuousness for each mode independently of k.

No need to prove degree or orthogonality by evaluating Hahn polynomials.
Use the k=1 production kernel (legal for any nonempty pair of piles). The
formula above immediately simplifies to

    lambda_j(1) = 1 - j*(N+1-j)/(m*n).

For successive j<d, the difference lambda_j(1)-lambda_{j+1}(1) equals
(N-2*j)/(m*n)>0. Therefore the d+1 nonzero f_j have distinct eigenvalues
for the one-card kernel. `Markov.selfAdjoint_of_detailedBalance` is actually
`Shufflemath.selfAdjoint_of_detailedBalance`; apply it to `blDetailedBalance`
and these eigenfunctions to obtain weighted orthogonality exactly over Rat.
Alternatively use the real self-adjoint operator supplied by Tau Ceti.
The hypergeometric masses are strictly positive, so each squared norm is
positive. These d+1 nonzero orthogonal vectors are linearly independent.
`BLState` is the interval lo..hi, of cardinality d+1; prove
`hi-lo=min(m,n,r,N-r)` by splitting `r<=n`, `r<=m`. Finite dimensionality
then makes them a basis (or use the square matrix with independent columns).

This is a complete common eigenbasis for every admissible k, including
repeated eigenvalues. k=0 is represented by identity since `ExchangeAdmissible`
currently requires positive k. No claim of positive gap in periodic or
reducible cases. Derive the exact spectral expansion, mean-zero contraction,
and TV bounds from the basis, importing Tau Ceti's spectral/mixing
infrastructure as useful. Preserve the exact rational formulation as well.

## 3. Independent evidence and acceptance

Run `python3 dev/tauceti-integration/check_signed_modes.py`. It enumerates
actual named-card exchanges, conditional count fibers, and the signed pair
functions; it checks the microscopic and macro identities for every start,
nonzero projections, weighted orthogonality, the strictly ordered one-card
spectrum, and exact reconstruction of each macro row. Also retain the earlier
`check_spectrum.py --production` gate. These finite tests are not formal proofs.
The complete general eigenbasis theorem must be proved and exposed through
production consumers. The exact 99-card and balanced periodic cases from
the previous guide remain required checks. This signed-pair development is
a candidate upstream contribution: generic fixed-size subset-distance walk
eigenfunctions, and a conditional-lift lemma for quotient eigenfunctions.
Do not wait for upstream merging.

## 4. Two shorter independent follow-ups

### Robust one-exchange bound

`experiments/robust_bounds.py` safely refuses k>0 today, but this is an
implementation gap rather than missing mathematical theory. When the operation
is exactly one *uniform independent subset exchange* of size k from a fixed
allocation, the reachable allocation law is uniform on a set of size
`R=C(m,k)*C(N-m,k)` inside `M=C(N,m)` possible memberships. `subsetExchangeCount`
and its uniform kernel, or `fixedPairKernel_eq_uniformOverRange`, already give
this fact. Thus the exact allocation TV is `1-R/M`. Compose with the actual
terminal local riffles: the sufficient full-deck bound is
`min(1, 1-R/M + productTV(m,N-m,r,s))`, via the existing fiber lift and physical
terminal bound. For a fixed deterministic cut without prior randomization,
R=1 instead; do not use the sampled-subset formula for a physical cut. For
multiple exchanges carry the allocation law via the mixed chain. This gives
a straightforward supported positive-k branch if the public model explicitly
uses uniform independent subsets; keep genuinely unsupported models unknown.

### Mixed optimizer semantic bridge

Prioritize the small induction `chainProb (chainLaw ... seq ...) x.val =
Dist.mass (MixedChain.law ... seq mu) x` for a normalized, unique-key list
whose entries are exactly the legal states. Use `chainStates`,
`chainTransitionWeight`, `mass_blExchangeKernel`, `MixedChain.mass_law_cons`.
Prove closure of the list invariant by `chainStep`. Then TV summation over
`chainStates` is merely the `BLState` val bijection. Reuse the earlier
independent completion review for the actual physical list and terminal
product-TV theorem. Do not replace the certified budget by a different bound.

Note two remaining scope issues in existing public code: `reducedChainTV N m r`
starts with `(m,1)` even when `r<m` (not a legal state); expose a legal explicit
start or constrain that wrapper to original-owner colors. In Python
`first_mode_abs_per_exchange` filters only `k<=m`, not `k<=N-m`; align the
admissibility guard with `minimizing_k` and add an asymmetric-pile test.
These do not invalidate the Commander certificate or today's seven passing
regressions. They are targeted follow-ups during the larger audit.

Continue the existing goal. Do not treat the spectral work or any of these
subtasks as a new stopping condition.
