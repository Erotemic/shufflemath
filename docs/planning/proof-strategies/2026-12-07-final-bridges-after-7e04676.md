# Constructive finishing guide at 7e0467602c71

## 0. Preserve what has landed

The latest snapshot has the exact TauCeti dependency/bridge, all 18 previous
operator Python tests passing, full signed-pair microscopic eigenfunction
proof (including both cases and counting bijections), exact eigenvalue
formula and four Commander pins, the generic ideal cut-list identity,
lazy-mixture model, quality-data scaffolding, and a local upstream draft.
Do not rebuild any of that mathematics. The old completion summary misstates
R1 and excludes explicit finite G9 work. The actual new acceptance gap is
integration and finishing, not new discovery of the microscopic eigenvalue.

The operator's new Python suite was run on this exact snapshot: 10 methods,
32 failing assertions and 9 errors (subtests). Baseline in `baseline.log`.
The source archive can be inspected; Lean is not installed in the operator's
review container. The Lean hints/consumer sketch are uncompiled; you must
validate them against the actual pinned environment. If a sketch needs
syntactic/API fixes, preserve its semantic statement. Do not weaken the
operator-owned Python suites or previously compiled Lean consumers.

## 1. Small executable fixes first

* `recommend_cli.py:main`: `--epsilon` currently defaults to float .001;
  preset branches set `epsilon_override` unconditionally and ignore explicit
  arguments even when different. Make argument default `None`; parse an
  exact `Fraction` from the original string, reject invalid/NaN/infinite or
  outside `(0,1]`; choose explicit argument, else preset, else 1/1000.
  Preserve strict feasibility `budget < epsilon`. Use ONE effective epsilon
  for the evaluator, output, caveats, and cost-table reports. An explicitly
  supplied .001 is not the same as an omitted flag. Check other overrides
  and reject incompatible preset/custom arguments or honor them explicitly.
  Keep incomplete search semantics. Validate working-size and RNG policy,
  legal k, count and cost domains before evaluation, not via crashes.
* `spectral_first_mode.first_mode_abs_per_exchange`: use `1 <= k <=
  min(m,N-m)`, consistent with `minimizing_k`. Validate N,m,r,t at public
  entrances; fix demo's mislabeled `|lambda_1|^t` TV claims. The first-mode
  factor itself is not a TV lower bound without normalization.
* `clumped_sources.markov_word_law` and `iid_word_law`: convert to exact
  fractions, validate p,q in [0,1], n >= 0 BEFORE zero-length fast return.
  Preserve `{():1}` for valid empty word. No negative masses.
* `quality_data.parse_record`: a word is a possibly partial observed source
  prefix, so reject length greater than declared deck size, not all shorter
  words. Complete runs can be separate draws (do not impose a total-deck
  size bound on such a sample without a declared single-deck semantics).
  Validate headers and missingness. `fit_clumpiness` must maximize the actual
  observed likelihood. For a word of length l, count observed adjacent
  equal pairs C and switches S. Do NOT count a fictitious termination at
  end of word, or a transition between records. For each independent complete
  run of length l, add l-1 to C and 1 to S. The likelihood conditional on
  starts is q^C(1-q)^S, so qhat=C/(C+S), including endpoints q=0,1. No
  informative transitions -> explicit unavailable model, not an invented
  estimate. Keep empirical run-count/mean summaries distinct from inferred
  mean `1/(1-q)` (None/infinite at q=1). Report continuation/termination
  counts and censoring; a declared uncertainty interval is not a CI.
  Example: `1111` has qhat=1; `0011` has 2/3; combined `1111` and complete
  runs 2,3,1 has 6/(6+3)=2/3. Update inaccurate existing production tests,
  not the operator fixtures. A forced untouched packet tail is a different
  observation process: exclude/identify forced transitions before fitting.

## 2. Finish G9 without new combinatorics

### 2.1 Macrostate transfer (first commit)

All required microscopic lemmas are in `FiniteDeck/SignedPairEigenfunction.lean`.
Let `p : ExchangeAdmissible`, `U = uniformCountFiberMembership p`,
`P = subsetExchangeMembershipKernel p`, `Q = blExchangeKernel p`.
The functions in `Markov.lean` are exact Rat. Define

```
F_j := fun S => signedMode p.N p.r j p.hrN hj hjN S.1
f_j := applyFn U F_j
```

Prove reusable `applyFn_comp` and `applyFn_smul` (pointwise scalar). Use
`FiniteKernel.apply_mass`, `Finset.sum_mul`, `Finset.mul_sum`,
`Finset.sum_comm`, `ring` only at scalar terms. Composition of distribution
kernels executes first argument first, so `applyFn (comp U P) F =
applyFn U (applyFn P F)`. Now `g4MacroIntertwining p` says `comp U P =
comp Q U`. Therefore

    applyFn Q f_j = applyFn U (applyFn P F_j)
                  = blEigenvalue N m k j * f_j.

The draft `dev/qwen-hints/2026-12-07/ProjectionDraft.lean` spells out the
consumer and proof skeleton. Keep the theorem general over p and the two
proof arguments `hj : j <= p.r`, `hjN : p.r+j <= p.N` exactly as in the
existing microscopic theorem. This stage is a finite-sum algebra problem.
There is no need to inspect the 2,000-line counting proof again.

### 2.2 Common nonzero basis (next small commits)

Use `d = min (min m (N-m)) (min r (N-r)) = blHi - blLo`. For j<=d, the
projected function is nonzero at the upper endpoint `hi=min m r`.
On the hi fiber all marked cards are present if r<=m, or all present
cards are marked if m<=r. In either case every factor in F_j is 0 or +1.
Construct one membership containing all j A-partners and none of the
B-partners. The simplest construction at hi:

- if m<=r, include the j A cards then choose m-j of the r-j other marked;
- if r<m, include every marked card then choose m-r of the N-r-j unpaired
  unmarked cards; j<=N-m ensures enough.

Use `pairCards`, `pairA`, `pairB`, their injectivity/disjointness already
proved, and `Finset.exists_subset_card_eq` (inspect pinned name) or a
nonempty powersetCard. The U mass is strictly positive by
`uniformCountFiberMembership_mass_ite`, `countFiberMemb_nonempty/card`.
A sum of nonnegative terms with one positive term is positive. j=0 gives
constant one by `Dist.sum_mass`. No polynomial degree or Hahn theory.

The fiber formula contains no k; factor the lift over N,m,r once or prove
equality by `uniformCountFiberMembership_mass_ite` and extensionality.
Fix a `MixedChain.ChainSpec` for N,m,r; each admissible step supplies p.
Use proof irrelevance for dependent fields, avoid transporting types across
arbitrary equal records. Thus the same f_j works for every k.

For k=1, the guarded eigenvalue sum has only a=0 and a=1 terms. Prove

    lambda_j(1) = ((m-j)*(N-m-j)-j)/(m*(N-m))
                = 1-j*(N+1-j)/(m*(N-m)).

All algebra after casts, not Nat subtraction; j<=d makes remaining pile
counts nonnegative. Consecutive difference `(N-2*j)/(m*(N-m)) > 0` for
j<d<=min(m,N-m). Reuse `selfAdjoint_of_detailedBalance` and
`blDetailedBalance` to get `(lambda_i-lambda_j)*weightedInner pi f_i f_j=0`.
The stationary law has strictly positive mass by `mass_blStationaryDist`
and admissible binomial factors. Norm square of each nonzero mode is >0.
Multiply a vanishing linear combination by each mode and sum; each
coefficient vanishes. `BLState` has d+1 elements (`Finset.Icc` or explicit
equivalence `Fin (hi-lo+1)` by subtracting lo). Linear independent d+1
vectors span. Use Mathlib finite dimension/equivalence, or build the basis
via a linear map from coefficient vectors with injectivity and equal
finrank. Export spanning AND independent/common eigenbasis statements, not
merely a family of possibly-zero eigenfunctions. Orthogonality survives
repeated eigenvalues for other k. Handle d=0 separately.

### 2.3 Actual Tau Ceti consumer, finite maximum, and TV

Specialize `TauCetiBridge.isReversible_toKernel_iff` with the existing
`blDetailedBalance`, using the discrete measurable space. Bridge row
entries through `toKernel_real_singleton`, stationary mass positivity
through `toMeasure_real_singleton`. Import and instantiate
`TauCeti.Probability.Kernel.Matrix.Spectral` (symmetrized matrix and
`Kernel.exists_orthonormal_eigenbasis`) and relevant MarkovChain modules.
Consult their actual pinned declaration signatures via Lean LSP. Show
that multiplying f_j(x) by sqrt(pi(x)) gives the corresponding Euclidean
symmetrized eigenvector, or use the upstream orthonormal eigenbasis and
prove spectrum completeness with our d+1 independent vectors. This is
production use of upstream mathematical results, not just a probe.

Define exact rational `rho = fold max 0 (map abs (lambda_j), j=1..d)`;
empty max=0. Show all nonconstant absolute eigenvalues <=rho, attained
if d>0, and 0<=rho<=1 (Markov contraction in sup norm or L2 Jensen).
Do NOT require locating the maximizing index symbolically. Include any
nonconstant eigenfunction with eigenvalue 1. If using upstream `absSpectralGap`
that removes eigenvalue 1 as a *set*, prove simplicity or distinguish the
mean-zero gap; reducible identity cannot be called rapidly mixing. Periodic
negative eigenvalues also force rho=1. For Commander the finite exact
49-mode max is 1/98 (existing independent checker); verify the closed
rational computation without a permutation-space computation. At k=2,
N=8,m=r=4, rho=1/6 despite lambda_1=0; balanced full exchange rho=1.

For TV lower bounds use the general expectation inequality. Let f be a
mean-zero nonconstant eigenfunction, a=min f, b=max f. Since the signed
mass difference sums to zero, use f-(a+b)/2 and triangle inequality to
prove `abs(sum (mu-pi)*f) <= (b-a)*Dist.tv mu pi`. Reversibility or
stationarity gives mean-zero for nonconstant modes by orthogonality to f0.
The iterated eigenfunction equation yields

    TV(P^t(x,.),pi) >= |lambda|^t * |f(x)|/(b-a).

Choose maximum absolute endpoint to get `exists x, TV >= |lambda|^t/2`;
max(|a|,|b|)>= (b-a)/2. Taking a maximizing j gives worst-start rho^t/2
when d>0. This proves an actual finite mixing-time lower bound: if
`rho^t/2 >= epsilon` then not all starts have TV strictly <epsilon at t.
No logarithm theorem is needed (can add closed-form log bounds optionally).

Upper: for arbitrary initial mu define `g(x)=(mu(x)-pi(x))/pi(x)`. Its
weighted mean is zero. Detailed balance makes the density evolution exactly
`applyFn Q g`. Expand in the common weighted orthogonal basis (or reuse
Tau Ceti's contraction on the identified symmetrized mean-zero subspace).
Parseval and `abs(lambda_j)<=rho` give norm squared after t <=
`rho^(2*t) * sum_x pi(x)*g(x)^2`. Cauchy-Schwarz gives
`4*TV^2 <= rho^(2*t) * sum_x (mu(x)-pi(x))^2/pi(x)`. This is all rational
and avoids Real.sqrt in the proof until the final corollary. Point mass
reduces the sum to `1/pi(x)-1`. Mixed lists use products of lambdas, not
products of maxima unless taking a conservative bound. Empty list identity
and d=0 must be correct. Use the TV bridge when returning from upstream
measure theory (their convention is twice ours). Export actual quantified
bounds about `FiniteKernel.run (blExchangeKernel p) t ...`. For rho<1, derive
convergence/finite mixing time from the upper bound; rho=1 makes no
convergence assertion. Strengthen robustness via already proved lazy mixture
spectrum where appropriate. DK is about separated subspace stability, not
necessary for this simple rate bound. Use Weyl/perturbation where its actual
hypotheses apply; do not invent mandatory research outside the contract.

## 3. Finish R1 by associativity, not counting

`IdealListIdentity.lean` already has `cutPick_obs_square` H D O=O Q and
`sourceIdealResetKernel_eq_obs_fiberLaw` H=O U. `FiberDisintegration.fiberLaw_recovers`
gives U O=I. Hence U H = U O U = U. Compose the square with U on the left:
U H D O = U O Q, hence U D O=Q. Compose with U on right: U D H=Q U.
Alternatively specialize the already proved `idealCutListKernel_eq_obs_exchangeMid_fiberLaw`
to [c], simplify identities and cancel initial O via left U. Expose a
canonical theorem for actual `fiberLawKernel`, `cutPickSwapKernel`,
`sourceIdealResetKernel`, `cutPickExchKernel`, arbitrary partition and c.
Draft statement in `ProjectionDraft.lean`. Reuse list telescope (same
physical cut kernel on both sides contributes zero error) for arbitrary
initial law; initial or terminal resets are not free physical operations.
Correct stale ledger/R1 status; don't reopen accepted 187 certificate.

## 4. Mixed optimizer: one short bridge at a time

### 4.1 Computation = semantic distribution

`MixedOptimizer.chainTransitionWeight` is definitionally
`BernoulliLaplaceGeneral.transitionWeight`; `mass_blExchangeKernel` is
exact pointwise equality. `chainStationary` equals `blStationary` on the
legal state. `MixedChain.ChainSpec` and `ChainStep` separate global fixed
parameters from per-step k. Build a typed `ChainStep` list from the actual
candidate `seq` and legality (for Commander, `mixedFeasibleProd` supplies
membership in `mixedDomain ... [24,25,26]`). Prove `chainStates` is nodup
and exactly the interval; use a Finset bijection `Subtype.val`.

A simpler invariant than manipulating lookup and duplicates in every proof:
`Represents d mu := d.NodupKeys AND every key in chainStates AND for every
legal x, chainProb d x.val = Dist.mass mu x`. Sparse absent keys count zero.
Show `chainStep` produces one row per legal state and preserves Represents
with `FiniteKernel.apply mu (stepKernel ...)`. `List.foldl` with addition
= list sum (`List.foldl` invariant or simple induction); reindex the sum
into all BLState using support and no duplicate keys. Use `law_cons` then
induction on the typed list to prove `chainLaw` corresponds to `ChainSpec.law`.
TV sum reindexes over the same `chainStates`. Fix generic `reducedChainTV`
start issue: original start x=m is legal only when r>=m; provide explicit
legal x or return explicit invalid for inappropriate wrapper. Commander
original-owner r=m start is correct. Do not change its arithmetic, closed
acceptance pins, or feasibility threshold. Prove equality of exact computed
budget and semantic expression, not merely another approximation.

### 4.2 From initial deck through literal physical list

Important: `FiniteDeck.rawExchange` in `A3KernelLaw.lean` already includes
perfect-local `localLift`. It is an IDEAL kernel, NOT an executable cost-1
exchange. Never use it as the actual physical step. Use `physicalFixedPairKernel`
or `HeteroStep.fixedPair` for random independent subset exchange with legal
position picks. Fix block capacities (m,N-m), reuse `blockCap_card` and
`physicalFixedPairKernel_obsAlloc_square`, `obsAlloc_compList`, `observedRun_eq`.
The map from two-pile allocation to `Membership N m` takes its left set;
right is forced complement. Prove the observation and exchange equivalence
by taking the left component of the actual named-card exchange; use
`FixedPairExchange`, `SubsetExchange`, `BLRefinement` (same independent
choices) instead of re-deriving a probability model.

Start from identity deck with marks exactly the original left cards (r=m).
The count fiber at x=m is singleton, so its conditional uniform lift is
point mass on the actual initial membership. Induct mixed-k using
`g4MacroIntertwining`: allocation/membership law after sequence equals
`apply (MixedChain.law ... pointMass) U`. `U` is independent of k by its
mass formula. `blStationary_ucfm_eq_marginalMembership` in `BLDisintegration`
is the uniform membership target. Use `ucfm_countInPile_map` (A3KernelLaw)
and `FiberDisintegration.tv_lift_isometry` or `tv_fiber_lift` for exact TV;
a mere contraction in the wrong direction is insufficient. Uniform deck
observation target is correct by `localLift`, constant fiber cardinality.
For arbitrary deterministic initial deck, relabel the card names by that
permutation (or define original-owner marks relative to it). Physical
position swaps and local riffles commute with relabeling; uniform target
and TV invariant. Do not assume a fixed marked set always starts at m.

Terminal: apply the actual local riffles; compare row-by-row against the
ideal within-pile reset. `TerminalReset.rowTV_correctedU_exactProductTV`
is the exact Commander product-TV bound; use actual terminal kernel
correspondence (corrected two-pile pull law, inverse convention, independent
piles). `EulerianBridge.productTV_eq_tv_product_pullLaw` identifies the
executable scalar. For general piles, `physicalPileProtocol_tv_le_telescopeBound`
with `physicalPrefix_tv_le_telescopeBound_add_marginal` provides a valid
conservative certificate. For **existing** `mixedCertifiedBudget`, do not
swap the exact product term for a larger collision sum. Prove the row
bound for the SAME terminal schedule and apply `apply_tv_of_row_bound`,
triangle inequality, and lift-to-uniform. Preserve the computed bound.

Construct `mixedPhysicalList` (name negotiable): one costed literal sampled
exchange per seq element, followed by exactly r left/s right binary riffle
steps (`physicalRiffleList` and `physicalRiffleList_execution/cost`). Prove
`CostedKernel.protocolCost = (mixedCostProd c : Rat)` at unit weights and
weighted form `mixCost` with nonnegative weights. Prove `Dist.tv (apply
(pointMass d) (ProtocolCertificate.kernelOfCosted (mixedPhysicalList c ...)))
(GSR.uniformDist ...) <= mixedCertifiedBudget c`. THEN `mixedFeasibleProd`
implies actual TV<1/1000 on THAT list, and `gBest` gives actual minimum
certified cost over the declared complete domain. Include exact list shape,
legality, empty/mixed cases. No `hbudgetSound` or arbitrary `K` premise.
Do not count a sampled subset as a deterministic fixed-position cut.

For arbitrary piles start from diagonal original-owner histogram (colors
are pile ownership in deterministic start). Its fiber is singleton. Every
independent uniform pair exchange is equivariant under relabeling within
owner groups; conditional on a histogram, orbit uniformity is preserved.
Reuse existing `HistogramQuotient`, `HistogramKernel`, `MultiPileOrbit`,
`ProfileCount` guarded numerator theorem, not a new quotient. Prove
state-carrying sparse table propagation correspondence to actual kernel
and stationary pushforward; enumerate only legal tables in finite domain.
Then same terminal certificate applies. Wire a general candidate and
optimizer/CLI (or explicit supported general API), actual legal pair and
capacity checks, costs and search-complete semantics. Existing generic
`gBest`/Pareto fold may be instantiated; do not rewrite selection theory.

## 5. Robustness and correlated source completion

### Supported one sampled exchange

For N,m legal, `k in [0,min(m,N-m)]`, a single independently uniform
subset swap of k cards from each pile reaches exactly
`R=C(m,k)C(N-m,k)` distinct left memberships, uniformly, out of
`M=C(N,m)` total. This follows from `subsetExchangeCount` or
`fixedPairKernel_eq_uniformOverRange` (actual named-card set-difference
inverse). Allocation TV = `1-R/M`; local riffles preserve allocation.
Terminal product-TV bound by conditional comparison to uniform within
that fiber (valid for ANY ordered deck from prefix), and triangle give

    certificate_tv(N,m,k,r,s) = min(1, 1-R/M + product_tv(m,N-m,r,s)).

The existing k=0 bound is exactly this with R=1. Validate domains before
computing. The new independent checker enumerates literal small decks,
independent subset picks, binary stable-sort passes, and exact uniform
TV. Its N=4,m=2,k=1,r=s=4 actual TV is 1/3, bound 1123/3072<2/5.
All eight oracle rows fit the formula; the old production test that asserts
all positive k unsupported must be replaced with the *stronger* tested
semantics (not an operator fixture). Old immutable Dec-5 check accepts
valid bound for positive k; all its hypotheses stay in force. For a truly
fixed positional swap without prior randomization R=1, not the subset R.

For more than one exchange use actual carried allocation law (section 4).
Return upper bounds not "exact TV"; inability to certify is not proof
of actual failure. Same-deck convex mixture bound is sum p_i B_i, and
worst-case max is distinct. Reject negative/unnormalized priors and
invalid/unsupported branches; do not average over different deck spaces.
Validate all APIs, not just mixture input. Cost k=0 action convention must
be explicit; distinguish no exchange from a paid no-op and preserve
published semantic contract. Show a selected compiled physical robust
certificate, not merely a Python arithmetic statement. Full-deck recovery
can be an independently executed GSR suffix with a known bound, by
contraction. No fake human data.

### Actual correlated source model, not generic pushforward demo

`clumped_sources.deck_composition_map` currently interleaves a *binary
word split into two blocks* by a fixed order; this is not a law of named
card shuffles. Implement the actual physical cut-first generator: given
left/right named card packets, choose source according to history while
both nonempty, append that packet's next card, and once either exhausts
append untouched tail of other packet deterministically. At start use
normalized first-step law restricted to legal choices; conditional source
laws normalized at every prefix. Define word and deck law with proper
orientation and uniform cut/reference model, normalize by finite prefix
induction. For fixed-size uniform interleaving the conditional reference
probability of next left is remaining_left/(remaining_total), NOT IID
constant p. Prefix TV telescope bounds actual final law with conditional
row discrepancies (forced tail contributes zero). Reuse finite kernel
perturbation and data-processing lemmas; do not substitute the fixed demo.

Minorization: for an actual K and stationary U, if K(x,.) >= alpha*U
pointwise with alpha>0 and alpha<=1, split K=alpha*resetU+(1-alpha)*R
using normalized residual (alpha=1 separate). Then U stationary for R
and TV after t <= (1-alpha)^t TV(initial,U). For clumped mixtures, a fair
full-deck component with positive lower mass on all permutations after
some fixed block yields explicit alpha, with stationarity justified via
permutation action, not assumed. A zero-probability support/periodic model
may have no positive alpha. Prove under concrete component assumptions
and instantiate nontrivial legal model; bound or reject all others.
Independent biased label-history Python APIs already exist; inspect and
complete general compiled stable-sort composition and collision coupling
if absent, using the existing tie-rank/distinct-label proofs. Do not
re-attempt the refuted rank-law conjecture or confuse fair GSR target with
uniform full permutations.

## 6. Final evidence, not just a green test list

Keep actual theorem consumers for R1, macro eigenbasis/gap/TV and mixed
physical cost+bound. `ProjectionDraft.lean` is a suggested proof start. `ConsumerDraft.lean`
provides exact independent reference-mode, finite-radius, point-start TV,
basis, R1 and literal-list cost/budget propositions. It intentionally names
missing exports; implement them or equivalent adapters and validate the
consumer. Neither draft is a gate that can count as complete by existing in
`dev/`. Export from
canonical library; use final typed consumers independent of proofs. Inspect
actual theorem statements, including basis size and spans, genuine finite
maximum over *all* nonconstant modes, actual TV and actual candidate list.
Audit standard axioms; closed scalar computations only as previously
permitted. Test arbitrary starts and legal boundaries, not just Commander.
Use immutable suites from a trusted copy; do not allow Qwen to narrow them.

`make test` plus prior packs and new pack, `dev/verify_next_phase.sh --pair`,
full Lean build and upstream import probe are necessary, not sufficient.
Finish original visualization scope at final revision. Existing 155-scene
render can be reused only with actual artifact inspection and provenance
showing exact current source/config; otherwise render the current draft
and required release/export/handout paths. A count of old gitignored files
is not evidence of final rendering. Run required lint/tests and inspect
actual dense/math slides, record commands and hashes. Record actual inputs
versus missing external data. Reopen every unsupported ledger row. Produce
an independently reproducible final manifest, not a circular claim based on
status text. Full adversarial review must cover optimizer, robust/correlated
law, probability and CLI/model inputs, costs, quality estimates and physical
semantics in addition to spectra. Continue repairs under one goal.
