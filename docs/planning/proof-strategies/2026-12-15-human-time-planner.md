# Scaffold: from certified shuffle building blocks to an actual time optimizer

2026-12-15; inspected baseline `55face78f7e7`. Companion to the active goal
`docs/planning/goals/2026-12-15-human-time-optimal-shuffling.md`.
This is a constructive mathematical roadmap with exact executable controls.
It proposes new proofs; the proposed general theorems are not yet compiled.
The previous campaign supplied important infrastructure, not the final
answer to the user's large-deck optimization question.

## A. Define the problem at the physical level, once

Let X = S_N, the ordered permutations of distinct named cards, with U uniform.
Represent a physical state as ordered piles of named cards, with a deterministic
layout (pile IDs, order, sizes, optional table positions), and flattened deck
in a declared order. For a fixed legal action script the layout is known at
all times; the ordered deck is the stochastic part. A deterministic move is
an explicit position permutation, not a stochastic exchange. When the layout
is outcome-dependent (random counts or defects), keep the layout in the
state, not just its expected sizes. A final observation is one ordered stack.
Never identify a bag of cards or uniformity of only color counts with U.

Initial default grammar (refine as the profile requires, without hidden free
operations):

* `cut(p,k)` separates the first k positions and the remaining positions of
  a stack. k is an integer in 1..size-1. Price the actual size and count.
* `stack(p,q,order)` concatenates two piles in the specified order, with no
  card permutation inside each. Price both sizes and handling; nonadjacent
  pickups/moves must be feasible and charged.
* `move/swap(p,... )` repositions whole piles, as explicitly needed; no free
  reordering of arbitrarily many chunks. Storage and manipulation capacities
  are separate from riffle capacity.
* `riffle(p,technique)` applies one forward GSR shuffle to a pile of size s
  <= M. Other cards stay fixed. Multiple consecutive ideal riffles on the
  same pile fuse to a=2^r by the existing composition theorem, but cost r
  operations. A riffle includes the cut/interleave/stack suboperations only
  if the measured cost says so; do not charge twice or omit them.
* Optional `sample_counts` and random cut/selection primitives: explicitly
  priced randomness, accessible to this person (e.g. a printed/phone-generated
  table of split sizes). Specify exact law, accounting, and physical
  instructions for every outcome. Do NOT silently enable these.

Start/end one stack, N conserved. Pile count, stack lifting/handling cap,
counting accuracy/cost and allowed techniques are profile constraints.
Max riffle capacity does not imply a maximum storage pile. If the person
cannot handle a large stack at all, make initial/final handling and alternative
layouts explicit or report that the specified task is infeasible. Avoid using
card identities in routing decisions unless observation and selection are
explicit operations with costs. No simultaneous work on different piles.

Define C_P(sigma) as additive deterministic time, or the sum of expected
seconds for a fixed script with random durations (linearity does not require
independence). The profile should specify which objective: fixed estimated
seconds first, then expected time for random branches with known probabilities;
robust worst-case time is a separate objective. For expected time with
outcome-dependent layout, sum over the law of actual branches. If fatigue,
setup, switching or retries change future costs, include the relevant state.
Use exact rationals for model inputs and cost comparisons. In a finite grammar,
require positive times for nontrivial actions or prove a quotient for zero-time
moves. Unsupported/missing costs are disallowed, never zero. A timing estimate
is not a measurement. Keep synthetic, measured and uncertain sources distinct.

The target is `argmin C_P(sigma) s.t. TV(delta_d K_sigma,U)<=eps`. For
identity-blind actions that are random position permutations and have
state-independent scheduling, initial named-card relabeling commutes with the
kernel, preserves U and TV. Hence checking the identity deck suffices for every
known deterministic start. For arbitrary prior law, the worst point start
suffices by convexity. For state-dependent mistakes or card-aware policies,
prove the corresponding invariance or use worst-start bounds explicitly.

### Profile / CLI shape (illustrative, not an existing command)

```
python -m experiments.human_shuffle_plan --N 500 --epsilon 1/1000 \
    --profile examples/slow_hands.json --model ideal --output json
python -m experiments.human_shuffle_plan --N 500 --epsilon 1/1000 \
    --profile examples/slow_hands.json --model robust --output instructions
```

Use one versioned schema. Include allowed operation types, domain/capacities,
size-dependent seconds (`riffle(s)`, `cut(s,k)`, `stack(s,t)`, `move(s,...)`,
counting/sample overhead), objective, uncertainty sets, source/provenance, and
optional defects. Enforce action-level costs; report step-by-step layouts,
preconditions, cost components, TV bounds, exact certificate status and scope.
If a plan uses a sampled count table, emit executable instructions with a
seed or runtime random draw specification and charge consultation/counting.
A fixed sampled table is not a uniformly sampled table law: do not condition
a TV guarantee on a publicly fixed seed unless that conditional law is also
proved. Recommend randomized plans as distributions/policies over physical
scripts, not a guarantee that each realization is itself random.

## B. Source inventory and how to reuse it

* `experiments/recommend_cli.py` and `optimizer_mixed_search.py`: existing
  user-facing two-pile exchange + terminal-riffle optimization. Preserve
  existing behavior; do not pretend this is already a general planner.
* `experiments/timing_schema.py`, `timing_analysis.py`, `cost_table.py`,
  `docs/measurement.md`, `docs/timing_study.md`: raw observations, provenance,
  costs. Current action families and two-pile parameters need a versioned
  extension for general layouts and size-conditioned costs. A median or
  seconds-per-completed estimate must be labeled; expected elapsed time needs
  conditional means and accounting for attempts/failed actions.
* `PhysicalProtocol.lean`: `localPull`, `physicalPileKernel`,
  `physicalPileKernel_compPow`, `physicalRiffleList_execution`, cost and
  telescope lemmas. `LocalEmbed.lean`: `embedOneDeck` for contiguous blocks.
  `BlockPartition`, `PositionAction`, `ActionConvolution`, `RelabelInvariance`,
  `MixingBound`: embeddings, composition, stationarity. Extend to arbitrary
  logical slot partitions by deterministic conjugation, with explicit routing.
* `BinaryStableSort`, `EulerianBridge`, `ExactTV`, `LabelFiberCount`: exact
  GSR masses and Eulerian counts; `experiments/literature_model_checks.py`
  `likelihoods`, `single_tv`, `product_tv` for finite arithmetic. Check forward
  pull vs inverse rank convention against literal forward binary source words.
* `DeterministicFixedCut`, `DeterministicCutCertificate`, `DestAllocComposition`,
  `Redistribution`, `ChangingPiles`, `TransferBridge`, `PhysicalSwap`: real
  deterministic moves and conditional ideal randomization. Read exact
  hypotheses, particularly within-pile uniformity.
* `ArbitraryPileLift.arbitraryPile_deck_certificate`, `HistogramProtocol`,
  `GeneralOptimizer.gen_feasible_tv_le_budget`, `GeneralSearch`: existing
  candidate-specific physical upper certificates, with original-owner frames.
  `experiments/histogram_protocol.py`: exact multicolor pair exchange evaluator.
  Fixed-pair subset exchange is NOT deterministic physical cut-resplit.
  Original-owner histogram spaces grow explosively with many colors/piles.
  Use exact quotients where justified and small projections otherwise.
* `SignedPairSpectrum`, `BLRadius`, `BLTVBounds`: two-pile macro spectral bounds
  and common eigenbasis. Valid on fixed two-pile exchange model; not a common
  eigenbasis for arbitrary different overlapping partitions. Use Tau Ceti
  coupling/TV and finite kernel results where available; avoid rederiving them.
* `PositiveMinorization`, `ImperfectMixture`, `RobustControl`, `BiasedHistories`,
  `CorrelatedCutFirst`, `experiments/robust_bounds.py`: actual nonideal kernels,
  minorization and composition. Extend rather than swap in uniform resets.

Do not first spend days proving every possible generalization. Implement the
planner with verified semantics on small instances, then improve the bounds
needed by actual large examples. Keep old proof interfaces and acceptance
fixtures. In Lean, prefer a compact verifier theorem over formalizing a heap
implementation; executable search may produce a replayable certificate.

## C. Exact reference optimizer and certificates (no false optimality)

For small N, represent a rational law as an ordered sparse map from Deck to
mass. Apply actual forward GSR by enumerating binary source words: cut at
number of L symbols, consume the next card from the designated source on each
symbol. Every word has mass 2^-s. A deterministic action just permutes slots.
TV is half the L1 sum including missing permutations. A canonical search state
is `(layout, entire law, other cost/capability state)`; two states with equal
TV alone are NOT equivalent. With fixed positive costs, Dijkstra over states
is exact. Stop at a feasible final one-stack state when popped; all cheaper
states have been considered. For arbitrary finite profiles, a feasible
incumbent of cost U and smallest action cost c_min>0 give a finite depth
floor(U/c_min). If a plan is found at cost U, exclude only plans of cost <U
for optimality; equality is acceptable. If none is found within a user time
budget, do not infer global infeasibility. For rational seconds scale to
integer ticks or keep exact rational comparisons.

The supplied `reference.py::exact_tiny` implements a literal small grammar
(ordered contiguous cuts, adjacent stacks/swaps, GSR). A control at N=3,
M=3, eps=2/3, cut=stack=1s, two-card riffle=1s:

* three-card riffle=2s -> optimal direct riffle, time 2s, TV=1/3;
* three-card riffle=10s -> optimal cut, two-card riffle, stack, time 3s,
  TV=2/3. All scripts with cost <3s fail. Threshold equality must pass.

This is a verified-by-exact-enumeration reference, not a compiled theorem.
Build a general verifier contract: `check(plan,profile)` yields a legal
execution, its exact cost, TV interval L_tv<=TV<=U_tv; `check_exclusion(tree)`
proves all legal scripts cheaper than U have TV>eps or violate legality. Only
when both checks succeed can `OPTIMAL` be returned. Verify the initial/final
layout, every action, and the exact same profile/model for both. An optimizer
certificate may combine whole-subtree exclusions with exact leaf checks;
there is no need to materialize a list of all leaves if the verifier checks
coverage. Record unexplored frontier with its admissible minimum time. An
incumbent is a proof of upper cost only. A cheaper unclassified candidate
prevents exact optimality, even if a sufficient upper bound is too high.

## D. New scalable deterministic-routing upper bound: couple on pairs

This is a way around factorial state spaces and huge multicolor histograms.
It is a constructive baseline, not necessarily a tight bound or a good final
human plan. The key is to track two disagreeing *positions*, not all cards.

### D1. Ideal heat-bath batch on a partition

Let P be a partition of logical slots into blocks of size <=M. An ideal
heat-bath H_P independently uniformly permutes each block. Physically this
is a comparison kernel only; actual local GSR batches approximate it. To
realize arbitrary P, route contiguous chunks into working piles, and apply
actual local shuffles. Keep a logical-slot mapping across deterministic
permutations, or conjugate by explicit position permutations. The route is
not free. Disjoint pile shuffles execute serially but their independent noise
laws commute. Include unshuffled singleton slots in the partition.

Two decks differ only by swapping the cards at distinct slots x,y. Couple
H_P rows as follows:

* If x,y in the same block, choose the permutations in that block related by
  their transposition so the output decks coincide. Both marginals are uniform.
* If x,y in different blocks, apply the same random permutation to each
  corresponding block in the two decks. The two discrepant slots move to
  independent uniform slots in their respective blocks. They remain exactly
  one swap apart.
* Once equal, use identical randomness forever.

This proves the following backwards DP for a fixed sequence of partitions.
For a pair of distinct slots, w_end(x,y)=1. Process rounds backwards:

```
w_before(x,y) = 0                             if P(x)=P(y)
              = average_{u in P(x),v in P(y)} w_after(u,v)  otherwise.
```

For an intervening deterministic slot permutation T, replace w by
w(T(x),T(y)) in the appropriate chronological order. This is the survival
probability for this coupling, not generally the exact full-deck TV.
Use symmetry of pairs, accumulate each block-pair sum once, then assign to
all cross-block pairs: O(N^2) per round, not O(N^4) or N!. Let s=max w.
For decks one transposition apart, TV of their final laws <=s by coupling.
Any two permutations differ by <=N-1 transpositions. Triangle inequality,
then averaging the other start against U, which is stationary for every
position-permutation kernel, yields

```
TV(delta_d H_sequence,U) <= min(1,(N-1)*s).
```

This is a rigorous full-deck upper bound without assuming a histogram fiber
is uniform. Use Tau Ceti coupling results or a direct finite coupling proof.
Reference `ideal_pair_survival` computes the rational DP. For N=4 with
A={{0,1},{2,3}}, B={{0,2},{1,3}}, (A,B)^t gives s=2^-(2t-1), verified for
six macros against literal full-deck TV. For equal-size p blocks with equal
intersection counts between A and B, s=(1-1/p)^(rounds-1) for alternating
rounds. This closed calculation avoids an N^2 DP in the balanced case.

### D2. Make the batches finite GSR, not oracle shuffles

Route 1: use existing telescope theorem. If delta_s(r) is exact local GSR TV
vs uniform, the finite protocol error relative to its ideal counterpart is
<=sum delta_s(r) over batches. Use the smaller product-noise bound in §E
when many independent batches are involved (same deterministic layout).
Optimize r for actual costs and target; never call H_P an actual riffle.

Route 2: avoid accumulating errors linearly. A batch of r binary riffles has
uniform component at least

```
alpha(s,r) = (a)_s / a^s, a=2^r,  (a)_s=a(a-1)...(a-s+1)
alpha=0 if a<s.
```

Proof: the a-shuffle mass of a permutation is C(a+s-1-d,s)/a^s where d is
the appropriate descent count (orientation matters for which permutation,
not the minimum). Minimum at d=s-1 is C(a,s)/a^s. Multiply by s! to get alpha.
Equivalently, condition on all independent labels distinct, where the rank
is uniform; inverse orientation preserves uniformity. Thus Q=alpha H +
(1-alpha)R with R a state-independent permutation noise law. Both pieces
preserve U. Reuse `PositiveMinorization` but strengthen its atom bound to
C(a,s)/a^s. This is an actual finite GSR result, not a uniform reset.

For two rounds A then B, let A_i have size n_i, B_j size m_j, intersection
c_ij=|A_i intersect B_j|, and alpha_i,beta_j their local batch coefficients.
For initial swap in A_i, coalescence in first round >=alpha_i. For swap in
A_i,A_h (i!=h), both uniform components occur independently with probability
alpha_i alpha_h, placing discrepant slots independently uniformly in those
blocks. They meet in B_j with probability c_ij c_hj/(n_i n_h). In B_j use the
uniform component to coalesce with probability beta_j. On all other events
use same residual permutation on both decks (and shared mixture coin), so
at most one transposition remains. Take minimum over possible starting pairs:

```
q = min( min_{i:n_i>=2} alpha_i,
         min_{i<h} alpha_i alpha_h * sum_j c_ij c_hj beta_j/(n_i n_h) ).
```

Empty cases handled explicitly (N=1 already uniform). If q>0, repeating the
same two-round macro with explicit return to the original logical layout
couples a neighboring start with probability failure <=(1-q)^t. Hence

```
TV <= min(1,(N-1)*(1-q)^t).
```

This is a coupling on full decks, not just on position marginals. The bound
may be conservative. `finite_macro_q` and `deterministic_routing` instantiate
it. To improve: compute actual one-card transition matrices for distinct
blocks, and for same block residual use exact joint movement or a bounded
survival maximum; incorporate maximal coupling of shifted local laws. This
refines the pair DP with finite kernels. Do not apply a one-card Markov matrix
to a two-card same-block pair as if they were independent.

### D3. Physically routing the partitions

For N arbitrary, choose p=ceil(N/M) balanced source/destination sizes. Build
an integer table c_ij with row/column margins by cycling destination indices
across each source's abstract slots. Each source cuts contiguous chunks of
those fixed sizes; regroup by destination j, stacking in fixed source order.
At the end of B, reverse the routing using the declared cell sizes/slot
mapping, not card identities. Price cuts, stacks, moves and any counting.
This yields the same logical A and B repeatedly. When all overlaps are
positive, q>0 for sufficiently many local riffles. When p>M, some overlaps
can be zero and q may vanish. Do NOT infer infeasibility: use more layouts
or another routing topology, e.g. overlapping adjacent pair batches.

Universal (slow) constructive existence for a connected adjacent-position
grammar and M>=2: a bubble-sort adjacent-comparator network is a fixed list
of L=N(N-1)/2 adjacent swaps with optional application that can sort every
permutation. Reverse the list; for each desired output permutation there is
an optional-swap pattern from identity giving that output. A two-card fair
GSR riffle has identity mass 3/4 and swap mass 1/4; realize each pair by
priced cuts, local riffle, stacks. Thus each row of the resulting noise law
has every atom >=4^-L, minorization alpha>=N!/4^L. Repeating the macro gives
arbitrarily small TV for eps>0. This is a termination/existence fallback,
not a practical algorithm or a claim for profiles forbidding these actions.
Prove network coverage structurally (or use the standard insertion/bubble
network proof). Other profiles need their own reachability proof.

For the 500/50 synthetic fixed-routing witness in the reference code (3s
riffle, 2s cut, 2s stack, 1s move), two rounds of ten 50-card batches with r=16,
repeated 133 times, yield bound 0.000914944 but 42,560 riffles. This is
intentionally a **loose upper bound**, not a practical recommendation.
A meaningful solver must improve this or find better families. Better
contraction via pair DP, spectral/projection bounds on block kernels, exact
small-cell quotients, topology search, and randomized-count routing if
allowed are directions. Do not merely optimize r in this one family.

## E. New scalable exact ideal routing with explicitly randomized counts

This is a potentially much faster *different allowed-operation model*. It
uses sampled split sizes (from an external RNG or another explicitly modeled
random source). It requires no random card-identity access or unpriced
uniform-subset selection. The source and destination local shuffles are real
finite riffles. Do not enable it if the profile lacks a legal priced way to
sample/consult/count these sizes.

Take source pile sizes n_i (<=M) and target working pile sizes m_j (<=M), sums
N. Independently sample a uniformly random assignment of N **abstract slots**
to destination labels with exactly m_j occurrences of j. Count table T_ij is
number of slots in source i assigned label j. Sample via multivariate
hypergeometric draws, or shuffle the abstract destination-label list with
computer RNG; only the table is used physically. Counts may be zero. Its law
on tables with correct margins is

```
Pr(T=t) = (prod_i n_i! * prod_j m_j!) / (N! * prod_ij t_ij!).
```

Then (1) shuffle each source pile independently; (2) split source i into
contiguous chunks of lengths t_i1,...,t_iq, omitting zeros, move each chunk
and stack into its destination in a fixed order; (3) independently shuffle
each destination pile; (4) stack all destinations into the final deck.
All handling is priced and all riffles fit M. The realized table is independent
of the local shuffle noise. The physical operations are deterministic given
that table and the local noise, and do not inspect card identities.

**Exact ideal theorem:** replace each source and destination shuffle by an
independent perfect local uniform permutation *for analysis only*. For a
particular allocation of named cards to destination piles with counts t,
the conditional probability of realizing those memberships after source
shuffles and contiguous routing is `prod_ij t_ij! / prod_i n_i!`. Multiply
by the table law: every allocation of the correct capacities has mass
`prod_j m_j! / N!`, independent of its original owner histogram. After
independent uniform destination orders each ordered output has mass 1/N!.
This proves uniformity by a direct fiber count, without enumerating the
contingency table space. Reuse `HistogramFiber`, `MultiPileFiber`,
`DestAllocComposition`, `FiberDisintegration` for structural cardinality
lemmas. The table sampling law and actual chunk-routing kernel must both
appear in the theorem. Check arbitrary starting deck by relabeling.

**Finite GSR theorem:** let the local noise laws be Q_l (one for every source
and destination batch), with respective uniform laws H_l. Under a common
independent table draw, final deck is a deterministic function of the table
and all local noise. Pushforward contracts TV. Thus

```
TV(actual,U) <= TV(product_l Q_l, product_l H_l)
             <= min(1, sum_l delta_l,
                        1/2 * sqrt(prod_l(1+chi2_l)-1)).
```

The chi-square product identity follows by expanding the square of the
likelihood ratio, product expectation under H, and mean-one normalization;
Cauchy-Schwarz gives TV<=sqrt(chi2)/2. Square the inequality to use exact
rational arithmetic (no floating threshold decisions). For one s-card batch
of r binary riffles, with Eulerian numbers A(s,d), exact formula:

```
a=2^r
chi2(s,r) = s! * sum_{d=0}^{s-1} A(s,d)*C(a+s-1-d,s)^2 / a^(2s) - 1.
```

(Use zero binomial when top<s; s=1 gives zero.) This is O(s) given the
Eulerian row, no factorial-sized permutation enumeration. Reuse likelihood
and descent-count machinery and BLTVBounds' weighted Cauchy-Schwarz.
The same product-noise inequality works for many finite independent
batches in a deterministic route, compared to their ideal schedule; add
that ideal schedule's nonzero TV. Do not assume conditional independence
for adaptive defect branches or state-dependent local noise.

**Exact expected handling cost (simple constant-cost profile):** K is the
number of nonzero t_ij. Each source/destination is nonempty. Including initial
split into p piles and final stack of q piles, total binary cuts = K-1,
concatenations = K-1, and routed chunks moved = K. (Count each initial and
final operation explicitly; add all other setup/handling if required by
profile.) `K<=min(N,p*q)` and

```
E K = sum_ij (1-C(N-m_j,n_i)/C(N,n_i)).
```

The probability cell ij is zero is hypergeometric avoidance. For constant
seconds the expected time is exact rational; worst-time bound follows from
K's upper bound. With size-dependent costs, evaluate expected operation cost
from the relevant marginal(s) or use safe intervals; do not multiply a
single unrelated median by all sizes. Count consultation and count accuracy
costs are explicit. Include table-space feasibility; no infinite table space
assumed. May reduce chunk moves via optimization of allowed routing, but
recompute exact physical cost.

Independently executed reference witnesses with synthetic 3s/riffle, 2s/cut,
2s/stack, 1s/chunk move, 5s whole count-table sampling/consultation, cap=50,
no other setup or fatigue costs, balanced equal-sized piles, common r in
source/destination, epsilon=0.001:

| N | r per batch | riffles | TV upper (rounded display) | expected seconds |
|---:|---:|---:|---:|---:|
| 100 | 17 | 68 | 0.000786421 | 225.000 |
| 200 | 18 | 144 | 0.000556084 | 512.999996 |
| 500 | 18 | 360 | 0.000879245 | 1579.077222 |
| 1000 | 19 | 760 | 0.000621720 | 4137.046016 |

At N=500, E K=99.615444..., K<=100, worst seconds<=1581. The exact comparison
is chi-square <=4 eps^2 in the reference, not the rounded display. These
are synthetic **feasible incumbents**, not proven optimum, nor human timing
measurements. Optimize r_i,r'_j, pile sizes and route plans, prove the
certificate, compare with other legal families and lower bounds in the same
operation model. Do not confuse sampling a table with physically selecting
random cards for free. The random count route may be disabled for a real
person if precise counting is difficult or not practical.

## F. Excluding cheaper physical protocols: lower bounds and search

Upper certificates alone are not an optimizer for actual TV. A support or
projection obstruction is useful only if it excludes the candidate or a
whole search subtree, with the stated model's operation/time constraints.
The following are constructive first lower bounds, followed by refinements.

### F1. Information and support (global budget obstruction)

For a distribution supported on S outputs, TV to uniform on S_N is at
least 1-|S|/N!, by considering the support event. A deterministic operation
cannot increase support. A binary GSR riffle on s cards has at most
2^s-s distinct outputs (Eulerian counts of permutations with <=1 descent,
or directly merge the s+1 identity-producing source words among 2^s words).
For s=1 the multiplier is 1. Composition therefore gives the necessary
condition

```
prod_riffles (2^s-s) >= (1-eps)*N!.
```

This condition applies to any fixed sequence with deterministic handling,
not merely the source/destination family. At N=500, cap=50, eps=.001,
at least 76 binary riffles are required; at 3s each, time >=228s even
before handling. The reference computes this with integers. This does not
certify optimality of the 42,560-riffle fixed-routing witness. It does not
apply unchanged to randomized-count routing (that supplies additional
randomness).

For variable costs, relax physical legality and compute the largest support
multiplier achievable at time <=b, using an unbounded knapsack:

```
F(0)=1
F(b)=min(N!,max(F(b-1), max_{c_a<=b} F(b-c_a)*support_a)).
```

Use integer time ticks and exact integer arithmetic. Include every allowed
stochastic action, even if it is inconvenient for the bound. Deterministic
operations have multiplier 1. First b with F(b)>=(1-eps)N! is a global
cost lower bound for fixed scripts with those positive action costs. If
all multipliers are 1 and epsilon<1-1/N!, prove infeasibility. For a
particular prefix use its actual support or a proved support upper bound,
then multiply by the suffix knapsack bound. Ignore layout constraints only
in the relaxation, never in the actual upper witness. Avoid allocating a
knapsack table up to a huge number of ticks; use exact dominating action
ratios, bounds on logs, or scaled cost intervals in that case. Every
rounding decision must be in the direction that makes exclusion sound.

Sharper information bound: for eps<=1-1/N!, the entropy continuity
inequality gives H(mu)>=log(N!)-h(eps)-eps*log(N!-1). Independent
position-action noise gives H(mu)<=sum H(noise_a). Each local GSR entropy
is computable from its Eulerian likelihood masses without enumerating
permutations. Prove the needed continuity inequality or reuse a verified
version; use directed rational/interval log bounds. This provides another
cost knapsack relaxation with more realistic per-riffle information.

For randomized scripts, include the random control outcomes in the
information accounting. A finite stochastic macro with a fixed declared
kernel can use its own support/entropy upper bound and time cost. A lower
bound using worst-case path cost cannot be used for expected cost without
a separate proof. If allowing arbitrary adaptive random policy mixtures,
state the policy class and objective; a mixture may beat deterministic
optima, and the finite fixed-script enumeration proof no longer suffices.

### F2. Cheap exact projections for actual physical operations

For any observation f, TV(f_*mu,f_*U)<=TV(mu,U). Use named-card positions,
pair positions, membership in a designated block, selected original owner
colors, relative ordering, etc. A bad projection is a genuine exclusion.
A good projection is not a full-deck upper bound without a proven uniform
conditional fiber or other structural theorem.

A useful exact forward binary GSR marginal, old position x -> new y in a
pile of s (zero-based):

```
P_s(x,y) = C(y,x)/2^(y+1) + C(s-1-y,s-1-x)/2^(s-y).
```

Out-of-range binomials are zero. Derive by uniform binary source words. If
card x is from the left source and emerges at y, the y previous symbols
contain exactly x L's and symbol y is L. The remaining symbols are free;
these conditions imply the random cut is >x. This gives the first term.
Reversal of word and deck gives the right-source term. Verified against
all literal noise laws for s=1..6 (91 entries) in the reference. Multiply
local marginal matrices to track actual repeated finite riffles, compose
with deterministic slot permutation matrices. Embed into N slots; update
only affected columns of the N x N matrix. The maximum over cards of
half the L1 distance of their positional marginal to 1/N is an actual TV
lower bound. For selected pairs, derive joint transition probabilities
by counting source words with two positional constraints (do not multiply
same-block marginals). Track selected pairs, not a dense N^4 tensor when
N is large. Reuse BL mode lower bounds for legitimate fixed-pair exchange
projections and the original-owner quotient for its real kernels. For
fixed deterministic cuts, use their position action, not the subset law.

A prefix reachability obstruction: if some card can only reach set R of
positions under *all* legal suffixes cheaper than an incumbent, its final
marginal has support in R, so TV>=1-|R|/N. Overapproximate possible suffix
reachability via time-layered layout/position graphs; a larger reachable
set makes the bound weaker but safe. For a particular complete script,
pull shuffle blocks back through all intervening deterministic position
permutations to a common slot frame. If the union of those blocks has
disconnected components, cards cannot cross components in that frame.
If component sizes are g_i, support <=prod_i g_i! and hence TV>=1-prod_i
g_i!/N!. For cheaper subtrees, prove connectivity or support obstructions
that hold for every suffix; never assume the prefix's graph is final.

### F3. Refinable actual-TV bounds (not merely a single sufficient budget)

An exact universal fallback is finite trajectory enumeration over the
literal kernels. If q is the mass accumulated from a subset of trajectories
(0<=q(x)<=mu(x) pointwise; missing mass eta=1-sum q), then

```
L = sum_x max(q(x)-1/N!,0)
L <= TV(mu,U) <= min(1,L+eta).
```

Proof: TV is the sum of positive discrepancies, and the positive-part
function is monotone and 1-Lipschitz. Enumerate trajectories or aggregate
blocks of trajectories with exact masses; high-probability mass first can
improve intervals early. Full enumeration collapses the interval, so this
is a mathematically complete verifier even in equality cases. It may be
intractable on a large instance; do not pretend otherwise. More powerful
bounds use orbit aggregation, tensor contraction, branch-and-bound on
likelihood classes, and conditional-uniform decompositions, only with
proof of exactness or explicit residual error. Maintain an interval
[L_tv,U_tv] and refine until either U_tv<=eps or L_tv>eps. Combine valid
bounds by max of lowers and min of uppers. Float simulations can prioritize
search but cannot decide an exact TV threshold by themselves.

### F4. Search strategy and the missing large-optimality proof

Start with an incumbent from existing certified two-pile protocols where
legal, deterministic overlapping block routes, and other families, with
randomized counts only if enabled. Optimize local batch lengths and routing
choices using actual size/cost profile. Consecutive same-pile riffles fuse
algebraically but must still be charged individually. Disjoint operations
with independent state-insensitive costs commute; canonicalize only after
proving the physical/layout/cost/noise equivalence. Do not prune using
only current TV, scalar histogram error, first eigenmode, or the worst
case of a sufficient upper bound. Two histories with the same TV can have
very different future mixing behavior.

For a fixed candidate family with product chi-square bound, minimize
cost subject to product(1+chi2)<=1+4eps^2. A rational Pareto DP over batch
sizes and riffle counts, discarding pairs dominated in both cost and product,
can efficiently optimize this *certificate*. It supplies an incumbent, not
actual-TV global optimality. Exact frontier tie handling, terminal setup and
layout costs matter. Then use the exact/projection/refinable lower bounds
to explore cheaper non-family alternatives.

Maintain cost-ordered unresolved frontier and feasible incumbent. Exclusion
certificates must cover every omitted cheaper subtree: cost alone, legality,
proved symmetry/dominance, information/reachability bound, a projection or
an exact/interval TV rejection. At a leaf where the upper is too large
but lower is still below threshold, refine rather than discard. Positive
minimum cost and a finite action grammar imply a finite set of cheaper
scripts; exact rational law evaluation gives a terminating ideal algorithm
if an incumbent is available. The challenge is to make it practical for
N=500; the previous proof campaign did not solve that complexity problem.
Do not claim that a loose information bound is matching, or that a solver
termination theorem is empirical performance evidence. If a profile
cannot be solved in the available compute, report the actual frontier gap
and keep this as unfinished mathematics, not a passed acceptance row.

Suggested next research order: obtain production exact small oracle and
large incumbent first; implement position/selected-pair projections and
support cost lower bound; explore cost-budget search with state canonical
forms; then prove stronger block-mixing and exclusion bounds guided by the
actual unresolved cheapest candidates. Consider spectral comparison of
products of local heat-bath projections on the full permutation group,
representation-theoretic block symmetries, and exact lumping by common
intersection cells, but no theorem that a few low-order marginals control
full TV without proof. Use independent counterexamples to choose where
more formal mathematics is needed. A 500-card profile with close or zero
gap is the priority, not another large module count.

## G. Stronger model: per-operation human defects (after the ideal planner)

The user explicitly requests this as the second phase. Do not treat an
imperfect realized permutation as being individually 'close to random';
TV is a property of the operation/protocol distribution. The profile may
provide a conditional probability of entering a good execution regime,
and a closeness bound on the *conditional kernel* in that regime.

### G1. Conditional quality envelopes

For operation a (parameters include pile sizes and technique), nominal
kernel K_a, actual kernel L_a, and any legal current physical state/history,
assume bad-regime probability <=delta_a; conditional good-regime law G_a
has row TV to K_a <=beta_a; conditional bad law is any admissible B_a.
By convexity of TV,

```
TV(L_a(x,.),K_a(x,.)) <= eta_a = delta_a + (1-delta_a)*beta_a.
```

No independence of defects over time is needed if these bounds hold
conditionally for every history; use successive coupling/telescoping on
history-augmented states. A marginal average defect rate from an
experiment is NOT automatically such a conditional bound. Good/bad regimes
and defect probabilities must be defined before estimation. If actual
model is a stationary mixture of explicit position-action laws (e.g.
identity failure, biased label law, correlated cut-first word law), use
that law directly; it can yield much tighter guarantees than adversarial
row errors. Correlated across attempts? Include latent states/history or
use the uniformly conditional envelope. The baseline profile is not
implicitly assumed to have independent errors.

For a fixed ideal script with robust layout compatibility, telescope:

```
TV(actual final,U) <= min(1, B_ideal + sum_a eta_a).
```

The sum is sufficient but grows with length; do not reject true feasibility
merely because this bound is large. If composing repeated nominal blocks
with certified full-row Dobrushin coefficient kappa<1 and blockwise
perturbation eta_t, then e_{t+1}<=kappa*e_t+eta_t. This follows by applying
the ideal block to the actual incoming distribution and comparing the
actual block rowwise. For constant eta,

```
e_t <= kappa^t e_0 + eta*(1-kappa^t)/(1-kappa).
```

Use the *full* coefficient (max TV over all row pairs). The neighbor-only
coalescence q in §D2 gives full coefficient <=min(1,(N-1)*(1-q)^k) for k
macro repetitions; it does NOT imply global TV factor 1-q for a single
macro. Choose a large enough block or stronger coupling. This recurrence
can tolerate persistent error, but an arbitrary nonstationary defect may
create a real nonzero error floor. A floor in this upper bound is not a
proof that smaller actual TV is impossible; provide a matching adversarial
example or lower bound to claim robust infeasibility.

If every admissible actual block is uniformly stationary and has common
minorization L(x,.) >= alpha U (or suitable uniform contraction), direct
contraction gives e_t<=(1-alpha)^t e_0 without adding a linear error budget.
A good component with probability >=1-delta and uniform component >=alpha
has minorization >=(1-delta)*alpha, but stationarity of the residual must
be established separately. Reuse `PositiveMinorization` and the improved
GSR atom formula. For biased labels with independent history composition,
reuse `BiasedHistories` sequential bridge and collision sums; for clumping
use `CorrelatedCutFirst` instead of rearranging independent binary words.
These are operation-specific certified kernels, not claims about all humans.

### G2. Layout failures, retries and time

A miscounted cut can have a different layout, exceed the next riffle cap,
or invalidate the rest of a fixed script. Do not silently condition on
success, repair the layout for free, or discard missing/misplaced cards.
Model as an augmented state with observed fault (or hidden fault), explicit
legal recovery, retry or abort outcome. Card conservation is mandatory for
a successful run; an abort/lost-card outcome belongs to a cemetery state
outside S_N. TV to U on the enlarged space charges all its probability.
A conditional-on-success TV result must additionally report success
probability and must not be represented as unconditional TV.

Price detection, retry, extra counting, fatigue and recovery explicitly.
Under independent retry success probability p and fixed attempt time t,
expected attempts=1/p and expected time=t/p; under uniformly conditional
success probability >=p, expected attempts <=1/p (tail bound). If failure
leaves a different state, this formula alone is not the plan cost or
shuffle law. An observed failure policy may recover, but include its
actual kernel and elapsed time. Unbounded geometric retries have no finite
worst-case duration; use expected time or explicit truncation/abort policy.
If a defect parameter changes time and quality simultaneously, define
whether optimizing mean time with robust quality, worst-case time over a
profile set, or another user-chosen objective. Start with robust quality
and expected or fixed supplied operation seconds; show separate sensitivity
rather than mixing units.

### G3. Robust optimality and acceptance

For a declared uncertainty set Theta (joint admissible conditional laws,
including any constraints on correlation), require

```
sup_{theta in Theta} TV(mu_sigma(theta), U) <= eps.
```

For exclusion, it suffices to exhibit one admissible theta with TV>eps;
nominal is such a witness if included in Theta. For feasibility prove the
upper bound uniformly over Theta. Exact finite uncertainty sets can use
all scenario laws; boxes/continuous uncertainty need interval bounds or
proof of where the supremum occurs. Do not take maxima of isolated
parameters as if their worst choices were necessarily compatible. The
robust optimum with the same time objective cannot be cheaper than nominal
if nominal belongs to Theta. If time objective changes, don't assert this
inequality without justification. Return robust upper/lower cost gap under
the same policy/model. Prove reduction when delta=beta=0.

Reference control: for a two-card binary riffle, identity mass 3/4 and
swap mass 1/4. Let independent failure probability delta mean no-op, so
swap mass=(1-delta)/4. Uniform remains stationary; after r passes
actual TV= (1/2)*((1+delta)/2)^r. At delta=1/5 and r=3 the exact value is
27/250 vs nominal 1/16. At epsilon=1/10 the minimum in the two-card
riffle-only grammar changes from three to four passes, i.e. 9s to 12s at
3s per pass. Deterministic permutations do not change TV and cannot improve
this two-card symmetric law. This shows a concrete effect on needed time, not
just a loose error budget. Counterexample to assuming stationary defects:
if nominal is uniform on two cards and bad branch always returns the same
ordered deck, the mixture has stationary bias TV=delta/2. It is a
state-dependent permutation, preserves cards, yet breaks uniformity. A
third control: failed cut must make illegal next layout observable or
recovery necessary; charge both time and failure mass. Do not pass a test
by replacing finite riffles with perfect resets (the perfect reset in the
counterexample is explicitly an abstract model for proving a limitation).

## H. Measurement and practical handoff

Use existing timing records and extend schema with person/profile ID,
operation parameter sizes (both input/output), technique, counting/moving
steps, attempts, elapsed time, good-regime quality model and calibration
provenance. Input profiles can be estimates, synthetic fixtures, or fitted
from measurements. Distinguish confidence in measured error rates from
the TV guarantee conditional on the profile; if estimating an envelope,
provide a statistical confidence statement under stated sampling assumptions.
Never invent empirical data. A representative or average-person profile
is an explicit aggregate of specified timings/capabilities; optimizing
that profile is not mathematically the average of each individual's
optimum. Individual profiles are first-class. Give actual human-readable
instructions with per-action and total seconds; thresholds and cost regime
comparisons; upper and lower certificates and assumptions. The main result
should answer the user's deck-size and dexterity question, not just link
an inventory of Lean files.

## I. Focused first implementation sequence

1. Implement profile, action semantics, replay/cost and exact tiny solver;
   produce the N=3 crossover and old 99-card regression with honest model
   labels. Compile the new generic action/cost semantics; prove exact
   verifier soundness, not necessarily a formal priority queue.
2. Implement the priced randomized-count route and fixed overlap route;
   prove §E fiber/product bounds and §D pair coupling. Run large examples
   with certificates and actual serialized human actions. These are upper
   witnesses; no declarations of optimality yet.
3. Implement §F1-F3 exclusions and actual-TV interval verifier. Connect
   them to one anytime search over the declared grammar. Prove the
   cheaper-domain coverage contract and run cost-regime examples. Improve
   large-deck bounds guided by unresolved gaps. Publish a genuine optimal
   large-deck result before marking the ideal task complete.
4. Add §G defects, conditional time/recovery model and robust optimization.
   Run nominal vs defective profiles, including failure of naive guarantees.
   Produce optimality/remaining gap in the robust model, not just a model
   description. Reuse existing formalization whenever it suffices.

Suggested names are not binding, but interfaces are: `PhysicalAction`,
`HumanProfile`, `Plan`, `PlanExecution`, `certifiedTVInterval`,
`checkFeasible`, `checkCheaperExclusion`, `OptimalPlan` (and robust versions).
An `OptimalPlan` theorem must quantify over all cheaper *legal* plans in
that profile and grammar, on actual TV, not a predicate defined by the
candidate upper bound. A `BoundedPlan` type has a separate global lower
cost bound. Keep executable exact arithmetic and Lean verifier theorem
connected with typed consumers on actual returned plans. Do not replace
large-deck integration with a list of standalone example declarations.
