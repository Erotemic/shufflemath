# Finite-model implications for the timing optimizer

Date: 2026-11-28. Companion to [deep literature notes](2026-11-28-deep-literature-notes.md) and [experimental plan](../experimental_plan.md). The following are worked derivations and proposed implementation targets, not a claim that they are novel or all proved in Lean. The evidence for numerical examples is `python experiments/literature_model_checks.py` (standard library, exact fractions). Current formalization status should be verified at HEAD. No human observations are manufactured here.

## 1. Major new candidate: randomized exchange size eliminates ideal allocation error in one round

### Two piles, uniform subsets

Let `S` denote the current m-subset of an N-card set, with `ell=N-m`. The fixed-k exchange kernel chooses independent uniform k-subsets of S and its complement and swaps them. For any target m-subset T, define `k=|S\T|=|T\S|`. There is exactly one pair of chosen subsets producing T, and `C_k=choose(m,k)*choose(ell,k)` possible targets at that distance. This is the same reachable-support argument already used in the fixed-pair proof.

Choose the exchange size **independently** with

```
w(k) = choose(m,k)*choose(N-m,k)/choose(N,m),
0 <= k <= min(m,N-m).
```

Vandermonde (or counting all m-subsets by distance) gives `sum_k w(k)=1`. The mixture row is

```
K(S,T) = w(|S\T|)/C_(|S\T|) = 1/choose(N,m).
```

Thus the mixed-size exchange is exactly uniform on allocations from *every* starting allocation, not merely stationary, and does not need any local reset beforehand when the selected subsets are truly uniform. Follow with a uniform local reset for the exact ordered-deck law, or a finite local shuffle for its error bound. Include k=0 and boundary k values; the fixed-k library's strict positive admissibility must not silently remove probability mass. Existing `fixedPairKernel`, its constant weights/choice injectivity and general local lift should suffice to prove the mixture theorem; no asymptotic spectral analysis needed. For a given fixed S, if each conditional distance class is uniform, the exact allocation TV for an arbitrary mixing law v(k) equals `TV(v,w)`; this makes approximate k sampling an explicit additional error budget. Do not substitute a uniformly random integer k, which gives the wrong weights.

### A physically cheaper implementation using a randomized contiguous cut

Let H be the uniform independent within-pile shuffle. For each k, let D_k be the fixed position permutation that recombines, moves the first k cards to the bottom, and splits again at m (or a block swap exchanging exactly k positions across piles). With `0<=k<=min(m,ell)`, each pile sends k positions to the other. From a deck with allocation S, H makes the identities at these positions uniform k-subsets of their piles. Therefore `H D_k` has the fixed-k allocation pushforward. A final H supplies the uniform order. Averaging over the law w gives

```
H D_w H = U_N   (constant-row exact uniform kernel).
```

This is a derived, proposed formal theorem. Its physical operation uses only **one** cross-pile transfer, without having to pick 25 separate random identities by hand. The randomness in the exchange size must come from an independent source (e.g., a random-integer sampler on a phone), not from a biased guess about which cards were drawn. Sample one uniform integer in `[0,choose(N,m))` and locate it in cumulative integer weights `C_k`; a random-bit rejection algorithm avoids rounding/modulo bias. This is a small exact sampler, not an instruction to shuffle via a phone or to fabricate independent randomness. The expected sample cost, count time, any failures, and screen/handling overhead belong in the timing data. An approximate RNG distribution is an additional model assumption; a uniform integer is the mathematical idealization. The computation is feasible using big integers. For 99 cards with 50/49 split the expected k is `2450/99 ≈ 24.7475`, and standard deviation about 2.49987; typical block size is close to 25 but must vary. The probability of any rare k outside what is comfortable cannot be dropped without charging its TV error. A policy allowing external randomness is a separate operation class; if the player declines it, compare deterministic-size schedules instead.

If F_pre and F_post approximate H in row TV with errors `delta_pre`, `delta_post`, then by contraction/telescoping

```
TV(delta_d F_pre D_w F_post,U_N) <= delta_pre + delta_post
```

for every deterministic starting deck, hence every start distribution. This is independent of all count-chain mixing residuals. Important: H is necessary before the fixed-position cut and after it to use this argument. The terminal-only result for independent uniform **subset** swaps is not transferable to a random-size position permutation with no pre-reset. A random cut alone has tiny support and cannot be uniform. Existing reset-absorption/physical membership lemmas are a good basis for the proof.

### Concrete conditional cost comparisons

All entries assume independent ideal GSR riffles on the stated working sizes, an exact independently sampled w where used, and accurate position operations. A bound is not a measurement. Use strict `<0.001`; the collision coefficients for 50/49 are 1225 and 1176. Candidate schedules:

| Model/action family | Riffle counts | Cross operations | Bound on terminal TV |
|---|---|---:|---:|
| Full-deck 99-card GSR, if feasible | 17 on all 99 | 0 | 0.000861710168 (exact local TV) |
| Fixed k=25 uniform subsets, terminal only | 22+21 | 3 | 0.00087858293 (existing collision certificate) |
| Fixed k=25 uniform subsets, terminal only | 16+16 | 3 | 0.00090484 (exact local product TV + q3) |
| Random k uniform subsets, terminal only | 22+21 | 1 | 0.00085282326 (collision bound, q=0) |
| Random k uniform subsets, terminal only | 16+16 | 1 | 0.00087907655 (exact local product TV, q=0) |
| Random k fixed-position cut with pre/post reset | (23+22),(22+22) | 1 | 0.00099885464 (collision sum, 89 total) |
| Random k fixed-position cut with pre/post reset | (17+17),(17+17) | 1 | 0.00087907707 (exact local product TV sum, 68 total) |
| Fixed k=25 cut, 4 reset phases | (18+18) at each phase | 3 | 0.00090484 (exact local product TV sum + q3, 144 total) |
| Fixed k=25 cut with idealizations before each of 3 cuts and after last | (24+23),(24+23),(24+23),(23+23) | 3 | 0.00095159862 (collision sum incl. q3, 187 total) |

The 89-riffle allocation is a minimum of the equal-cost collision-sum criterion (greedy marginal halving); the exact product TV row is a feasible schedule, not a claim of optimality across all exact allocations. Values are derived independently; only previously documented existing theorems are reported as proved. The direct 99-card GSR option should be timed if physically feasible. The 43-riffle minimum established for the earlier fixed-k sufficient bound is not a global optimum across randomized sizes, different models, or sharper bounds. Likewise a lower bound on the number of *fixed* 25-card exchanges cannot rule out the one randomized-size exchange.

If local riffle cost is r for both piles, deterministic cut cost d, random k overhead g, uniform subset cost u (all seconds), comparing the new candidate `68*r + d + g` against the fixed-size candidate `144*r + 3*d` uses the same exact-local-product bound method; neither is necessarily the cheapest schedule in its class. The collision-bound alternatives are `89*r + d + g` versus `187*r + 3*d`. Both comparisons suggest expanding the candidate space. Measure actual costs and search both. When k varies, expected cross cost is `sum w(k)c(k)`, not necessarily `c(E k)`. Report expected duration and uncertainty, or a worst-case time cap if requested. Randomized schedules are constrained by TV of the *mixture*; generally `TV(sum w_i P_i,U)<=sum w_i TV(P_i,U)`, not equality. For the uniform-allocation mixture above, the equality-to-uniform statement is exact and stronger than averaging fixed-k residuals. Do not optimize k using observed card faces or hidden identities; the all-start proof assumes identity-independent actions.

### Arbitrary-pile extension (proposed)

For capacities `(n_i)` before and `(m_j)` after a repartition, sample an integer transportation table X from the stationary table law for original-pile categories:

```
P(X) = prod_i n_i! * prod_j m_j! / (N! * prod_{i,j} X_ij!)
row sums n_i, column sums m_j.
```

Choose a deterministic position bijection D_X sending X_ij positions of source i to destination j. Uniformly randomize within source piles, then use D_X, then independently uniformly randomize each destination pile. Conditional on X, each allocation with that table is equally likely (partition-gluing count). Mixing with P(X) gives uniform destination allocation and then uniform ordered deck. Equivalently sample a virtual random allocation of position indices, record only its table, and use fixed contiguous sub-block transfers; the software never needs to know the actual card identities. Proof can reuse `multiPile_card`, histogram factorial counting, and uniform lift. This generalizes random k. Physically counting many sub-blocks might be costly; keep the two-pile candidate first. Also separate exact capacity changes and reassembly; all positions must be covered by a bijection. Treat arbitrary table sampling and external RNG as optional action classes, not assumed free or mandatory.

## 2. Finite local error models worth implementing (in priority order)

### A. Exact fair GSR, not only the birthday bound

Let `a=2^t`. For inverse stable sort, the per-permutation probability depends on descent count d:

```
p(n,a,d) = choose(a+n-1-d,n)/a^n (0 for invalid binomial).
A(n,d) = (d+1)A(n-1,d) + (n-d)A(n-1,d-1)
A(0,0)=1.
```

`TV = 1/2 sum_d A(n,d)*|p(n,a,d)-1/n!|`. An equivalent implementation uses uniform likelihood ratios `L=n!*p`; for independent pile shuffles the product ratio is `prod L_i`, and TV is `1/2 E_uniform |prod L_i - 1|`. For two piles, enumerate the descent pairs, not the permutations (50*49 terms). For many piles, start with the sum of per-pile TV bounds; exact product-class enumeration can grow exponentially in pile count. For two pile local error at 16+16 on 50/49 the exact product-TV is `0.0008790765494`; at 17+17 it is `0.0004395385341`. These are exact computations using the published formula (Bayer–Diaconis) but not new Lean theorems. A formalization needs the weak-label sequence count, Eulerian recurrence and rank orientation. Existing exact single-pile implementation in `visualizations/shuffleviz/model.py` should become shared rather than duplicated; the companion script is an independent reference check.

### B. Biased independent labels (Fulman finite bound)

If a local shuffle has binary iid label probabilities `(p,1-p)`, independently for each card and each successive shuffle, the probability that a pair shares its entire label history after t rounds is `(p^2+(1-p)^2)^t`. A collision-free history vector sorts into an exactly uniform permutation by exchangeability; the union bound gives

```
delta(n,t,p) <= min(1, choose(n,2)*(p^2+(1-p)^2)^t).
```

For a deterministic sequence of label probability vectors `p_l`, replace the t-th power by `prod_l sum_j p_l[j]^2`. This is a direct extension of Fulman Proposition 1/Theorem 1; the same argument as our fair collision proof suffices. No empirical estimates needed to evaluate an assumed parameter range. If `p in [0.5-h,0.5+h]`, the worst binary collision factor is `0.5+2h^2`. State the range as a sensitivity assumption, not a confidence interval for the player. For nonuniform independent history labels with mass vector q, exact collision-free probability is `n!*e_n(q)` where e_n is the elementary symmetric polynomial. For repeated equal p, the history types grouped by Hamming weight have masses `p^j(1-p)^(t-j)` with multiplicity `choose(t,j)`; coefficient of z^n in `prod_j (1+q_j*z)^(choose(t,j))` yields e_n. Compute via truncated polynomial DP or Newton identities, exact rationals. For the reverse permutation the chance is precisely this quantity divided by n! in the inverse convention, and the collision-free uniform mixture gives the matching separation upper bound (and equality). This is distinct from exact TV; see Assaf et al. Do not group the full biased-riffle TV by descent count alone.

### C. Uniform interleaving conditional on arbitrary cut sizes: a simple finite bound

This is the model in Sellke–Shi–Wang's broad cutoff work; the following finite proof is our derived implementation proposal, not a quoted theorem from that paper. Suppose the n cards are cut into packets of sizes `(s_1,...,s_b)`, and the interleaving word is uniform among words with those symbol counts. For the inverse shuffle, stable-sort positions by that uniform fixed-composition word. Label assignments are exchangeable (not independent within a word). The probability a fixed pair of positions receive equal labels is

```
c(s) = sum_j s_j(s_j-1)/(n(n-1)).
```

The probability is the same for any two positions. For independent successive words of fixed sizes `s^(l)` (or independent exogenous random cut sizes with uniform interleaving), relabel each new word by current card identities. Conditional on all earlier words, its law in card identity coordinates is unchanged by the current permutation, by exchangeability. Thus these identity-labeled vectors are independent across rounds, and their joint law is invariant under common relabeling of cards. Stable sorting the successive labels sorts by lexicographic histories (newest label first). Conditional on all histories distinct the induced permutation is uniform by common relabeling symmetry. For n>=2,

```
TV <= min(1, choose(n,2)*prod_l c(s^(l))).
```

For independent random size vectors, use `prod_l E[c(s^(l))]`. For an exogenous dependent sequence of cut sizes independent of the word interleaving randomness, condition on the entire sequence, then average the product. This last rule does not apply to choices dependent on previous word outcomes or card identities. Uniform conditional word law is essential; exact bisection with deterministic alternation is not this model. For forward shuffles invert the total product, reverse the schedule and apply the same argument; the product bound is independent of ordering. For n=0 or 1 the permutation is already uniform. Balanced exact bisection has c=(n-2)/(2(n-1)) for even n, slightly below 1/2. For an iid binomial fair cut the expectation is 1/2, recovering the GSR collision factor. This is a useful robustness scenario for humans who cut close to half but do not sample binomial sizes. It does not assert their interleavings are uniform. Reuse `rankEquiv`, inversion, uniform pushforwards, and the collision-coupling argument, replacing independence across cards by exchangeability. Proof checks in companion script enumerate small histories, verifying pair tie probabilities and conditional permutation uniformity.

### D. Published clumpy/dealer model: finite comparisons without pretending iid labels

Use Jonasson–Morris's symmetric source-word law with stay probability p. For one word w of length n with s switches, `P_p(w)=1/2*(1-p)^s*p^(n-1-s)`. This is a forward riffle source word (cut at its symbol count); inverse stable sorting needs the opposite convention. For independent repeated words, the entire word vector likelihood relative to fair GSR depends only on the *total* number of switches. Therefore the TV between t-word laws is exactly

```
D(n,t,p) = TV(Bin(t*(n-1),1-p), Bin(t*(n-1),1/2)).
```

The statistic is sufficient for this comparison; no enumeration of `2^(nt)` words. Pushforward through the same physical shuffle map and triangle inequality give `TV(G_p^t,U)<=min(1,delta_GSR(n,t)+D(n,t,p))`. This is a rigorous comparison for iid rounds of the specified model, not a mixing theorem that decreases in t (D typically grows). With n=50 and t=1, D is about 0.05596 at p=.51, 0.27495 at p=.55, and 0.51773 at p=.60. Even modest deviations make a stringent 0.001 target impossible to certify via this bound alone. This demonstrates why merely assuming a percentage of ideal shuffle efficiency is not defensible. It does not prove the actual clumpy/dealer chain has large TV after many shuffles. The observation metric need not be the full state; the comparison is an upper bound via data processing.

A generic finite eventual-mixing fallback: if `0<p<1`, the word probabilities dominate the uniform word probabilities by `c=(2 min(p,1-p))^(n-1)`. Thus `G_p=c G_GSR+(1-c)R` for a residual stochastic kernel R that also preserves uniform (difference of two kernels preserving uniform). For r binary GSR riffles with separation sigma<1, `G_GSR^r(x,.) >= (1-sigma)U`, so `G_p^r>=c^r*(1-sigma)U` by selecting the all-GSR block in the expansion. This gives geometric contraction for independent r-step blocks. No commuting assumption is needed. The constants are likely unusably small; it is a certificate of eventual convergence, not the practical optimization approach. For adversarial or dependent words a new joint model is necessary. An endpoint p=0 or 1 can be nonmixing. Published asymptotics or new finite bounds may provide much better values; record as unknown rather than extrapolate. Simulate as a separate scenario only, report diagnostics, and label non-certified cases. Do not require a personal shuffle dataset to run the timing optimizer.

## 3. Search domain, lower bounds, and optimization logic

- Start with the fastest practical target under fair GSR, using exact local TV. Add biased and arbitrary uniform-interleaving cut scenarios. Conservative collision bounds are easy to certify but can radically overestimate needed riffles. Compare like with like. Store `model_id`, operation definitions and order, target metric and tolerance, finite proof status, numerical proof method, independence assumptions, and external randomization policy. For `N=99`, a direct full-deck shuffle (if feasible) is a baseline. On 49/50/52-card decks exact fair GSR TV <0.001 first occurs at 16 riffles; on 99 it first occurs at 17. Seven is not perfection, and the choice of tolerance matters.
- Retain action-vector Pareto frontiers rather than just a single number of moves. For measured costs depending on pile size and operation rule, minimize dot product of the action vector with measured costs plus overhead; for random k account for its distribution of costs and whether expected, high quantile, or worst-case time is the objective. Use bounded search with explicit feasible sizes, actions, randomization policy, max steps or upper cost cap. Do not call a feasible solution the global optimum. TV may be a conservative bound rather than exact terminal error.
- For additive local collision error terms `c_i b_i^(r_i)` with equal cost and `0<b_i<1`, each additional riffle has decreasing marginal benefit `c_i(1-b_i)b_i^r_i`. Greedy largest available reduction is optimal for a fixed total count by selecting the largest reductions in prefix order (ties arbitrary). With unequal measured costs, greedy per-second is not guaranteed optimal: use bounded DP/exact Pareto search. Initial/terminal handling costs may depend on schedule, so use explicit action states. Test on small exhaustive cases. The 89-riffle candidate above uses this argument with 4 terms, `b=1/2`.
- For an actual protocol with at most M possible terminal permutations, `TV>=max(0,1-M/N!)` by the support event. A deterministic permutation introduces no support growth; a binary GSR local move on n_i cards has at most `2^n_i` source words, and a random k cut at most `min(m,N-m)+1` branches. For independent random choices, multiply support upper bounds across the schedule. This yields a general necessary randomness/operation budget, even though collisions among paths may make the bound loose. Entropy and sharper spectral lower bounds are future work. Do not derive actual optimality merely by optimizing an upper bound.
- Use known first-mode factors and common spectra only under the matching exchange law. For two fixed piles, the distance-class matrices on m-subsets belong to the Johnson scheme and commute (see Nestoridi–White Section 3; formalize or verify directly). Candidate optimization can exploit this, but a general time-varying multi-pile or finite-shuffle schedule can be noncommutative. The random hypergeometric mixture is stronger than just canceling one eigenmode: all nonconstant allocation modes vanish.
- Prioritize operational costs over new asymptotic theory. If a practical recommendation changes between plausible model scenarios, report it conditional, identify which uncertainty matters, and decide whether additional measurements or a better mathematical bound are worthwhile. Timing alone cannot validate shuffle quality. Do not assign an unsupported human guarantee or a zero cost to random number generation or counting blocks.

## 4. Agent-sized implementation plan

1. Preserve existing proofs and previous timing plan. Read this file and the literature index, not every entire paper. Import exact Eulerian TV into shared numerical code, with product TV and ordinary binary riffle composition. Use rational threshold checks, small exact enumerations and existing regression tests. The companion script is independent verification, not a production optimizer.
2. Add a randomized exchange-size kernel using integer weights C_k, proving normalization by the partition of all membership targets by distance. Extend k=0 with identity. Establish row equality to uniform using existing fixed-pair constant point-mass and symmetry/selection lemmas. Do not unfold `Fintype` of large permutation groups. Construct the state-independent size distribution once; make independent choices explicit. Prove the approximate-size-distribution perturbation bound by ordinary pushforward TV contraction.
3. Formalize H D_w H as a constant-row uniform deck kernel using the deterministic pre-cut bridge; reuse existing local-lift and terminal-reset theorems. Prove finite pre/post telescope and one-way implication for all starts. Export the action and example certificate through the canonical aggregator; numerical schedule examples remain candidates until compiled.
4. Add exact-sampling utility for k and manifests for physical action semantics. Support deterministic-size and randomized-size cut, uniform subset exchange, full-deck riffle and fixed working splits as separate classes. Record RNG overhead, distribution, and feasibility. A full virtual shuffle of position IDs followed by manual reordering is another distinct action class, not a free algorithm; compare if desired.
5. Add local finite bias scenario from Fulman (general iid label vectors, no Fintype enumeration), then arbitrary fixed-composition words. Keep the dealer/clumpy simulator separate. Implement finite word-TV comparison only if useful and record vacuous results; do not claim an empirical human TV bound. Validate each against small exact permutation distributions.
6. Complete the numerical Pareto optimizer and integrate observed timing costs. Compare model-matched bounds, compute selected schedules exactly, and state search completeness. Once ready, time finalists in continuous blocks with uninstrumented normal technique, balance conditions across sessions and record practice. Don't require card-marker measurements.
7. Optional follow-on: general transportation-table reallocation and spectral research, game-specific objectives, deeper clumpy bounds, personal calibration if decision-sensitive. Record these as separate research questions. This note is not a request to abandon the November 28 canonical-library completion plan.

## 5. Reproducibility and limitations

Run `python experiments/literature_model_checks.py` from repo root. This checks random-size exchange rows for all small two-pile configurations (N=2..8), literal randomized pre-cut/post-cut reset distributions on small ordered decks, fixed-composition shuffle histories for small decks, source-word likelihood aggregation, exact Eulerian and product TV values, and equal-cost collision budgets. It does not run Lean, prove the general statements by computation, measure human performance, or establish novelty. The full mathematical proofs are the arguments above; Lean integration remains work for the agent. For exact arithmetic on N=99, avoid literal enumeration of the N! ordered-deck space.
