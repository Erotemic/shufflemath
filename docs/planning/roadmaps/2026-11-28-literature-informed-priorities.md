# Literature-informed revision of the remaining formalization priorities

Date: 2026-11-28. Baseline `05ddae6140b9` plus the previous November 28 handoff and deep-literature notes. This is an amendment to the entire-campaign plan, not deletion of its goals or a new independent research campaign. Read the [attribution crosswalk](../../related_work/2026-11-28-attribution-and-formalization-crosswalk.md) alongside [finite-model implications](../../related_work/2026-11-28-finite-model-implications.md). Reconcile with HEAD before starting; do not re-prove newer compiled theorems.

## 1. Preserve the framework; change the critical path

The original `docs/problem.md` defines a finite constrained optimization problem: local shuffle model and working size, physical cross-working-set operations, measured costs and TV tolerance. This remains the right goal. The established mathematics is support for that goal. New literature makes the following priority changes sensible:

| Priority | Previous gates | Concrete deliverable |
|---|---|---|
| P0 | C0, C8 | Refresh manifest with attribution and precise theorem scopes. Record which references are mathematical prior work, and which formalizations we have actually inspected. |
| P1 | C4 | Finish actual operational cost certificate for the 43-riffle uniform-subset benchmark. Give distinct physical exchange, left-riffle, right-riffle kernels; compose in execution order. Baseline direct 99-card GSR if physically feasible. |
| P2 | R1 plus new random-size action | Formalize the ideal local-reset / deterministic transfer / local-reset identity, first for two piles. Prove the exact TV identity for arbitrary distribution of cut sizes (Section 2), one randomized-size cut as a corollary, and a finite local-shuffle error bound. Compare deterministic fixed-k, varying-k, and randomized-size choices. |
| P3 | R2 (promote earlier) | Use exact Bayer--Diaconis single-pile and product TV immediately in numerical optimizer; formalize the descent-fiber count and Eulerian recurrence (or a certified exact upper bound) on the critical path for useful verified costs. Keep collision bound as regression/fallback. |
| P4 | C1, C2, C3 | Finish generic profile-pushforward transition formulas and arbitrary-pile physical reset/GSR, now motivated by the common theorem in Section 3. Existing Fisher--Yates histogram results are infrastructure; avoid another specialized two-color proof. |
| P5 | C7, R4 | Bounded operational time optimizer; enumerate feasible action classes and certify selected candidates; use exact rational thresholds and actual measured costs. Implement both no-external-RNG and RNG-assisted searches. Produce a Pareto frontier. |
| P6 | C5, C6 | Finish allocation/histogram projection of existing mixing theorem and ordered/changing-capacity schedule results. Relevant general library and game applications, but not a blocker for the first Commander optimizer. |
| P7 | R3, R5, C8 | Bias sensitivity using Fulman and published models; conditional guarantees and limitations. Update documentation, tests, attribution, final theorem manifests and reproducible CLI. |

Do not interpret P6/P7 as abandonment of the broader arbitrary-finite-deck task. They remain part of the full project; the order merely gets a useful first release sooner. Do not treat sharp asymptotic mixing, spectral theory of every chain, new human-model fitting or global optimization over arbitrary policies as required to finish the finite model. Existing results are already stronger than our current needs in some areas. Keep further spectral work as a literature-driven optional research track (Simper 2024; Griffin et al.; Goenka et al.). Use known finite theorems before attempting proofs of open problems.

Parallel work: implementation of exact GSR tables, bounded optimizer, and timing collection need not wait for all Lean proofs. Label exact arithmetic outputs as unformalized until their semantic bridge is checked. Treat the prior plan's C1a profile count as useful, but if it stalls, do P1/P2 rather than spend another session on generalization before implementing the practical operation. Keep all existing verified proofs; don't revert them to numerical approximations.

## 2. A stronger one-cut theorem, rather than just one randomized-size example

### Setup (all cards distinct)

Fix initial ordered deck d, two fixed position piles of sizes m and N-m, N>0, and 0<m<N. H is independent uniform within-pile permutation of both piles. For each k between 0 and min(m,N-m), choose a **fixed** position permutation D_k taking exactly k positions in each pile to the other. The block-exchange geometry/pairing can be arbitrary but fixed, independent of card identities. Let w be any probability law on these k values, sampled independently of local shuffles. Run H, then D_K, then H. In particular k=0 is the identity, not excluded by a BL admissibility structure requiring k>0.

Define `obs` on final decks to count the number of cards from the original left pile now in the right pile. Under uniform deck law, the distribution of obs is

```
w_star(k) = choose(m,k) * choose(N-m,k) / choose(N,m).
```

This follows by counting choices of the new left subset. It is a specialization of the classical Fisher--Yates contingency-table distribution; cite `diaconis2022doubleEnumeration`, `simper2024contingency`, and the ideal large-deck model of `nestoridi2019large`. The following is a proposed implementation/application of that established framework, not a novelty claim.

### Main exact ideal equality

```
TV(law(H ; D_K ; H)(d), UniformDeck) = TV(w, w_star).
```

Proof, with individual Lean milestones:

1. Fix d and k. In the original left and right piles, pre-reset H places a uniform random ordering. Taking fixed k position subsets gives independent uniform k-card subsets. Prove this once using uniform permutation restricted to a fixed block (reuse `PositionTupleLaw.tuple_uniform_law`, existing partition/gluing or uniform orbit law). The output membership is in distance-k shell, and every target membership in that shell corresponds to exactly one pair of outgoing sets. The conditional membership distribution is uniform on the shell. This is the *pre-cut* reset lemma, not the post-cut terminal-reset argument for independent uniform subsets.
2. Post-reset H gives uniform ordered deck in each resulting membership fiber. Each fiber has the same m!(N-m)! size; use `fiberLaw` and existing two-pile fiber counting. Composing these two uniform lifts makes the deck law exactly `fiberLaw obs k` (conditional uniform over the entire distance-k shell of ordered decks).
3. Define a law-valued operation by `FiniteKernel` application / mixture over w of these fixed-k rows. Show it is exactly `w` followed by the uniform fiber lift. The uniform target is `w_star` followed by the same lift, by `FiberDisintegration.marginal_comp_fiber_eq_uniform`.
4. Prove equality of TV by two data-processing inequalities, not enormous sums: lifting contracts TV; reading obs recovers w and w_star by `fiberLaw_recovers`, so projection contracts in the reverse direction. Reuse `kernel_apply_lipschitz` in the support setting and `tv_eq_tvFinsupp` if needed. Keep carrier type abstract and only specialize Fin 99 at the end.
5. Specialize w=w_star. The ideal row is exactly UniformDeck, for every deterministic start. This yields one ideal randomized cut, with no residual allocation error. For finite pre/post local operations F_pre,F_post with uniform row bounds delta_pre,delta_post against H, telescope via existing kernel perturbation inequalities. For arbitrary starts use convexity of TV, not a histogram of a mixture with no fixed reference labels.

```
TV(F_pre ; D_K ; F_post (d), U) <= min(1, TV(w,w_star)+delta_pre+delta_post).
```

Order notation in these notes is execution order. For Lean `Equiv.Perm` / convolution, check the actual direction of `act` before implementing. It is acceptable to use two different finite counts for each pile and each phase. Invert rank permutation to obtain stable-sort pullback; a forward physical GSR shuffle is the inverse law. TV to uniform is invariant under inversion but the action is not interchangeable in a schedule.

### Lower bound and optimal support restriction

For **any** membership-preserving pre/post local operations, even imperfect ones, the observed k is exactly the externally chosen K. Thus `TV(actual,U) >= TV(w,w_star)`. No amount of extra local riffles can remove that allocation error after just one cut with a prescribed distribution. A deterministic single cut k has ideal residual exactly `1-w_star(k)`; it does not mix the allocation. This lower bound uses projection and holds even for arbitrary finite pre/post local shuffles as long as they preserve piles, and no other cross-pile moves are allowed. The fixed-k three-exchange theorem is not contradicted.

If only sizes in a nonempty allowed set A may be sampled, the smallest possible residual among supported laws is

```
min_{supp(w) subset A} TV(w,w_star) = 1 - w_star(A).
```

The lower bound is the event outside A. Equality is attained by `w = w_star(. | A)` when w_star(A)>0; direct mass difference proof. When w_star(A)=0 all supported laws have TV 1. This is a useful mathematical target for optimizing easy-to-count blocks, limited external randomness, and overhead. It is not a claim that truncated weights are optimal under unequal sampling or counting costs. For fixed local shuffle counts and per-k costs, one can solve a finite linear program over w under an L1/TV constraint, with nonnegative weights and sum one; compare exact rational feasibility of a candidate. Expected cost, worst-case cost and time quantiles are different objectives.

For N=99,m=50, the mode k=25 has mass about 0.1583846612, so even the best deterministic single cut retains TV at least 0.8416153388. If random sizes 17..33 are allowed, their complement has probability about 0.0006012543. No fewer than 17 distinct sizes have enough Fisher--Yates mass to put the **allocation** error below 0.001; choosing the 17 largest masses is the max-weight support of that cardinality. That leaves only about 0.0003987457 for finite local errors at a strict 0.001 target. This is not necessarily a useful protocol or the cheapest support; it illustrates how to include allocation error and sampling effort in the search. Test exact full-support sampler and truncated sampler against the same model. Do not use floating-point probabilities to certify strict thresholds.

Proof acceptance: generic N,m; k=0/full exchange; normalized w and w_star; true literal position operations and correct order; ideal equality, finite upper bound and unavoidable lower bound; one N=99 example with exact weights; source attribution. No assuming the desired ideal row equality as a hypothesis. `experiments/attribution_model_checks.py` gives independent small examples, not a Lean proof.

## 3. Generalize the same insight to arbitrary pile counts

Let source capacities n_i and destination capacities m_j sum to N. A nonnegative integer transport table T has row sums n_i and column sums m_j. A fixed position bijection D_T redistributes exactly T_ij positions from source i to destination j. Such a bijection exists by partitioning each block into the corresponding sub-blocks and gluing local bijections. A physical realization need not be cheap or even allowed: feasibility of moves and handling costs are part of the search. It may require many count-and-transfer operations; do not price it as one simple cut.

Let H_source/H_destination be local uniform resets, and choose T from any law W independent of the deck. Label cards by their original pile. For a fixed initial deck, the output original-pile histogram equals T (up to transpose). The same uniform-fiber reasoning gives

```
TV(H_source ; D_T ; H_destination (d), UniformDeck) = TV(W, FY),
FY(T) = prod_i n_i! * prod_j m_j! / (N! * prod_ij T_ij!).
```

Proof: for each original pile i, partition its independently uniformly ordered cards into labeled destination blocks of sizes T_ij. Each allocation of this type has exactly prod_j T_ij! preimages under its local ordering. Multiplying these constants gives uniformity over allocations with table T. Final resets complete independent uniform order within destination piles. Every such ordered deck has equal mass, hence uniform on the corresponding histogram fiber. Then apply the generic lift TV equality. This is precisely double-coset uniformization, not a new contingency-table distribution. Cite `diaconis2022doubleEnumeration`, `simper2024contingency`, and `diaconis2023doubleChains` for the group and table structure.

For W=FY, the ideal output is exactly uniform. Sample FY by successively drawing row blocks from the remaining category totals (multivariate hypergeometric); the product telescopes to the displayed factorial mass. Use `HistogramCounts.histogram_stationary_mass`, `multiPile_card`, block gluing and uniform subset laws. Patefield AS159 is a sampling reference; no need to formalize its efficient implementation unless required. Use exact integer sampling or explicitly bound the TV error of an approximate sampler. An iid uniform table sampler would usually be incorrect. Different source/destination capacities require the correct position types; avoid saturating Nat subtraction; zero-capacity piles and N=0 can be separate trivial cases.

This extends the previous one-cut result to general redistribution and gives a principled RNG-assisted competitor. It also aligns C1/C2/C3: general histogram formula is useful both for fixed-pair schedules and evaluating the more general transport action. For a series of arbitrary legal fixed-pair subset exchanges (without external table draws), continue to use the previous original-pile histogram reduction and terminal-reset theorem. They are different action families, not interchangeable.

## 4. Sharper known riffle theory is now worth formalizing early

Use `bayer1992dovetail` for the inverse a-shuffle probability of a fixed permutation with d descents:

```
choose(a+n-1-d,n)/a^n.
```

For forward shuffle use inverse descents. Derive using weakly increasing labels with forced increases at descents and stars-and-bars; prove exact counts on finite types, not native-decide over permutations. Sum by Eulerian counts (use recurrence and check against small direct enumeration). For independent pile laws, exact product TV can likewise group by a tuple of descents. When summing TV across phases, it is safe to sum phase errors, but do not sum exact product TV as if it were the actual terminal protocol TV. `visualizations/shuffleviz/model.py` and `experiments/literature_model_checks.py` supply reference arithmetic. Classical probability and cutoff are not our new theorem. The engineering goal is a reusable verified finite computation. Compare collision vs exact TV on the same action family, epsilon and cost. The 43-riffle collision optimum is still a valid regression; the 32-riffle sharper bound does not contradict it.

## 5. Optimizer and experiment acceptance

- Inputs: N, feasible working sizes, operation library and costs, model, epsilon, external-randomness policy, search limits. Explicitly distinguish uniform subset swaps, deterministic contiguous transfers, random-size transfers, local forward GSR, and independent full random reorder. A digital exact permutation plus manual reordering is a competitor only if allowed, with labor/RNG cost included. It is not the same as a physical riffle; see `eberl2016fisherYates` as exact computer-shuffle precedent.
- Objective: expected time for randomized branches or a specified quantile/worst-case time. Use the same treatment of setup, squaring, counting, RNG and final recombination for all methods. Timing experiments remain the main empirical work. Interleave sizes across sessions, record cumulative practice and uncertainty. Do not force a new human-shuffle dataset.
- Lower/upper bounds: use exact ideal allocation TV when available; distinguish feasibility by a sufficient certificate vs necessity by projection/support. For bounded search, exact rational comparisons and exhaustive coverage or justified pruning. Report "minimum certified cost within family F", not global actual optimum, unless lower and upper coincide for the entire stated family. A schedule with smaller upper bound need not have lower actual TV.
- Robustness: finite biased-label model from `fulman1998biased`, existing cut models and `jonasson2015clumpy` for scenario analysis. Do not extrapolate asymptotic clumpy/dealer mixing to precise 99-card TV. If no useful finite bound exists, report unknown/candidate simulation. Only collect personal shuffle-quality data if it could change the practical decision. No need to reinvent the empirical model as a precondition.
- Complete both first-release and full-library checks: Lean build on canonical exports, independent exact Python tests, documented assumptions and reference attribution. Keep prior M1--M8 / C0--C8 acceptance criteria in history; record latest status and superseding derivation. The whole repository is not finished just because a single cost bound passes.

## 6. Suggested instruction for the active agent

Read this roadmap amendment and the attribution crosswalk, then reconcile with current HEAD. Keep the overarching finite-deck campaign. Promote operational cost, deterministic and randomized-size physical transfers, and exact fair-GSR probabilities ahead of optional spectral/dealing extensions. Implement the exact one-cut TV identity (and lower bound), not just the zero-error random-size corollary. Reuse the classical Fisher--Yates/contingency-table machinery and reversible quotient APIs rather than re-deriving their special cases. Cite established results in module headers and theorem manifest. Finish the remaining general gates afterward, and provide actual bounded timing-cost comparisons. Do not overwrite prior reviews or assume the novelty of rediscovered mathematics. Do not increase recursion limits to force enormous permutation enumeration.
