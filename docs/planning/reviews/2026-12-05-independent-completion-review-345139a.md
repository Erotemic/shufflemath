# Independent completion review at 345139a5e7da

The canonical 187-riffle deterministic-cut certificate is accepted on source review and reported VM verification. Preserve it. The original six operator acceptance files are byte-identical to the operator's original archive, and the 11 original Python tests pass independently. Lean/Lake was unavailable to the independent reviewer; compilation and axioms are supported by the agent's recorded build and consumer output, not independently rerun here.

Repository completion is NOT accepted. This is an additive acceptance refinement, not a new milestone. The original repository-wide contract and semantic acceptance standard remain binding. Keep both sets of operator tests unchanged. Restore the original operator-owned standard from the trusted archive; record progress in the living ledger, not in the acceptance specification. The agent changed a paragraph in the standard in the latest revision (status prose, not a change to the consumer). Do not confuse that with operator authorization.

## Reproducible regressions

Run from the repository root:

```bash
python3 dev/operator_acceptance_20261205/check_remaining.py
```

At 345139a, seven tests run, six fail and one errors. See baseline.log. The existing original gate still passes its Python component. Tests contain positive controls, independent literal card enumeration, and a full-search control for the CLI. All seven must pass, in addition to the original gate.

### Spectral lower bound (G9)

For N=5,m=r=1,k=1 the macrostate is x=0 or 1, with stationary masses (4/5,1/5) and transition rows (3/4,1/4), (1,0). The first eigenvalue is -1/4. The maximum TV from stationarity after one exchange is 1/5, but worst_case_lower_bound returns 1/4. This is a false lower bound, not open research.

Let f=x-mr/N, lambda=1-Nk/(m(N-m)), a=max(0,m+r-N), b=min(m,r). For a<b, use the expectation inequality |E_mu f-E_pi f| <= (b-a)TV(mu,pi). Therefore from start x:

```
TV(K^t(x,.), pi) >= |lambda|^t * |x-mr/N|/(b-a).
```

The worst-start lower bound maximizes the numerator over x=a,b. For a=b the macrostate is trivial and the bound is 0. For original-owner colors r=m, start x=m is a legal endpoint; use this formula or the endpoint maximum for the worst-start API. Check the admissible k range (both piles). Do not claim that the first eigenmode controls the upper bound or that zero lambda implies one-step mixing. Derive the finite lower-bound theorem from the existing first-mode identity using finite expectation and TV. The exact higher-mode diagnostics can use finite matrices; do not require a new sharp asymptotic theorem. Correct stale claims in the ledger and research-questions-g9.md, including its first-mode-rate convergence claim.

### Robust mixtures (R3)

For (N,m,k,r,s)=(6,3,1,10,10) with one independent size-1 subset exchange and terminal local riffles, the allocation law has support 9 of 20 allocations. Its TV from uniform allocation is 11/20, a lower bound on full-deck TV. Currently the mixture evaluator silently omits unsupported positive-mass branches and reports expected_tv=0. Return an explicit unknown or a valid upper bound including every branch (worst-case 1 for an unevaluated branch). Never conflate the prior-weighted average of conditional TV bounds with exact TV of a mixture; distinct N values do not even have the same deck space. Require normalized nonnegative priors, validated parameter domains and coherent units. Include explicit model/initial-law semantics.

The original one-exchange family need not remain unsupported: for independent uniform subset exchange from a deterministic start, q=1-choose(m,k)*choose(N-m,k)/choose(N,m). Add a terminal collision or exact product-TV bound, clamped at one. For a deterministic position exchange without a preceding ideal reset, the allocation remains a point mass instead; distinguish this model. Extend the real robust model interface to composed physical protocols, positive nontrivial certificate examples and selected operational Lean guarantees required by the contract. Rejecting all positive exchanges is safe but not a completed robust optimizer. For a minorization route, if a finite uniform-stationary kernel K has K^b >= eta*U rowwise, and each independent step has a K component of weight >= alpha, then the b-step kernel has minorization alpha^b*eta*U. A common uniform-stationary residual gives TV <= (1-alpha^b*eta)^t after t blocks. State hypotheses, handle zero minorization, and use the existing perturbation/finite-kernel machinery. Actual model parameters must instantiate the theorem, not be a presumed mixing bound.

### Correlated models and histogram laws

The empty Markov word has mass one, not an IndexError. Finish the normalized fixed-cut source-word law with forced exhaustion and explicit untouched-tail semantics in companion C. Distinguish the pushforward of an IID reference word law from a uniform ordered deck law; data processing only bounds the discrepancy to that reference. The current clumped_sources deck_composition_map is a deterministic rearrangement of binary words, not a complete physical shuffle kernel. Do not claim all of R3 from this toy check.

histogram_protocol.propagate must validate the initial probability law even for zero steps. Reject nonnormalized and inconsistent-margin laws; accept normalized distinct tables with common margins. Keep the exact existing evaluator, which passes the previous named-card tests.

### Recommendation workflow (R4/R5)

JSON reports incomplete_search correctly, but the text formatter still says no candidate in the declared domain satisfies the target after evaluating one candidate. The full search in the new fixture has 127 candidates and finds seq=[1,1,1,1], r=s=10, bound approximately 0.0070557846944. Thus the text claim is concretely false. Render all statuses faithfully in both formats, and distinguish a best-found candidate from an optimum for incomplete searches. Verify the actual public interface, not just a helper.

Complete the original optional quality-data path (validated words/runs/tails, missingness, parameter estimates or supplied intervals, robust recommendation). Actual observations are external; the interface and analysis are not. Support declared operation classes and size-specific cost and timing constraints; do not silently substitute cut_resplit timings for independently sampled subset exchange timings or use missing observations as zero cost. Compare physically different operation classes using the correct certificate and cost.

## The remaining Lean integration (do not reopen completed proofs)

### R1 generic ideal list: the alleged deeper identity is already algebraically implied

Use the actual generic fixedPositionSwap_afterReset_obs_square in FiberTransposition.lean (and fixedCut_afterReset_obs_square in DeterministicCutCertificate.lean for contiguous cuts). Let O be deterministic obsAlloc, U be fiberLaw, H=O;U, D the position swap, Q the fixedPairKernel. Already proved H;D;O=O;Q. FiberDisintegration.fiberLaw_recovers gives U;O=I. Compose on the left with U and simplify associativity and identities to get U;D;O=Q. Compose on the right with U to get U;D;H=Q;U. No new counting, C2 orbit theorem or HandSecrecy transport is needed. Induct over a list of legal fixed position picks (including heterogeneous sizes/pairs): H;D1;H;...;Dq;H = O;Q1;...;Qq;U. Base q=0 is H=O;U; use the previous equality for each cons. Export the public arbitrary-list identity and physical finite comparison using the existing telescope. The 99-card theorem is already accepted. This generic theorem is part of the original semantic-acceptance section 2 and is not open-ended research.

### C7: connect the actual arithmetic to the actual protocol

MixedOptimizer.lean now correctly checks mixedCertifiedBudget and domain membership. Its own header says arbitrary-config generalization is deliberately not here. MixedChain.lean defines a noncomputable semantic chain; MixedOptimizer defines a separate explicit rational chain. The source currently does not have a theorem relating reducedChainTV or mixedCertifiedBudget to TV of the physical list for a general legal candidate. The original consumer checks one accepted scalar and one rejected scalar, not this correspondence.

Required public semantic target: for any legal finite candidate c and deterministic start d, define the literal costed action list A(c) (fixed-pair uniformly selected physical subset exchanges followed by the actual local binary riffle list), using the same capacities, exchange sizes/pairs, and counts as the executable candidate. Prove protocolCost(A(c))=cost(c) and TV(apply(pointMass d,kernelOfCosted(A(c))),uniformDeck)<=B(c). B is the actual executable bound used by feasibility. Derive the selected-candidate corollary from this theorem and the selection fold spec. Do not substitute a theorem whose premise is the target physical TV or that only states the arithmetic is small.

Proof route:

1. Reuse g4MacroIntertwining for each legal exchange size and compose the mixed-k observation/fiber identities by induction. Start from original-owner colors; the initial diagonal histogram has a singleton allocation fiber. For arbitrary pile pairs use fixedPairHistKernel_uniform_fiber_lift, histStationary_uniform_fiber_lift and fixedPairQuotientMass_eq_guardedNumeratorSum. All of these exist. The resulting histogram law remains uniformly lifted to allocations. Use TV isometry.
2. Relate the explicit finite vector/table transition to the semantic kernel row: guard admissible indices, use numerator/denominator mass theorem, sum over unique states. For mixed lists use mass_law_cons and induction (or a left-fold append lemma). Prove executable reduced TV equals the semantic allocation residual, not just matching a few numerical examples. For general configurations expose executable histogram propagation with corresponding mass and normalization theorems. The Python implementation is an independent exact evaluator, not a proof by itself.
3. Use the already established heterogeneous physical observation square and physicalPrefix_tv_le_telescopeBound_add_marginal to bound actual terminal TV. The generic collision budget is sufficient. For the Commander mixedCertifiedBudget using exact terminal product TV, use the existing exact physical product-TV discrepancy and lift bridge; keep the actual production budget connected. Do not replace the more precise budget by an unrelated larger bound and continue to claim the original predicate is verified.
4. Build costed operation lists from the same candidate fields and prove costs. Instantiate the generic finite selection and Pareto theorems with the actual bound and declared costs; enforce complete enumeration for minimum claims. Add a non-Commander arbitrary-pile optimizer case (not just a histogram-row test) and a mixed-size candidate distinct from [25,25,25].

These are implementation/proof obligations already in the final contract, not a new research program. Keep the canonical theorem gate and both sets of operator tests immutable. Do not declare completion when these new regressions merely turn green: inspect all contract clauses and supply exact public consumer statements and semantic evidence. Final acceptance belongs to the operator, after independent review of the entire candidate revision.
