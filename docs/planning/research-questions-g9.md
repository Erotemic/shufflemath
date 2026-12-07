# Task 6.3 — G9 spectral / first-mode / lower-bound diagnostics: what is established vs. what is open

**Task 6.3 (G9)** closes the "state genuinely open-ended items as research questions,
not placeholders" obligation of the acceptance ledger. This document is the
authoritative attribution of what is established mathematics and what remains a
research question.

## Established (compiled in Lean, certified)

* **First-mode identity.** `Shufflemath/BernoulliLaplaceFirstMode.lean` proves, for
  the general unequal two-urn exchange kernel with admissible parameters `(N, m, r, k)`,
  that the centered macrostate `f(x) = x - μ` (stationary mean `μ = m·r/N`) is an
  eigenfunction:
  `applyFn (blExchangeKernel p) f = blFirstModeFactor • f`, where
  `blFirstModeFactor = 1 - N·k/(m·(N-m))`. The companion `BernoulliLaplaceCommanderBridge.lean`
  verifies the Commander specialization (`N=99, m=50`):
  `k=25 ↦ -1/98`, `k=24 ↦ 37/1225`, `k=26 ↦ -62/1225`, and the minimization
  theorem `commander_exchange25_minimizes_first_mode` (k=25 minimizes the
  absolute value over exchanges 1..49).
* **Row stochasticity** of the finite exchange matrix (`blRowStochastic`) and the
  **non-vacuousness of the eigenfunction** (`blFirstModeFunc_nonzero`) — the
  first-mode factor is a genuine eigenvalue, not a vacuous identity.
* **First-mode lower bounds** (this repository, Task 6.1, exact-rational companion):
  the closed-form first-mode factor — derived independently in
  `experiments/spectral_first_mode.py` — for arbitrary pile configs. Exact minimum over
  `k ∈ [1, min(m, N-m)]`: `N=99,m=50` → k=25, |λ₁| = 1/98; even splits (`N=100,m=50`,
  `N=64,m=32`, `N=12,m=6`) → k=N/4 with λ₁ = 0 exactly; `N=50,m=25` → k=12, |λ₁| = 1/25.
  The worst-start TV lower bound (`worst_case_lower_bound`, corrected 2026-12-05 after
  the independent review found the previous `|λ₁|^t` version to be a FALSE bound, e.g.
  1/4 instead of 1/5 at N=5,m=r=1,k=1) uses the endpoint-maximum formula
  `|λ₁|^t · max(|a - mr/N|, |b - mr/N|) / (b - a)` with `a = max(0, m+r-N)`,
  `b = min(m, r)`, derived from the first-mode identity plus the expectation
  inequality `|E_mu f - E_pi f| ≤ (b-a)·TV(mu,pi)`; it is a genuine lower bound
  (verified against literal named-card enumeration for N=5,m=1,k=1), the admissible
  `k` range of both piles is enforced, and `a = b` gives bound 0. This is a lower
  bound only: the first eigenmode does not control the upper bound, and λ₁ = 0 does
  not imply one-step mixing. The finite lower-bound theorem derived from the
  first-mode identity in Lean remains a follow-up obligation.
* **Higher-mode identification (G9.6.1) — RESOLVED 2026-12-06.** The microscopic
  eigenfunction identity is proved in `Shufflemath/FiniteDeck/SignedPairEigenfunction.lean`
  (`applyFn_signedMode_eq_blEigenvalue_mul`): for every admissible exchange `p`
  and every mode index `j ≤ r` with `r + j ≤ N`, the signed-pair mode `F_j`
  satisfies `applyFn (subsetExchangeMembershipKernel p) F_j S = blEigenvalue N m k j * F_j S`
  at every membership `S`.  The eigenvalue ladder `blEigenvalue N m k j`
  (`Shufflemath/BernoulliLaplaceSpectrum.lean`) is pinned for the Commander
  specialization (`N = 99, m = 50, k = 25`; modes `1..4 = -1/98, -1/98, 36/112847,
  36/112847`, evaluated through `Nat.choose_eq_factorial_div_factorial` + the
  `norm_num` factorial plugin — no `native_decide`, standard axioms only) and
  matches the independent oracle `dev/tauceti-integration/check_spectrum.py
  --production` (nonconstant spectral radius `1/98`, absolute gap `97/98`).
  Iterated exchange contracts by eigenvalue powers (`applyFn_iter_signedMode`:
  `(applyFn P)^t F_j S = blEigenvalue N m k j ^ t * F_j S`), and since `F_j` is
  built from the selected-pair structure only — independent of the exchange size
  `k` — the same modes diagonalise the fixed two-pile exchange family
  simultaneously.  The proof route: Case 1 unsplit-pair cancellation; Case 2
  `ReachSet` restriction, sign factorization `F_j T = F_j S * (-1)^{flipCount}`,
  flip-count fiberwise regrouping, the triple bijection
  `card_filter_reachSet_flipCount_eq` for `a ≤ k`, and `flipCount_le_k` for the
  empty fibres above `k`.

## Open-ended (genuine research questions, not placeholders)

* **Exact spectral gap / ladder dominance** (G9.6.1 residue).  The eigenfunctions
  and eigenvalues are now identified (see the resolved higher-mode entry above),
  but the *spectral gap* — `1 - max_{j ≥ 1} |blEigenvalue N m k j|` — is not pinned
  by a compiled theorem: that requires showing which ladder mode dominates for
  arbitrary pile configs.  The Commander ladder pins modes `1..4` and the oracle
  reports the gap `97/98`, but a general dominance/monotonicity theorem for
  `max_{j ≥ 1} |blEigenvalue N m k j|` is not compiled.  **Research question:**
  characterize the largest nontrivial eigenvalue of the general exchange kernel
  for arbitrary pile configs (prove or refute `max_{j ≥ 1} |λ_j| = |λ_1|`).
* **Full coupling-tight convergence constant** (G9.6.2). The coupling comparison
  (`experiments/spectral_higher_mode.py`, synchronous coupling) shows geometric decay
  of the marginal TV in the displayed configuration, but the decay is NOT claimed to
  be controlled by the first eigenmode: the first eigenmode does not control the upper
  bound, and λ₁ = 0 (even splits) does not imply one-step mixing. The tight coupling
  constant (the uniform bound over all pairs of start states and all t) is OPEN.
* **Mixing-time lower bounds** (G9.6.3). Lower bounds on the mixing time / the
  number of exchanges needed to bring the macrostate TV below a target — at most
  first-mode contraction — are **not** established. `dev/inkling-hints/2026-11-28-literature/`
  has partial results; the full spectral-lower-bound program remains open.

## What is NOT claimed here

* Nothing here claims a full spectral gap theorem (dominance of a single ladder
  mode over `max_{j ≥ 1} |λ_j|`), a mixing-time bound, or a coupling-tight
  constant.  The higher-mode eigenfunctions and their exact closed-form
  eigenvalues ARE established (the resolved G9.6.1 entry above); the gap /
  dominance question is the remaining residue.
* Nothing here asserts the Bernoulli–Laplace general formula is a claim about the
  largest nontrivial eigenvalue — the Lean source and findings.md say this explicitly.
* The numerical eigenvalue estimates in `experiments/spectral_higher_mode.py` are
  numerical displays only; the exact statements are the rationals pinned in the
  Lean modules and the exact-rational companions.
