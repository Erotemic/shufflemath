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

## Open-ended (genuine research questions, not placeholders)

* **Higher-mode identification** (G9.6.1). The second and later eigenmodes of the
  exchange kernel are NOT identified — the repo only proves the first-mode identity
  and explicitly states it is *not* a claim about the largest nontrivial eigenvalue.
  The exact finite transition matrix is computable in stdlib exact arithmetic
  (`experiments/spectral_higher_mode.py`), but the spectral gap — the gap between the
  first nontrivial eigenvalue and the stationary mode — is not pinned by any compiled
  theorem today. **Research question:** characterize the second eigenvalue of the
  general exchange kernel for arbitrary pile configs.
* **Full coupling-tight convergence constant** (G9.6.2). The coupling comparison
  (`experiments/spectral_higher_mode.py`, synchronous coupling) shows the TV between
  two chains starting from different macrostates converging geometrically at the rate
  of the first-mode factor, but the tight coupling constant (the uniform bound over
  all pairs of start states and all t) is OPEN.
* **Mixing-time lower bounds** (G9.6.3). Lower bounds on the mixing time / the
  number of exchanges needed to bring the macrostate TV below a target — at most
  first-mode contraction — are **not** established. `dev/inkling-hints/2026-11-28-literature/`
  has partial results; the full spectral-lower-bound program remains open.

## What is NOT claimed here

* Nothing here claims a higher-mode exact closed form, a full spectral gap theorem,
  or a mixing-time bound. These are open research items.
* Nothing here asserts the Bernoulli–Laplace general formula is a claim about the
  largest nontrivial eigenvalue — the Lean source and findings.md say this explicitly.
* The numerical eigenvalue estimates in `experiments/spectral_higher_mode.py` are
  numerical displays only; the exact statements are the rationals pinned in the
  Lean modules and the exact-rational companions.
