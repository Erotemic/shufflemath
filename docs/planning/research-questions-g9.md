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
* **Finite exact mean-zero spectral radius + pins (guide §2.3 / WO2b).**
  `Shufflemath/FiniteDeck/BLRadius.lean` pins `blSpectralRadius p`, the exact
  rational finite maximum of `|blEigenvalue N m k j|` over the nonconstant modes
  `j = 1..blModeDegree p` (a closed `Rat` fold, empty maximum `0`), with
  `blSpectralRadius_attained` (a maximizing mode exists), the per-mode Jensen
  bounds `blEigenvalue_abs_le_one` / `blEigenvalue_abs_le_spectralRadius`
  (`|lambda_j| <= 1`, no sup-norm maximum needed), and two oracle-cross-checked
  pins: `blSpectralRadius_eight_pin` (`N=8, m=r=4, k=2`: ladder
  `1, 0, -1/6, 0, 1/6`, `rho = 1/6`) and `blSpectralRadius_commander_pin`
  (`N=99, m=r=50, k=25`: `rho = 1/98`).  No `native_decide`; standard axioms
  only (cross-checked against `dev/tauceti-integration/check_spectrum.py`).
* **First-mode dominance is REFUTED (compiled counterexample).**  The
  `N=8, m=r=4, k=2` pin has `rho = 1/6` attained at `j = 4` while
  `lambda_1 = 0`, so `max_{j >= 1} |lambda_j| != |lambda_1|` in general — the
  G9.6.1 "prove or refute" question is answered: **refuted**.  (Commander
  `N=99` attains `rho = 1/98` at `j = 1, 2`, where first-mode dominance happens
  to hold; it is not a theorem, and the 8-card config is a counterexample.)
* **Spectral TV bounds + mixing time (guide §1, `BLTVBounds.lean`).**  Worst-case
  TV lower bound `blProjectedMode_worst_tv_ge` (a start exists with
  `TV(run K t, stationary) >= blSpectralRadius p ^ t / 2`), point-start upper
  bound `blProjectedMode_tv_sq_le` (`4 * TV^2 <= rho^{2t} * (1/pi(x) - 1)`), and
  mixing time `bl_tv_mixing` (if `rho < 1`, then `∃ T, ∀ t >= T`, every start has
  `TV < eps`).  These are compiled worst-case / point-start TV envelopes driven by
  the spectral radius — not a coupling-tight constant (G9.6.2 stays open).

## Open-ended (genuine research questions, not placeholders)

* **Symbolic identification of the maximizing mode** (G9.6.1 residue, narrowed).
  The finite exact spectral radius is now established (`blSpectralRadius`, with
  the eight-card and Commander pins — see Established above), and first-mode
  dominance is REFUTED by the compiled 8-card counterexample, so there is no
  single dominant ladder mode to characterize and no monotonicity theorem to
  prove.  What remains genuinely open: a *symbolic* description of which mode
  `argmax_{1 <= j <= d} |lambda_j|` attains `blSpectralRadius` as a function of
  the pile config `(N, m, r, k)`.  The fold computes the radius exactly for any
  concrete config, but locates no maximizing index in general — the pins locate
  it only case-by-case (`j = 4` for N=8; `j = 1, 2` for Commander N=99).
* **Full coupling-tight convergence constant** (G9.6.2). The coupling comparison
  (`experiments/spectral_higher_mode.py`, synchronous coupling) shows geometric decay
  of the marginal TV in the displayed configuration, but the decay is NOT claimed to
  be controlled by the first eigenmode: the first eigenmode does not control the upper
  bound, and λ₁ = 0 (even splits) does not imply one-step mixing. The tight coupling
  constant (the uniform bound over all pairs of start states and all t) is OPEN.
* **Per-start tight mixing-time profile** (G9.6.3, narrowed).  The worst-case
  mixing time is now bounded from both sides in compiled Lean: `bl_tv_mixing`
  gives the upper bound (if `rho < 1`, after `T` exchanges *every* start has
  `TV < eps`), and `blProjectedMode_worst_tv_ge` gives the lower bound (some
  start persists at `TV >= rho^t / 2`).  What remains open is the *per-start* /
  tight mixing-time profile — the exact number of exchanges for a given start
  beyond the worst-case `rho^t / 2` envelope.  `dev/inkling-hints/2026-11-28-literature/`
  has partial results for the broader program.

## What is NOT claimed here

* Nothing here claims a *symbolic* maximizing-mode characterization, a per-start
  tight mixing-time profile, or a coupling-tight constant.  The finite exact
  spectral radius (`blSpectralRadius`), its oracle-cross-checked eight-card and
  Commander pins, the REFUTATION of first-mode dominance (the compiled 8-card
  counterexample), the worst-case / point-start TV bounds, the mixing-time upper
  bound, and the higher-mode eigenfunctions with their exact closed-form
  eigenvalues ARE all established (compiled — see the Established section).
* Nothing here asserts the Bernoulli–Laplace general formula is a claim about the
  largest nontrivial eigenvalue — the Lean source and findings.md say this explicitly.
* The numerical eigenvalue estimates in `experiments/spectral_higher_mode.py` are
  numerical displays only; the exact statements are the rationals pinned in the
  Lean modules and the exact-rational companions.
