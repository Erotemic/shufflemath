# Integrate Tau Ceti into Shufflemath

Operator direction, 2026-12-05. The model is being switched from Inkling to Qwen.
This is a dependency/reuse and proof-strategy supplement to the existing **whole
repository completion** contract, not a new stopping condition. Retain the
original operator acceptance suites, the independent December 5 audit, the
existing exact rational semantics, and the already accepted physical shuffle
certificates. Do not reopen the 187-riffle proof or substitute this integration
for the remaining optimizer, robustness, measurement, and UI work.

## 1. Why this dependency is useful

The source at Shufflemath `345139a5e7da` has `Dist α :=
Convexity.StdSimplex Rat α` and `FiniteKernel α β := α → Dist β`. It already has
exact finite kernels, composition, TV, reversible quotient theory, the BL
(Bernoulli–Laplace) hypergeometric stationary law, and its first eigenmode.
In particular, read `Shufflemath/Finite.lean`, `TotalVariation.lean`,
`Markov.lean`, `BernoulliLaplaceGeneral.lean`, `BernoulliLaplaceFiber.lean`,
`BernoulliLaplaceFirstMode.lean`, and `FiniteDeck/MixedChain.lean`. Do not
replace or duplicate these definitions. Add a small interoperability layer.

Tau Ceti's inspected revision is
[`6a08df592dbe16c29dca320a9e3ee2425e573d66`](https://github.com/TauCetiProject/TauCeti/tree/6a08df592dbe16c29dca320a9e3ee2425e573d66).
Actual source files, not just roadmap items, include:

| Module under `TauCeti/` | Confirmed source declarations / use |
|---|---|
| [Probability/Kernel/PMF.lean](https://github.com/TauCetiProject/TauCeti/blob/6a08df592dbe16c29dca320a9e3ee2425e573d66/TauCeti/Probability/Kernel/PMF.lean) | `Kernel.ofPMF`, `ofPMF_apply_singleton`, `ofPMF_comp_ofPMF`, `PMF.toMeasure_bind` |
| [Probability/Kernel/Invariance.lean](https://github.com/TauCetiProject/TauCeti/blob/6a08df592dbe16c29dca320a9e3ee2425e573d66/TauCeti/Probability/Kernel/Invariance.lean) | `invariant_ofPMF_toMeasure_iff`, `isReversible_ofPMF_toMeasure_iff` |
| [Probability/Kernel/Matrix/Transition.lean](https://github.com/TauCetiProject/TauCeti/blob/6a08df592dbe16c29dca320a9e3ee2425e573d66/TauCeti/Probability/Kernel/Matrix/Transition.lean) | `transitionMatrix_apply`, `transitionMatrix_comp`, `transitionMatrix_pow`, `isReversible_iff_measureReal_mul_transitionMatrix` |
| [Probability/Kernel/Matrix/Spectral.lean](https://github.com/TauCetiProject/TauCeti/blob/6a08df592dbe16c29dca320a9e3ee2425e573d66/TauCeti/Probability/Kernel/Matrix/Spectral.lean) | `symmetrizedTransitionMatrix`, `IsReversible.isSymm_symmetrizedTransitionMatrix`, `exists_orthonormal_eigenbasis` (includes expansion for powers) |
| [Probability/MarkovChain/AbsoluteSpectralGap.lean](https://github.com/TauCetiProject/TauCeti/blob/6a08df592dbe16c29dca320a9e3ee2425e573d66/TauCeti/Probability/MarkovChain/AbsoluteSpectralGap.lean) | `absSpectralGap`, `norm_le_one_sub_absSpectralGap`, `absSpectralGap_pos_iff` |
| [Probability/MarkovChain/DirichletForm.lean](https://github.com/TauCetiProject/TauCeti/blob/6a08df592dbe16c29dca320a9e3ee2425e573d66/TauCeti/Probability/MarkovChain/DirichletForm.lean) | `spectralGap_mul_variance_le_dirichletForm`, comparison theorem |
| [Probability/MarkovChain/Mixing.lean](https://github.com/TauCetiProject/TauCeti/blob/6a08df592dbe16c29dca320a9e3ee2425e573d66/TauCeti/Probability/MarkovChain/Mixing.lean) | `tvToStationary`, `tvBetweenStarts`, `mixingTime_le_iff`, `dobrushinCoeff_comp_le` |
| [Probability/MarkovChain/PathCoupling.lean](https://github.com/TauCetiProject/TauCeti/blob/6a08df592dbe16c29dca320a9e3ee2425e573d66/TauCeti/Probability/MarkovChain/PathCoupling.lean) | Wasserstein and path-coupling bounds, useful for further multi-pile mixing |
| [MeasureTheory/Measure/TotalVariation/Countable.lean](https://github.com/TauCetiProject/TauCeti/blob/6a08df592dbe16c29dca320a9e3ee2425e573d66/TauCeti/MeasureTheory/Measure/TotalVariation/Countable.lean) | `tvDist_eq_tsum_abs_singleton` (**Mathlib normalization is twice ours**) |
| [Analysis/InnerProductSpace/CourantFischer.lean](https://github.com/TauCetiProject/TauCeti/blob/6a08df592dbe16c29dca320a9e3ee2425e573d66/TauCeti/Analysis/InnerProductSpace/CourantFischer.lean) | `LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm` (Weyl) |
| [Analysis/InnerProductSpace/YuWangSamworth/SinTheta.lean](https://github.com/TauCetiProject/TauCeti/blob/6a08df592dbe16c29dca320a9e3ee2425e573d66/TauCeti/Analysis/InnerProductSpace/YuWangSamworth/SinTheta.lean) | `LinearMap.IsSymmetric.sinThetaFrobenius_orderedEigenframe_le` (our contributed finite-dimensional Davis–Kahan variant) |

`Kernel` denotes `ProbabilityTheory.Kernel` in the upstream modules. Verify
signatures and namespaces using the compiled probe / Lean LSP, not guesses.
Association-scheme infrastructure exists, but an already-compiled explicit
Johnson/Hahn eigenvalue theorem is **not** established by this review. Search
for it before implementing the elementary route below. Do not infer a proof
from the TauCetiRoadmap alone.

## 2. Pin and actually integrate the dependency

The inspected Shufflemath snapshot uses Lean `v4.34.0` and Mathlib
`5ed2965256430c3649e86755f9576b54eca72435` (see `lakefile.lean` and
`lake-manifest.json`). Tau Ceti at the reviewed pin uses Lean `v4.37.0-rc1`
and Mathlib `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`. A Lake workspace
cannot safely load incompatible Mathlib/Lean versions. Do **not** add an
unpinned `main` dependency to the existing configuration. The version facts
come from the two repositories' checked-in toolchain and manifest files;
recheck on the actual checkout before acting.

The operator authorizes the dependency and necessary controlled toolchain
migration. Prefer an exact compatible historical pin containing the needed
APIs. If not available, use the reviewed upstream pin (or another tested
specific pin) and migrate the entire Shufflemath workspace coherently. Do not
stall the whole goal if the compatibility search fails. Keep other independent
obligations moving, but do not call this task complete without actual integration.

Run from Shufflemath root:

```bash
TC="$HOME/code/TauCeti"
if [ ! -d "$TC/.git" ]; then
    git clone --filter=blob:none --no-checkout \
        https://github.com/TauCetiProject/TauCeti.git "$TC"
fi
# If using an existing clone, ensure the exact reviewed commit and history exist.
git -C "$TC" fetch origin 6a08df592dbe16c29dca320a9e3ee2425e573d66
SCRATCH=$(mktemp -d "${TMPDIR:-/tmp}/shufflemath-tauceti.XXXXXX")
# Bounded history search; inspect interval endpoints, not just the pin-change commit.
python3 dev/tauceti-integration/prepare_probe.py prepare \
    --upstream "$TC" --root "$PWD" --find-exact \
    --output "$SCRATCH/exact"
```

If it reports no compatible candidate in the scanned history, use:

```bash
python3 dev/tauceti-integration/prepare_probe.py prepare \
    --upstream "$TC" --root "$PWD" --output "$SCRATCH/reviewed"
```

Choose the generated probe directory (exact if viable, otherwise reviewed).
Its `dependency-plan.json` records the exact pins and whether the toolchain
and Mathlib match the production root. Its `lakefile.lean` is a complete
minimal project and its `Smoke.lean` imports selected Tau Ceti modules and
checks actual names. The history/source screen is NOT a compiler test.

```bash
ROOT="$PWD"
PROBE="$SCRATCH/exact"    # use "$SCRATCH/reviewed" when appropriate
cd "$PROBE"
elan toolchain install "$(cat lean-toolchain)"
lake update
python3 "$ROOT/dev/tauceti-integration/prepare_probe.py" verify-manifest --probe "$PROBE"
# Optional Mathlib cache, if supported at the pinned revision:
# lake exe cache get
lake build Smoke
lake env lean Smoke.lean
cd "$ROOT"
```

Review the resolved manifest and all printed axiom sets. Resolve any missing
exports or incompatible pins explicitly. The helper refuses mismatched
transitive pins; investigate the mismatch rather than suppress the check.
Prefer building only the imported dependency closure over all of Tau Ceti.
The upstream `TauCeti.lean` root is intentionally empty; import modules
explicitly. The operator has not compiled this probe in their environment.

### Controlled production migration

1. Record HEAD, dirty status, toolchain, manifest, and the result of the existing
   gates. Preserve the independent acceptance fixtures byte-for-byte. Known
   outstanding Python failures are a baseline, not an excuse to ignore new ones.
2. Use a temporary detached worktree of the clean current commit for the
   toolchain migration if the pins differ. This is an isolated experiment, not
   a second development trunk. Do not alter global Elan defaults or existing
   project caches to work around incompatible `.olean` files.
3. In that worktree, update `lean-toolchain` and the existing Mathlib require
   to the exact values from `dependency-plan.json`; add the `require TauCeti`
   block from the generated Lake file. Preserve the package and default target
   `lean_lib Shufflemath`, other dependencies and Lake settings. Run `lake
   update`, inspect/pin the manifest (one coherent Mathlib and Lean version),
   and run the import probe from the worktree with `lake env lean`.
4. Build the existing canonical library before adding new math. Repair genuine
   Mathlib API migrations, never weaken theorem statements to make the build
   green. Compare the old and new gate results; require no new regressions.
   Run original `dev/operator_acceptance/run.sh`, `dev/verify_next_phase.sh`
   and `--pair` as documented, plus the newer independent December 5 gate if
   installed. Do not modify consumers to accommodate the migration.
5. Transfer the tested minimal dependency/API migration to main, verify
   again, and commit `lean-toolchain`, `lakefile.lean`, `lake-manifest.json`,
   and necessary production/API fixes together. Use the actual session model
   in commit attribution. Do not commit caches, local paths or generated
   dependency trees. If a full upgrade is disproportionately expensive, try
   another compatible pin with the critical modules and document the exact
   obstacle; continue independent work while resolving it. Do not silently
   fall back to a prose-only dependency claim.

## 3. Minimal adapter: preserve the existing exact representation

Suggested new leaf module: `Shufflemath/TauCetiBridge.lean` (use a subdirectory
if this becomes several modules). The exact rational kernel remains the
single production source of truth. A noncomputable analytical interpretation
is enough. No runtime floats, second independent transition evaluator, or
conversion of the existing optimizer to measure-theoretic objects is needed.
Use discrete measurable spaces on the finite types; avoid introducing global
conflicting `MeasurableSpace` instances. Restrict to finite types with
measurable singletons. Empty types/one-state kernels must retain their actual
semantics.

Construct `toPMF (mu : Dist α) : PMF α` from `ENNReal.ofReal (mu.mass x : ℝ)`
using the available Mathlib finite-PMF constructor (inspect `PMF.ofFintype`
with `#check`; exact constructor API may change). Use `Dist.mass_nonneg` and
`Dist.sum_mass` for the proof of normalization; don't add an assumption that
the PMF is normalized. Define `toMeasure mu := (toPMF mu).toMeasure` and
`toKernel K := ProbabilityTheory.Kernel.ofPMF (fun x => toPMF (K x))`.
Tau Ceti already supplies the Markov kernel instance for `ofPMF`.

Required compiled semantic exports (names can follow local conventions;
statements are the binding requirements):

- Singleton mass: `(toMeasure mu).real {x} = (Dist.mass mu x : ℝ)`; same
  for `(toKernel K x).real {y}`. No silent rounding/casting to zero.
- `toMeasure (Dist.pointMass x) = Measure.dirac x`.
- `toMeasure (FiniteKernel.apply mu K) = toKernel K ∘ₘ toMeasure mu`.
- `toKernel (FiniteKernel.comp K L) = toKernel L ∘ₖ toKernel K`.
  **Composition order matters**: Shufflemath writes first K, then L.
- Preservation of deterministic pushforward, identity, `compPow` and `run`.
- Reversibility iff rational singleton detailed balance; invariant iff
  the rational stationary equation. Use existing BL balance and stationarity
  proofs (`BernoulliLaplaceFiber.lean`), and the upstream PMF iff lemmas.
- On finite state types `(Dist.tv mu nu : ℝ) =
  MeasureTheory.tvDist (toMeasure mu) (toMeasure nu) / 2`. Verify the
  namespace in the pinned library. Use `tvDist_eq_tsum_abs_singleton`,
  `tsum_fintype`, and the finite rational half-L1 definition.

Prove the bind identity first using `FiniteKernel.apply_mass` and finite
PMF bind mass; extensionality by singleton masses avoids measure-set
calculations. Use `PMF.toMeasure_bind` and `Kernel.ofPMF_comp_ofPMF` for the
lift to kernels. Inspect actual lemma signatures with Lean LSP. An adapter
that assumes each equality as a hypothesis does not satisfy the obligation.

For BL, define the analytical kernel from the **actual**
`BernoulliLaplaceGeneral.blExchangeKernel p` and the stationary measure from
`blStationaryDist p`. Positive mass follows from the admissible support
bounds and positive binomial coefficients. Prove this once. Instantiate
`Kernel.exists_orthonormal_eigenbasis`, the symmetric-matrix result and
TV/mixing theory with those definitions. This is a useful first real
consumer: just importing Tau Ceti and doing `#check` does not discharge G9.

## 4. Explicit BL higher modes: elementary constructive route

This is established finite mathematics, not a conjecture about mixing
asymptotics. The accompanying stdlib exact oracle checks it independently
from literal named-card subset exchanges. Classical reference: Diaconis
and Shahshahani, *Time to reach stationarity in the Bernoulli–Laplace
diffusion model* (1987); the general k-exchange kernels are Johnson
association-scheme distance kernels. The following polynomial argument
avoids needing all of association-scheme representation theory.

Set `n=N-m`, `x` = number of marked cards in left pile, `r` = total marked,
`k` = exchange size. `BLState` is the interval `lo=max(0,r-n)` to
`hi=min(r,m)`. There are `d+1` states with `d=hi-lo`. Use legal parameters,
and keep zero-exchange, singleton and periodic cases explicit. The existing
`ExchangeAdmissible` excludes k=0; extend with identity as necessary rather
than claim the type currently accepts it.

Let `P_k f(x)=sum_y P_k(x,y) f(y)` be the operator on functions (not the row
law action). For `g_j(x)=C(x,j)`, count selected marked j-subsets in the
*destination* left pile. If `a` marked cards of the subset were originally
left and `b=j-a` originally right, every one of the `a` must avoid the
left outgoing k-subset, while every one of the `b` must enter from the
right k-subset. The choices from the two piles are independent. Therefore

```
P_k g_j(x) = sum_{a=0}^j C(x,a) C(r-x,j-a)
                          * C(m-a,k)/C(m,k)
                          * C(n-(j-a), k-(j-a))/C(n,k).
```

Choose coefficients zero when the lower index is negative or exceeds the
upper index. Prove this on the literal subset-exchange law using counting
and the existing BL refinement, or use an equivalent identity from the
already proved `transitionWeight`. Do not assume the desired moment
formula as an extra hypothesis. It is a finite counting lemma, not a new
analytic theorem.

The RHS is a polynomial of degree at most j in x. The leading coefficient
relative to `g_j` is

```
lambda_j(k) = sum_{a=0}^j (-1)^(j-a) C(j,a)
                         * C(m-a,k)/C(m,k)
                         * C(n-j+a,k-j+a)/C(n,k).
```

Use this formula directly for the proof; the equal classical Johnson
expression is

```
lambda_j(k) = sum_{a=0}^j (-1)^a C(j,a) C(m-j,k-a) C(n-j,k-a)
                         / (C(m,k) C(n,k)).
```

The latter equality can be checked independently and proved combinatorially
if useful. Do not make that conversion an unnecessary blocker. Both give
`lambda_0=1`, `lambda_1=1-N*k/(m*n)` and the exact known values below.
For symbolic polynomials use rational/real coefficients, signed subtraction
rather than truncated Nat subtraction, and restrict j to `0..d`.

Proof plan for completeness of eigenmodes:

1. Let `V_j` be the restrictions of polynomials of degree <= j to the
   admissible interval. `g_0,...,g_d` are a basis by triangular leading
   coefficients and the polynomial root bound (distinct d+1 points).
2. The moment identity implies `P_k V_j ⊆ V_j` for every k, and the induced
   action on `V_j/V_{j-1}` is multiplication by `lambda_j(k)`.
3. The hypergeometric stationary law `pi` has positive weights on every
   state, and detailed balance makes P self-adjoint in `sum pi*f*g`.
   Thus `W_j = V_j ∩ (V_{j-1})^perp` is invariant, one-dimensional, and
   its nonzero vectors are eigenfunctions with that same eigenvalue.
   For j=0 take constants. Implement via Gram-Schmidt or use the
   symmetrized Euclidean representation supplied by Tau Ceti.
4. The sum of these orthogonal subspaces is the entire finite function
   space. Export a genuine basis/eigenfunction theorem and an eigenvalue
   completeness theorem for the actual kernel. This also establishes a
   common eigenbasis independent of k, since pi and the V_j do not depend
   on k. Repeated eigenvalues are fine: the distinguished polynomial
   modes are not necessarily individual eigenspaces.
5. Use this decomposition to verify the exact spectral expansion; compare
   the existing exact matrix propagation and mixed-k optimizer on selected
   finite examples. A useful executable rational alternative uses
   unnormalized orthogonal polynomials `f_j`: `P^t(x,y) = pi(y) *
   sum_j lambda_j^t * f_j(x)*f_j(y)/sum_z pi(z)*f_j(z)^2`.
   For a list of ks replace the power by the product. Do not need to
   replace the working exact matrix optimizer if that is slower.

If the full polynomial development stalls, first prove degree 2 and 4 via
finite moment identities and establish the general mixing bounds using the
upstream spectral theorem; then return to the full basis argument. Do not
mark the complete spectrum proved just because finite examples pass.
The common-eigenbasis argument is for the fixed two-pile, fixed marked-set
family, not arbitrary pile-pair exchanges or capacity changes.

### Exact pins and correct gap terminology

| Example | Result |
|---|---|
| N=8,m=4,r=4,k=2 | modes 0..4: 1, 0, -1/6, 0, 1/6 |
| N=99,m=50,r=50,k=25 | modes 1,2 = -1/98; modes 3,4 = 36/112847 |
| Same Commander case | all 49 nonconstant mode magnitudes <= 1/98, equality attained; absolute gap = 97/98 |
| N=5,m=1,r=1,k=1 | first mode = -1/4; actual worst-start one-step TV = 1/5 (not 1/4) |

Let `rho=max_{j>=1} |lambda_j|` on the **mean-zero subspace**, with `rho=0`
for singleton chains. This includes any nonconstant eigenfunctions with
eigenvalue 1. Only equate `1-rho` with Tau Ceti's eigenvalue-set
`absSpectralGap` after proving eigenvalue 1 is simple (or a separately
justified trivial case). A reducible identity kernel, for example, cannot
be called rapidly mixing merely because its spectrum as a set is `{1}`.
Balanced full exchanges can be periodic; do not assume a positive absolute
gap or irreducibility for all legal k. Ordinary Rayleigh/Poincare gap and
absolute gap are different unless negative eigenvalues are controlled.

## 5. Derive real bounds, not scalar or vacuous theorems

For any nonconstant real mean-zero eigenfunction f with eigenvalue lambda:

```
TV(P^t(x,.),pi) >= |lambda|^t * |f(x)| / (max(f)-min(f)).
```

Proof: for probability laws the expectation difference of a bounded
function is at most its range times normalized TV. The difference for
this eigenfunction is `lambda^t f(x)`. Maximize over x to obtain a
worst-start bound; at least `|lambda|^t/2` follows because f is mean-zero.
For first mode f(x)=x-m*r/N the exact range is hi-lo, not 1. For a singleton
there is no nonconstant mode. Distinguish distance to stationarity from
distance between starts and use the appropriate statement. Repair the
false production `worst_case_lower_bound` in `experiments/spectral_first_mode.py`
with compatible semantics and tests (also see December 5 operator audit).
If that public API lacks r, use the uniform factor 1/2 with explicit
nontrivial-chain assumptions, or add an r-aware API and retain a documented
conservative compatibility wrapper.

For the upper bound, expand in the orthogonal eigenbasis or use the
mean-zero weighted L2 contraction. The point-start inequality is

```
TV(P^t(x,.),pi) <= (1/2) * rho^t * sqrt(1/pi(x)-1).
```

For an arbitrary initial distribution mu replace the square-root term by
`sqrt(sum_x (mu(x)-pi(x))^2/pi(x))`. For mixed-k composition on the same
state space use the maximum absolute nonconstant product of eigenvalues.
The proof is weighted Cauchy-Schwarz and diagonal L2 contraction. Instantiate
Tau Ceti's spectral theorem and use the adapter's TV-normalization lemma.
State mixing-time upper/lower consequences under the necessary positivity
and nontriviality hypotheses, including rho=0 and rho=1. Do not claim an
exact TV rate based on the first eigenvalue, or use the unweighted matrix
operator norm of the nonsymmetric BL matrix. Spectral bounds can be loose
for rare point starts; retain the exact q3 and other existing certificates.

The theorem consumer must instantiate the actual `blExchangeKernel` and
`blStationaryDist` via the adapter and produce a nonvacuous bound about
`FiniteKernel.run` / `Dist.tv`. Provide small finite examples with exact
arithmetic (not a theorem with a premise already asserting the desired
bound). The spectral assertions in the new checker are regression oracles,
not substitutes for the general Lean proofs.

## 6. Davis–Kahan / robust-model connection

The most useful contributed theorem is the Yu–Wang–Samworth finite ordered
eigenframe result. Its inputs include self-adjoint A and B, the chosen
ordered eigenframes, a positive separating gap for the selected population
cluster, and an operator-norm perturbation. Inspect its actual statement
and use its precise constant. The unbounded-operator branch of our
Davis–Kahan formalization is unnecessary here.

For a reversible imperfect exchange model with the same positive stationary
measure pi, use the common symmetrization `A = D^(1/2) P D^(-1/2)` and
`B = D^(1/2) Q D^(-1/2)`. On the common mean-zero space, Weyl or the triangle
inequality gives `rho(Q) <= rho(P)+||B-A||_2`. Therefore a strictly positive
remaining absolute gap gives a robust L2/TV bound. Derive norm-error
premises from an actual model and keep the allocation and terminal-order
errors in the operational certificate. Do not assume that preserving a
stationary law implies reversibility, or that all imperfect riffles are
reversible. If pi changes, first derive an appropriate comparison of the
symmetrized operators and compare their stationary vectors; the simple
common-pi theorem no longer applies. For arbitrary nonreversible chains
use singular-value/contraction or kernel perturbation bounds instead.

Concrete first consumer: the genuine mixture `Q=(1-eta)P+eta I`, `0<=eta<=1`,
on the BL state space. It is reversible with the same pi, its eigenvalues
are `(1-eta)*lambda_j+eta`, and `||B-A||_2<=2*eta`. Prove a selected bound
for this model with the exact mixture definition. This is a conservative
spectral robustness demonstration, not a replacement for the remaining
R3 correlated-source and physical-protocol certificates.

A useful Davis–Kahan follow-up (bounded, if applicable to the existing
robustness program) is the Commander cluster of the **two equal negative
modes** at -1/98: establish separation from all other modes, construct the
ordered two-dimensional population/sample frames, and bound their principal
angles using the imported theorem. For the lazy mixture the subspaces are
actually unchanged, a positive control, not an interesting perturbation.
A noncommuting reversible perturbation can demonstrate the general result.
Do not add unrelated research scope or insist on identifying individual
vectors inside a repeated eigenvalue. Weyl/gap comparison is the immediate
robustness priority; Davis–Kahan is a subspace-stability tool, not a proof of
mixing on its own.

## 7. Verification and handoff

Run from repository root:

```bash
python3 dev/tauceti-integration/check_spectrum.py --production
```

This checks literal small decks (N=2..8), all marked counts, all legal
exchange sizes including zero, detailed balance, exact eigenfunctions,
spectral reconstruction, lower/upper inequalities, periodic/singleton
cases, Commander constants, and mixed-k composition. The `--production`
comparison includes the existing production transition evaluator for
positive k. The checker is independent of Tau Ceti and needs no external
Python dependency. Preserve it as an independent reference; add separate
production tests rather than weaken it.

Completion evidence for the integration task:

- Coherent pinned Lake dependency and canonical library build at final SHA.
- Adapter proves normalization, composition, application, TV equivalence,
  invariance and reversibility for the actual existing kernels.
- A canonical spectral consumer uses Tau Ceti's compiled results to prove
  actual BL spectral/mixing statements; precise theorem statements and
  audited axiom dependencies, including ordinary/absolute gap distinction.
- Repair false first-mode lower bound, verify concrete higher modes, and
  finish the bounded finite G9 spectrum/mixing program. Use the supplied
  elementary proof strategy where upstream specialized results are absent.
- At least one justified finite spectral robustness application to an actual
  model; consider Davis–Kahan only where its hypotheses and benefit are clear.
- Canonical aggregator/gate wiring, existing and new independent tests,
  no new unproved axioms or sorries, no undocumented native decisions.
  Tau Ceti itself enforces a stricter standard-axiom policy. Existing
  Shufflemath closed-scalar native_decide exceptions are not permission to
  introduce new untrusted general theorems.
- Update `docs/planning/research-questions-g9.md` and acceptance ledger to
  reflect proved results, not classify known classical finite identities as
  open research. Attribute all upstream results. Preserve original operator
  fixtures and standards; never edit them to close a row.

This dependency integration is an intermediate task in the same overarching
repository program. Continue all outstanding obligations autonomously. If a
proof stalls, use Lean LSP, smaller lemmas, and independent tasks, not
`pause_goal` just because the assigned theorem remains unproved. A green
probe, a passing spectral regression, or completed G9 is not authorization
to call `complete_goal`. Final acceptance still requires the original
repository-wide contract and independent adversarial audit.
