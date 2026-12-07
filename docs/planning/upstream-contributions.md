# Upstream contributions and dependency sustainability

Living inventory for goal `20261205193012-08s885` tasks 8–9 (contract §7–§8):
upstream mathematics used by Shufflemath (reuse record), reusable local
mathematics, proposed upstream contributions, and the commands needed to test
dependency upgrades.

Status legend: **LANDED** (committed), **DRAFTED** (prepared locally, not
submitted), **IDENTIFIED** (candidate, not yet drafted).

## 1. Pinned dependency versions (sustainability baseline)

| Component | Pin | Source of truth |
|---|---|---|
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` | `lean-toolchain` |
| Tau Ceti | `6a08df592dbe16c29dca320a9e3ee2425e573d66` | `lake-manifest.json`; `REVIEWED` in `dev/tauceti-integration/prepare_probe.py` |
| Mathlib | `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52` | `lake-manifest.json` |

Policy (contract §8): the production dependency stays pinned and reproducible;
do not chase upstream HEAD. An upgrade is considered only at a meaningful
integration boundary, verified in isolation (below) before touching the
production checkout. **No local Tau Ceti checkout is used anywhere** — the
dependency is fetched from the official repository
(`https://github.com/TauCetiProject/TauCeti.git`) only (operator direction,
2026-12-05).

## 2. Upstream declarations used by production code (reuse record)

Production consumer: `Shufflemath/TauCetiBridge.lean` (380 lines) — the
interoperability layer between Shufflemath's exact finite probability
representations (`Dist`, `FiniteKernel`) and Tau Ceti measure-theoretic
kernels. Targeted imports only:

* `TauCeti.Probability.Kernel.PMF` — `Kernel.ofPMF`, `ofPMF_apply_singleton`,
  `ofPMF_comp_ofPMF` (kernel rows are the measures of exact distributions;
  composition orientation verified by `toKernel_comp`).
* `TauCeti.Probability.Kernel.Invariance` — `Kernel.Invariant`,
  `Kernel.IsReversible`, `invariant_ofPMF_toMeasure_iff`,
  `isReversible_ofPMF_toMeasure_iff` (stationarity and detailed balance of the
  embedded kernels).
* `TauCeti.MeasureTheory.Measure.TotalVariation.Countable` —
  `tvDist_eq_tsum_abs_singleton` (TV-distance convention bridge:
  `dist_tv_eq_tvDist_div_two` accounts explicitly for the 1/2 normalization
  difference).

Bridge theorems (all proved, `Shufflemath/TauCetiBridge.lean`; 16 theorems +
3 measurable-space instances):
`toMeasure_univ`, `toMeasure_real_singleton`, `toKernel_apply`,
`toKernel_real_singleton`, `toPMF_pointMass`, `toKernel_deterministic`,
`toKernel_identity`, `toPMF_bind`, `toMeasure_apply`, `toKernel_comp`,
`toKernel_compPow`, `toMeasure_run`, `toMeasure_map_deterministic`,
`isInvariant_toKernel_iff`, `isReversible_toKernel_iff`,
`dist_tv_eq_tvDist_div_two`.

Declarations screened for future spectral use (recorded in
`dev/tauceti-integration/prepare_probe.py` `MODULES`, verified present at the
pin): `Matrix.Transition` (`transitionMatrix_comp`,
`isReversible_iff_measureReal_mul_transitionMatrix`), `Matrix.Spectral`
(`symmetrizedTransitionMatrix`, `exists_orthonormal_eigenbasis`),
`AbsoluteSpectralGap` (`absSpectralGap`, `norm_le_one_sub_absSpectralGap`),
`Mixing` (`tvToStationary`, `mixingTime_le_iff`, `dobrushinCoeff_comp_le`),
`DirichletForm` (`spectralGap_mul_variance_le_dirichletForm`),
`CourantFischer` (`LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm`),
`YuWangSamworth.SinTheta`
(`LinearMap.IsSymmetric.sinThetaFrobenius_orderedEigenframe_le`).

Note: the G9 spectral development (`Shufflemath/BernoulliLaplaceSpectrum.lean`,
`FiniteDeck/SignedPairEigenfunction.lean`, `SignedPairSpectrum.lean`) is
deliberately local (exact rational arithmetic, executable oracle
`experiments/spectral_first_mode.py`, independent checker
`dev/tauceti-integration/check_spectrum.py`); it does not import Tau Ceti.
The analytical representation complements, not replaces, the executable one
(contract §3).

## 3. Reusable local mathematics (contribution candidates)

| Local development | Location | Upstream assessment |
|---|---|---|
| General η-lazy mixture of a kernel | `dev/upstream-contrib/lazy-kernel-mix.lean` (draft) | **DRAFTED** — see §4 #1. Generalizes upstream `lazyKernel` (weight 1/2) to arbitrary `η ∈ [0,1]`; all statements proved. |
| Uniform-fiber disintegration left-inverse | `Shufflemath/FiberDisintegration.lean` (`fiberLaw_recovers`) | **IDENTIFIED** — candidate "uniform conditional distributions and fiber disintegration" (contract §7); needs an upstream-convention formulation pass before drafting. |
| Ideal cut-list identity | `Shufflemath/FiniteDeck/IdealListIdentity.lean` | **ASSESSED, not a candidate** — deck-specific (Commander/finite-deck constants); contract §7 requires keeping such mathematics out of upstream libraries. |
| BL two-pile exchange spectrum (Krawtchouk/association-scheme route) | `Shufflemath/BernoulliLaplaceSpectrum.lean` et al. | **IDENTIFIED (research-level)** — no compiled Johnson/Hahn/association-scheme theorem exists upstream at the pin; contribution would be a new development, not a gap-fill. Deferred; does not block completion (contract §8: completion must not depend on hypothetical future library improvements). |
| Imperfect-mixture eigenvalue relation | `Shufflemath/FiniteDeck/ImperfectMixture.lean` (`applyFn_signedMode_lazyMixtureKernel`) | **COMPATIBILITY LAYER** — documents the local implementation that contribution #1 would replace with a general upstream theorem once available (contract §7: retain a documented local implementation until then). |

## 4. Proposed upstream contributions

### #1 General η-lazy mixture — DRAFTED (local only, NOT submitted)

* File: `dev/upstream-contrib/lazy-kernel-mix.lean` (see
  `dev/upstream-contrib/README.md` for the workflow).
* Target: extend `TauCeti/Probability/Kernel/Lazy.lean` (or a sibling module)
  with `lazyKernelMix η hη hη1 κ` — row `(1-η) • κ x + η • δ_x` — generalizing
  `lazyKernel` (the `η = 1/2` case).
* Contents (all proved against the pinned Tau Ceti, no `sorry`):
  `lazyKernelMix` def + `lazyKernelMix_apply`; `isMarkovKernel_lazyKernelMix`;
  endpoints `lazyKernelMix_zero`/`_one`; matrix identity
  `transitionMatrix_lazyKernelMix` (`(1-η) • P + η • 1`); eigenvalue movement
  `mulVec_smul_add_one` (`l ↦ (1-η)*l + η` on the same eigenvectors);
  `invariant_lazyKernelMix_iff` and `isReversible_lazyKernelMix_iff` (exact
  preservation of invariance and detailed balance for `η < 1`).
* Upstream conventions: mirrors `lazyKernel`'s API shape, docstring style, and
  proof structure (`transitionMatrix_lazyKernel`, `isReversible_lazyKernel_iff`
  flux argument); references Levin–Peres §1.3. Dependencies minimized to
  `Matrix.Transition` + `Invariance` (same as `Lazy.lean`).
* Compile check: `lake env lean dev/upstream-contrib/lazy-kernel-mix.lean`
  (from the production checkout; zero errors, zero `sorry`).
* Submission status: **not submitted; no operator authorization** (contract §7:
  "Prepare contributions locally. Do not publish or submit external changes
  without operator authorization.").

### #2 Uniform-fiber disintegration left-inverse — IDENTIFIED

Contract §7 candidate. Local implementation exists
(`Shufflemath/FiberDisintegration.lean`); upstream formulation and proof
against upstream conventions not yet drafted.

### #3 BL/association-scheme spectral mathematics — IDENTIFIED (deferred)

Research-level; see §3. Not drafted; not a completion dependency.

## 5. Dependency-upgrade testing commands (contract §8)

All commands run from the repository root unless stated otherwise.

```bash
# 1. Reproducible pinned bootstrap (official repo only; idempotent)
bash dev/tauceti-integration/bootstrap_deps.sh

# 2. Cache + canonical build + targeted gate
lake exe cache get
lake build Shufflemath
bash dev/verify_next_phase.sh          # full targeted gate (adds --pair optionally)

# 3. Isolated pinned probe for a candidate upstream revision (never in the
#    production checkout): prepare a scratch probe OUTSIDE the repo,
#    pinning the candidate revision, then verify the manifest
python3 dev/tauceti-integration/prepare_probe.py prepare \
    --upstream /path/to/scratch/TauCeti --rev <candidate-sha> \
    --output /path/to/scratch/probe --find-exact
python3 dev/tauceti-integration/prepare_probe.py verify-manifest \
    --probe /path/to/scratch/probe

# 4. Independent spectral checker (falsification coverage for spectral claims)
python3 dev/tauceti-integration/check_spectrum.py

# 5. Contribution-draft compile check (task 8)
lake env lean dev/upstream-contrib/lazy-kernel-mix.lean
```

Upgrade decision rule (contract §8): a newer upstream revision is adopted only
when its benefits justify the compatibility and verification costs; the
production tree stays complete against the selected pin, and completion never
depends on unmerged upstream work.

## 6. Dependency sustainability process (contract §8)

### 6.1 Local compatibility adapters

| Adapter | Location | What it bridges | Replacement condition |
|---|---|---|---|
| Interoperability bridge | `Shufflemath/TauCetiBridge.lean` | Exact `Dist`/`FiniteKernel` ↔ Tau Ceti `Kernel`/Mathlib `PMF` (masses, normalization, composition orientation, pushforward, stationarity, detailed balance, TV convention) | None planned — this is the production interop layer required by contract §3, not a temporary shim |
| Deck σ-algebra instances | `Shufflemath/TauCetiBridge.lean` (`instMeasurableSpaceDeckPerm`, `instMeasurableSingletonClassDeckPerm`, …) | Canonical discrete σ-algebra + measurable singletons for deck types, which upstream does not provide | Upstream adds measurable-space instances for permutation/deck types |
| Lazy-mixture eigenvalue relation | `Shufflemath/FiniteDeck/ImperfectMixture.lean` (`applyFn_signedMode_lazyMixtureKernel`) | Exact eigenvalue relation for the η-lazy mixture used by the imperfect-shuffle models | Upstream merges contribution #1 (`lazyKernelMix`); then switch to the upstream theorem and shrink the local module |
| Exact-rational spectral development | `Shufflemath/BernoulliLaplaceSpectrum.lean`, `FiniteDeck/SignedPairEigenfunction.lean`, `SignedPairSpectrum.lean` | BL two-pile spectrum via Krawtchouk/association-scheme route in executable exact arithmetic | Upstream develops compiled association-scheme/orthogonal-polynomial theory (gap G2); does not block completion |
| Declaration-existence screen | `dev/tauceti-integration/prepare_probe.py` (`MODULES`) | Confirms each upstream declaration Shufflemath relies on is present at a candidate pin | Keep current; extend whenever production code adds an upstream dependency |

### 6.2 Known upstream gaps at the pin (register)

| Gap | Description | Disposition |
|---|---|---|
| G1 | No general η-lazy mixture; `lazyKernel` is weight-1/2 only | Contribution #1 drafted (§4); local compatibility layer retained until merge |
| G2 | No compiled Johnson/Hahn/association-scheme theorems | BL spectrum stays local (exact rational); research-level candidate #3, deferred — not a completion dependency |
| G3 | No uniform-fiber-disintegration left-inverse in upstream conventions | Candidate #2 identified (§4); formulation pass pending |

(Not gaps: the Davis–Kahan and Yu–Wang–Samworth perturbation results are
upstream contributions already present at the pin and used by the
imperfect-shuffle robustness program, contract §6.)

### 6.3 Controlled dependency-upgrade procedure

Triggers (any one suffices to *consider* an upgrade; never upgrade to chase
HEAD):

1. An upstream theorem replaces a substantial local compatibility adapter
   (§6.1), reducing local work or strengthening a production claim.
2. A new upstream result directly strengthens a production spectral/mixing
   obligation.
3. A toolchain or manifest compatibility repair is required.

Procedure (isolation first; production untouched until step 5 is green):

1. Fresh clone of the **official** repository at the candidate SHA (no local
   checkouts, no mirrors — operator policy).
2. `python3 dev/tauceti-integration/prepare_probe.py prepare --upstream
   <clone> --rev <candidate-sha> --output <scratch-probe> --find-exact` —
   generates an isolated Lake project, records pins, screens the `MODULES`
   declarations for existence at the candidate revision.
3. `python3 dev/tauceti-integration/prepare_probe.py verify-manifest --probe
   <scratch-probe>` — checks the resolved manifest and toolchain match the plan.
4. Build the scratch probe and run its import checks there (never in the
   production checkout).
5. Only if 2–4 are green: update the production pin, then run
   `lake exe cache get`, `lake build Shufflemath`,
   `bash dev/verify_next_phase.sh`, and `bash dev/operator_acceptance/run.sh`.
6. Rollback: revert the pin commit; the previous pin remains reproducible
   from the public caches.

### 6.4 Integration-boundary inspection

At each meaningful mathematical integration boundary (new spectral result, new
kernel family, perturbation application, or upstream-contribution landing),
re-run the `MODULES` declaration screen against the current pin and record any
newly available relevant results — or new gaps — in this document before
proceeding. This keeps the reuse record (§2) and gap register (§6.2) current
without continuously chasing upstream HEAD.

## 7. Ledger cross-reference

Rows `UPSTREAM-INVENTORY` (this document), `UPSTREAM-CONTRIB-LAZY`
(contribution #1), and `UPSTREAM-SUSTAINABILITY` (the §6 process) are recorded
in `docs/planning/final-repository-acceptance.md` §I.
