# Upstream contribution drafts

Local, PR-ready drafts of mathematics suitable for upstream contribution
(contract §7). **Nothing here is submitted or published** — external submission
requires explicit operator authorization.

## Files

| File | Target upstream module | Status |
|---|---|---|
| `lazy-kernel-mix.lean` | `TauCeti/Probability/Kernel/Lazy.lean` (extend) | **Fully proved** — zero `sorry`, compiles against the pinned Tau Ceti (`6a08df592dbe`) |

## Compile check

From the production checkout (the draft imports Tau Ceti modules resolved
through the pinned `lake-manifest.json`):

```bash
lake env lean dev/upstream-contrib/lazy-kernel-mix.lean
```

Expected: no errors. The file is deliberately **not** part of the Lake build
(not imported by `Shufflemath.lean`, not a Lake target) so it can never affect
the production build; it is checked ad hoc with `lake env lean`.

## Contribution #1: the η-lazy mixture (`lazy-kernel-mix.lean`)

Generalizes upstream `lazyKernel` (stay-put weight `1/2`) to an arbitrary
mixing weight `η ∈ [0, 1]`: row `(1-η) • κ x + η • δ_x`. This is the kernel
used by Shufflemath's imperfect/robust shuffle models
(`Shufflemath/FiniteDeck/ImperfectMixture.lean`), whose local eigenvalue
relation `applyFn_signedMode_lazyMixtureKernel` this contribution would
replace by a general upstream theorem once available.

Proved declarations (all against the pinned Tau Ceti):

* `lazyKernelMix` + `lazyKernelMix_apply`
* `isMarkovKernel_lazyKernelMix`
* `lazyKernelMix_zero` / `lazyKernelMix_one` (endpoints: `κ` and stay-put)
* `mulVec_smul_add_one` — eigenvalue movement at the real-matrix level:
  `P.mulVec v = l • v ⟹ ((1-η) • P + η • 1).mulVec v = ((1-η)*l + η) • v`
* `transitionMatrix_lazyKernelMix` — `(lazyKernelMix ...).transitionMatrix =
  (1-η) • P + η • 1` (mechanical mirror of `transitionMatrix_lazyKernel`)
* `invariant_lazyKernelMix_iff` — via the general upstream lemma
  `invariant_iff_of_apply_eq_smul_dirac_add_smul`
* `isReversible_lazyKernelMix_iff` — flux-scaling mirror of
  `isReversible_lazyKernel_iff`

Style notes for the upstream version: convert to the Tau Ceti `module` system
(`module` header + `public import` + `@[expose] public section`) matching
`Lazy.lean`; the draft uses plain `import` so it compiles standalone with
`lake env lean`. Attribution and references (Levin–Peres §1.3) are in the
file header.

## Workflow for future drafts

1. Confirm the result is missing upstream (declaration search against the pin;
   see `dev/tauceti-integration/prepare_probe.py` `MODULES` for the screened
   surface).
2. Formulate in upstream conventions; minimize imports to what the proofs
   actually use.
3. Prove everything; no `sorry` in a PR-ready draft.
4. Record the candidate in `docs/planning/upstream-contributions.md` (§3–§4)
   and the acceptance ledger.
5. Do not submit without operator authorization; do not make Shufflemath
   depend on an unmerged contribution (retain the documented local
   compatibility layer instead).
