# Final-goal baseline at 40d33bd (goal 20261205193012-08s885)

**Date:** 2026-12-05. **Starting revision:**
`40d33bd9458b22507257521b3399242d553afc30` (toolchain v4.37.0-rc1 + Mathlib
9a422c5 migration). **Binding contract:**
`docs/planning/goals/2026-12-03-repository-final-completion.md` as refined by
`docs/standards/semantic-acceptance.md`, the 2026-12-05 independent completion
review, and the 2026-12-05 Tau Ceti integration guide.

This record is the starting-state baseline for the run-to-done final-completion
goal. Per operator clarification, the closed acceptance ledger is NOT treated as
reliable evidence of completion; closed entries will be reconciled against the
original requirements and reopened where support is inadequate.

## Environment

- AIVM guest VM; repo on virtiofs. `.lake` bind-mounted to VM-local ext4
  (`/var/cache/lake/shufflemath/.lake`) via
  `submodules/aiq-lean-formalization-tools/scripts/setup-lake-cache.sh`.
- Lean toolchain `leanprover/lean4:v4.37.0-rc1` (installed); Mathlib pin
  `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52` (per `lake-manifest.json`).
- **Tau Ceti is not yet a dependency** (no manifest entry at this revision).

## Operator fixture hashes (both suites; must remain byte-unchanged)

```
52cc748154bc78d99d665b2e3886b61e2c36871ab0e40dd36b67b1f847837ad4  dev/operator_acceptance/baseline-python.log
dd69ac92e174007d99f4ee478f50cc0eed9ddaeca7cdd5b2a012cc05eb238aeb  dev/operator_acceptance/check_semantics.py
94ce41b0480201eec3caf728fee112ee0f7d67a7b9beb92dbc98089bb51816d3  dev/operator_acceptance/DeterministicContract.lean
ca738abd4cd3cdea3c55f51f43d349f6c4b32107a4845a68b022218d1565c0d5  dev/operator_acceptance/MixedContract.lean
c8a4c7828f450a704c3342c60327dd232ec4f4f49522cf865cdd12e6a93cdfaf  dev/operator_acceptance/README.md
15013e07b6f0b8a89bd17059e54abfa3979f5dfd860a2e09ff90b3aed891b1ce  dev/operator_acceptance/run.sh
5479269173378b4d1c6fbe2b6be3dca81fb9089db0d16cdf63547e2d214cc4dd  dev/operator_acceptance_20261205/baseline.log
a152661e4a1b59852bd4054a930239bc29e05256580d62c638501b4a9944e141  dev/operator_acceptance_20261205/check_remaining.py
d44432663a640b1054f39cce7bbf8b904172752e0c3c93c00b0fe094298d66c2  dev/operator_acceptance_20261205/run.sh
```

## Baseline results at 40d33bd

| Check | Command | Result |
|---|---|---|
| Canonical build | `lake exe cache get && lake build Shufflemath` | **GREEN** — 18721 jobs; one non-blocking unused-tactic linter warning (`DeterministicCutCertificate.lean:836`) |
| Original operator gate | `bash dev/operator_acceptance/run.sh` | **PASS** — `check_semantics.py` (11 Python tests) + build + `DeterministicContract.lean` (`fixed_position_cut_square`: propext/Classical.choice/Quot.sound; documented native_decide convention for the cost+TV theorem) + `MixedContract.lean` (`mixed_cost` axiom-free; reject/accept with documented native_decide axioms); no `sorryAx` |
| December-5 additive suite | `python3 dev/operator_acceptance_20261205/check_remaining.py` | **6 FAIL + 1 ERROR** (matches recorded `baseline.log`) — repairs are task 4 |

December-5 failures at baseline:

1. `test_empty_markov_word_law` — ERROR: `IndexError` in
   `experiments/clumped_sources.py::markov_word_law` on the empty word (tuple index
   on `bits[0]`).
2. `test_first_mode_lower_bound_is_a_lower_bound` — FAIL.
3. `test_histogram_rejects_different_margins` — FAIL.
4. `test_histogram_rejects_unnormalized_initial_law` — FAIL.
5. `test_negative_mixture_weights_rejected` — FAIL.
6. `test_text_and_json_search_status_agree` — FAIL.
7. `test_unsupported_mixture_does_not_report_zero_tv` — FAIL: reported
   `Fraction(0, 1)` against floor `Fraction(11, 20)`.

## Tau Ceti dependency state

- `TauCetiProject/TauCeti` (the guide's URL) is **not authorized** for this
  environment's AIVM credential proxy (`git@github.com: Permission denied
  (publickey)` through `aivm-cred-git-f5ab99c36f4a`).
- `Erotemic/TauCeti` **is authorized** (`aivm-cred-git-c21f537bfd87`,
  authenticated successfully) and contains the reviewed pin
  `6a08df592dbe16c29dca320a9e3ee2425e573d66` (verified with
  `git cat-file -t` → `commit`). Clone at `/home/agent/code/TauCeti`
  (`--filter=blob:none --no-checkout`).
- **Correction (operator direction, later 2026-12-05):** the initial routine
  decision to integrate from the `Erotemic/TauCeti` mirror is superseded. The
  operator requires the **official** `TauCetiProject/TauCeti` repository only;
  Shufflemath must be independently reproducible from public upstream
  dependencies with no machine-specific paths, local checkouts, or manually
  copied artifacts. The mirror clone was removed. The official repository is
  reachable by direct HTTPS using the canonical suffix-free URL
  (`https://github.com/TauCetiProject/TauCeti`); on this VM the `.git`-suffixed
  form is rewritten by the AIVM credential proxy to an unauthorized host. The
  reviewed pin `6a08df592dbe16c29dca320a9e3ee2425e573d66` was verified present
  in the official repository (`git cat-file -t` → `commit`). Public precompiled
  caches are used for both Mathlib (`lake exe cache get`) and Tau Ceti
  (`lake cache get --service tauceti ...`, service configured in
  `~/.lake/config.toml`); bootstrap documented in
  `dev/tauceti-integration/README.md` + `bootstrap_deps.sh`. Post-correction
  verification: `lake update` resolves the official pin; `lake build
  Shufflemath` green (18721 jobs); production import probe 0 errors; operator
  gate passed; `dev/verify_next_phase.sh` 258 tests OK.

## Operator steering (binding, 2026-12-05)

1. Task 7 (remaining §9 obligations) is a comprehensive obligation, not residual
   cleanup; decompose into smaller tasks as needed.
2. BOTH operator fixture sets (`dev/operator_acceptance/` and
   `dev/operator_acceptance_20261205/`) must remain byte-unchanged.
3. Task 10 (final acceptance) must permit returning to earlier tasks: if
   adversarial verification discovers a defect, repair it and repeat acceptance.

Run-to-done execution with full audit tier (mandatory adversarial falsification
round) is confirmed for goal `20261205193012-08s885`.

4. Dependency-acquisition policy (2026-12-05 correction): official Tau Ceti
   repository only; public precompiled caches for Mathlib and Tau Ceti; no
   local checkouts, machine-specific paths, symlinks, or manually copied build
   artifacts; no silent fallback to full source builds of dependencies.