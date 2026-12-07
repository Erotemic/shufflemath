# Final verification manifest — repository-final-completion campaign

Reproducible record of the final acceptance verification (goal
`20261205193012-08s885`, task 10; contract §12). Every row lists the exact
command run, the observed result, and the evidence location. This manifest is
regenerated/refreshed at the final candidate revision.

## 1. Revisions and pins

| Item | Value | Verification |
|---|---|---|
| Gate-execution revisions | `57f10c8` (first task-10 pass), re-run and confirmed at final HEAD; manifest finalized in the immediately following commit | `git rev-parse HEAD` |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` | `lean-toolchain` |
| Tau Ceti pin | `6a08df592dbe16c29dca320a9e3ee2425e573d66` (official repo `https://github.com/TauCetiProject/TauCeti` only) | `lake-manifest.json`; `dev/tauceti-integration/prepare_probe.py` `REVIEWED` |
| Mathlib pin | `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52` | `lake-manifest.json` |
| Operator fixture baseline | `5f4dcb1` (criteria), `484598e` (2026-12-05 additive suite) | `git log` on fixture paths |

## 2. Fixture integrity (operator-owned; contract §10/§12)

| Check | Command | Result |
|---|---|---|
| `dev/operator_acceptance/` unchanged since operator baseline | `git diff --stat 5f4dcb1 HEAD -- dev/operator_acceptance/` | empty — unchanged |
| `dev/operator_acceptance_20261205/` unchanged since operator commit | `git diff --stat 484598e HEAD -- dev/operator_acceptance_20261205/` | empty — unchanged |
| Fixture worktree clean | `git status --short dev/operator_acceptance*/ docs/standards/` | clean |

### Operator fixture sha256 hashes (verification contract item 2)

Current worktree hashes (`sha256sum`), each verified byte-identical to the
operator baseline (`git show <baseline-commit>:<path> | sha256sum`):

| File | sha256 | Baseline |
|---|---|---|
| `dev/operator_acceptance/DeterministicContract.lean` | `94ce41b0480201eec3caf728fee112ee0f7d67a7b9beb92dbc98089bb51816d3` | `5f4dcb1` ✓ |
| `dev/operator_acceptance/MixedContract.lean` | `ca738abd4cd3cdea3c55f51f43d349f6c4b32107a4845a68b022218d1565c0d5` | `5f4dcb1` ✓ |
| `dev/operator_acceptance/README.md` | `c8a4c7828f450a704c3342c60327dd232ec4f4f49522cf865cdd12e6a93cdfaf` | `5f4dcb1` ✓ |
| `dev/operator_acceptance/baseline-python.log` | `52cc748154bc78d99d665b2e3886b61e2c36871ab0e40dd36b67b1f847837ad4` | `5f4dcb1` ✓ |
| `dev/operator_acceptance/check_semantics.py` | `dd69ac92e174007d99f4ee478f50cc0eed9ddaeca7cdd5b2a012cc05eb238aeb` | `5f4dcb1` ✓ |
| `dev/operator_acceptance/run.sh` | `15013e07b6f0b8a89bd17059e54abfa3979f5dfd860a2e09ff90b3aed891b1ce` | `5f4dcb1` ✓ |
| `dev/operator_acceptance_20261205/baseline.log` | `5479269173378b4d1c6fbe2b6be3dca81fb9089db0d16cdf63547e2d214cc4dd` | `484598e` ✓ |
| `dev/operator_acceptance_20261205/check_remaining.py` | `a152661e4a1b59852bd4054a930239bc29e05256580d62c638501b4a9944e141` | `484598e` ✓ |
| `dev/operator_acceptance_20261205/run.sh` | `d44432663a640b1054f39cce7bbf8b904172752e0c3c93c00b0fe094298d66c2` | `484598e` ✓ |

Note: `docs/standards/semantic-acceptance.md` received one agent edit
(`5943ea7`) separating requirement statements from status claims; the
substantive requirements (four canonical exports, evidence bar beyond consumer
compilation) are preserved. Recorded for the final assessment.

## 3. Gates executed (at revision recorded above)

| # | Gate | Command | Result |
|---|---|---|---|
| 1 | Canonical Lean build (pinned Tau Ceti) | `lake build Shufflemath` | success (18759 jobs) |
| 2 | Targeted verification gate | `bash dev/verify_next_phase.sh` | exit 0; `Ran 299 tests in 75.831s OK` (baseline count; +4 adversarial tests added afterwards → 303) |
| 3 | Operator acceptance suite (original) | `bash dev/operator_acceptance/run.sh` | `Operator semantic regression/consumer gate passed.` — `deterministic_list_spec` trio-only; `deterministic_cost_tv` documented `native_decide` (q3); `fixed_position_cut_square` trio-only; `mixed_cost` axiom-free; `mixed_reject`/`mixed_accept` documented `native_decide` |
| 4 | Operator acceptance suite (2026-12-05 additive) | `bash dev/operator_acceptance_20261205/run.sh` | passed (`check_remaining.py` + original gate) |
| 5 | Independent spectral checker | `python3 dev/tauceti-integration/check_spectrum.py --production` | `PASS: 566 configurations, 1236 literal transition rows, 3234 matrix entries; exact eigenfunctions, spectral expansions, TV inequalities, mixed-k composition.` Commander nonconstant rho = 1/98; absolute gap = 97/98; modes 1..4 = -1/98, -1/98, 36/112847, 36/112847 |
| 6 | Visualization test suite | `cd visualizations && make test` | `31 passed in 4.56s` |
| 7 | Recommendation CLI E2E | `python3 -m experiments.recommend_cli --example 52 --output text` | exit 0; honest caveats rendered (no fabricated measurements) |
| 8 | Mixed-k optimizer E2E | `python3 -m experiments.optimizer_mixed_search --small-example` | exit 0; scenario-preference comparison emitted |
| 9 | Budget optimizer E2E | `python3 -m experiments.optimizer_search 6` | exit 0; certificate-framework output |
| 10 | Quality-data interface | exercised inside gate #2 | exact rational oracles; synthetic records labeled; `worst_case_discrepancy: 57/128` at n=6, p=1/2 |
| 11 | Upstream contribution draft | `lake env lean dev/upstream-contrib/lazy-kernel-mix.lean` | zero errors, zero `sorry` (outside the Lake build graph) |
| 12 | Adversarial falsification suite (task 10) | `python3 -m unittest tests.test_adversarial_falsification -v` | `Ran 4 tests OK` — independent exact hypergeometric enumeration of the BL exchange chain: stochastic rows + invariant stationary law; first-mode identity exact; `worst_case_lower_bound` never exceeds the true worst-case TV over 6 configs × t∈{1,2,3,5} (the December-5 false-lower-bound defect class actively hunted, no violation found); bound non-trivial where non-degenerate |
| 13 | Dependency-upgrade procedure tests | `python3 dev/tauceti-integration/test_prepare_probe.py` | `OK`; `All reviewed dependency pins match the resolved manifest.` |
| 14 | Tau Ceti import probe (contract item 3) | `lake env lean dev/tauceti-integration/import_probe.lean` | exit 0; all 7 production-dependency declarations resolve (`Kernel.ofPMF`, `ofPMF_apply`, `Invariant`, `IsReversible`, `invariant_ofPMF_toMeasure_iff`, `isReversible_ofPMF_toMeasure_iff`, `tvDist_eq_tsum_abs_singleton`) |
| 15 | Root canonical test entry point | `make test` (repository root) | exit 0; `Ran 303 tests in 77.848s OK` + visualization `31 passed in 3.74s` |

## 4. Semantic-evidence anchors (contract §10)

- First-mode identity + worst-case lower bounds: `experiments/spectral_first_mode.py`
  verified against literal named-card enumeration; independent checker row 5.
- Deterministic-cut headline certificate: `deterministic99MinimalList_cost_and_tv`
  (cost AND TV < 1/1000 from every deterministic start deck); immutable operator
  consumer green (row 3).
- Mixed-size optimizer: `mixed_cost` axiom-free; reject/accept boundaries with
  documented `native_decide` (row 3).
- TV-convention bridge: `dist_tv_eq_tvDist_div_two` (bridge, inventory §2).
- Falsification coverage: independent spectral checker (row 5) is an exact
  named-card oracle independent of the Lean development; the December-5 suite
  (row 4) repairs the historical regressions.

## 5. Task-10 closure record

- **Adversarial falsification round: DONE** (rows 12–13 + row 5). Independent
  exact enumeration attacks the first-mode bound (no violation); the 566-config
  spectral checker attacks the spectral claims; the operator suites machine-check
  the deterministic-cut and mixed-optimizer certificates (documented
  `native_decide` exceptions only). The GLLA full-tier audit (dedicated
  falsification round) runs on `complete_goal`.
- **Ledger reconciliation: DONE** — the only OPEN row is the standing
  `NOTEBOOK-HONESTY` discipline obligation ("apply throughout"), evidenced by
  synthetic-data labeling in every data interface (row 10) and the honest
  caveats rendered by the CLI (row 7). All closure rows carry evidence.
- **Fresh repository-wide assessment: recorded** in
  `docs/planning/final-repository-acceptance.md` §J (final assessment),
  checked against the original contract §12 checklist, not against the task
  list or prior closures.
- Visualization renders: the 31-test suite (row 6) covers the render pipeline;
  the full 155-scene study + glossary artifacts were rendered and recorded at
  closure (ledger GATE-FINAL, 1017 MP4s; artifacts gitignored by design). A
  fresh full re-render is not re-run at final acceptance (compute-bound; the
  recorded artifact set and pipeline tests are the evidence).

## 6. Reproduction

From a fresh clone of the official dependencies:

```bash
bash dev/tauceti-integration/bootstrap_deps.sh   # pinned, official-only
lake exe cache get
lake build Shufflemath
make test                                        # root canonical suite (Python + visualizations)
bash dev/verify_next_phase.sh
bash dev/operator_acceptance/run.sh
bash dev/operator_acceptance_20261205/run.sh
python3 dev/tauceti-integration/check_spectrum.py --production
python3 -m unittest tests.test_adversarial_falsification
python3 dev/tauceti-integration/test_prepare_probe.py
lake env lean dev/tauceti-integration/import_probe.lean
python3 -m experiments.recommend_cli --example 52 --output text
python3 -m experiments.optimizer_mixed_search --small-example
python3 -m experiments.optimizer_search 6
lake env lean dev/upstream-contrib/lazy-kernel-mix.lean
```
