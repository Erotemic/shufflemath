# Final verification manifest — repository-final-completion campaign

Reproducible record of the final acceptance verification (goal
`20261205193012-08s885`, task 10; contract §12). Every row lists the exact
command run, the observed result, and the evidence location. This manifest is
regenerated/refreshed at the final candidate revision.

## 1. Revisions and pins

| Item | Value | Verification |
|---|---|---|
| Final Git revision | `FILL_AT_FINAL_COMMIT` | `git rev-parse HEAD` |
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

Note: `docs/standards/semantic-acceptance.md` received one agent edit
(`5943ea7`) separating requirement statements from status claims; the
substantive requirements (four canonical exports, evidence bar beyond consumer
compilation) are preserved. Recorded for the final assessment.

## 3. Gates executed (at revision recorded above)

| # | Gate | Command | Result |
|---|---|---|---|
| 1 | Canonical Lean build (pinned Tau Ceti) | `lake build Shufflemath` | success (18759 jobs) |
| 2 | Targeted verification gate | `bash dev/verify_next_phase.sh` | exit 0; `Ran 299 tests in 75.831s OK` |
| 3 | Operator acceptance suite (original) | `bash dev/operator_acceptance/run.sh` | `Operator semantic regression/consumer gate passed.` — `deterministic_list_spec` trio-only; `deterministic_cost_tv` documented `native_decide` (q3); `fixed_position_cut_square` trio-only; `mixed_cost` axiom-free; `mixed_reject`/`mixed_accept` documented `native_decide` |
| 4 | Operator acceptance suite (2026-12-05 additive) | `bash dev/operator_acceptance_20261205/run.sh` | passed (`check_remaining.py` + original gate) |
| 5 | Independent spectral checker | `python3 dev/tauceti-integration/check_spectrum.py --production` | `PASS: 566 configurations, 1236 literal transition rows, 3234 matrix entries; exact eigenfunctions, spectral expansions, TV inequalities, mixed-k composition.` Commander nonconstant rho = 1/98; absolute gap = 97/98; modes 1..4 = -1/98, -1/98, 36/112847, 36/112847 |
| 6 | Visualization test suite | `cd visualizations && make test` | `31 passed in 4.56s` |
| 7 | Recommendation CLI E2E | `python3 -m experiments.recommend_cli --example 52 --output text` | exit 0; honest caveats rendered (no fabricated measurements) |
| 8 | Mixed-k optimizer E2E | `python3 -m experiments.optimizer_mixed_search --small-example` | exit 0; scenario-preference comparison emitted |
| 9 | Budget optimizer E2E | `python3 -m experiments.optimizer_search 6` | exit 0; certificate-framework output |
| 10 | Quality-data interface | exercised inside gate #2 | exact rational oracles; synthetic records labeled; `worst_case_discrepancy: 57/128` at n=6, p=1/2 |
| 11 | Upstream contribution draft | `lake env lean dev/upstream-contrib/lazy-kernel-mix.lean` | zero errors, zero `sorry` (outside the Lake build graph) |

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

## 5. Task-10 remaining work (recorded here until closed)

- Adversarial falsification round (dedicated; contract §12 + operator
  clarification): fresh examination of production definitions, quantified
  statements, physical-execution correspondence, executable behavior.
- Ledger reconciliation against the original contract (not against prior
  closures).
- Fresh repository-wide assessment at the final revision.

## 6. Reproduction

From a fresh clone of the official dependencies:

```bash
bash dev/tauceti-integration/bootstrap_deps.sh   # pinned, official-only
lake exe cache get
lake build Shufflemath
bash dev/verify_next_phase.sh
bash dev/operator_acceptance/run.sh
bash dev/operator_acceptance_20261205/run.sh
python3 dev/tauceti-integration/check_spectrum.py --production
cd visualizations && make test
python3 -m experiments.recommend_cli --example 52 --output text
python3 -m experiments.optimizer_mixed_search --small-example
python3 -m experiments.optimizer_search 6
lake env lean dev/upstream-contrib/lazy-kernel-mix.lean
```
