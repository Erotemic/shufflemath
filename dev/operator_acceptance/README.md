# Operator acceptance pack

This is an independent acceptance fixture for the **full** repository completion goal, not a new task milestone. Read `docs/standards/semantic-acceptance.md`. The implementing agent does not own these fixtures.

## Run from the Shufflemath root

```bash
python3 dev/operator_acceptance/check_semantics.py
bash dev/operator_acceptance/run.sh
```

The first command runs the black-box numerical tests in a few seconds. The second additionally builds the public aggregator and compiles both Lean consumer files, reporting their transitive axiom sets. Missing public definitions, mismatching theorem statements, and false assertions must be repaired in production. The second command fails fast when the Python gate is red. For proof work in parallel, after a successful `lake build Shufflemath`, individually run `lake env lean dev/operator_acceptance/DeterministicContract.lean` and `lake env lean dev/operator_acceptance/MixedContract.lean`. They import the public aggregator only. They are intentionally not included in the production aggregator or ordinary per-edit build.

Keep a trusted external copy of this pack (the operator's original zip or known committed tree). Before final acceptance, independently check that the pack is unchanged, e.g. `git diff --exit-code <trusted-pack-commit> -- dev/operator_acceptance docs/standards/semantic-acceptance.md`. Do not let the implementing agent update the trusted baseline. For the strongest practical independence, extract the original zip to another directory and run its `run.sh` with the current working directory still the target repository root. If the Lean CLI requires source paths under the repository root, first compare the in-repository consumer files against the trusted copy and run those identical files locally. These fixtures do not sandbox the agent or replace an independent review.

The runner does not check every repository obligation, and it is not a replacement for `dev/verify_next_phase.sh --pair`, complete evidence ledger, release renders, full semantic audit, reviewed axiom inventory and independent falsification. All are required.

## Baseline calibration

The Python fixture was run against the supplied source snapshot `c83a9cd4c402` on Dec 4. It is deliberately red:

- 11 test methods, 95 assertion failure records, 2 missing-API errors, exit 1 in about 5.4 seconds.
- The spectral oracle checks 729 legal rows; 89 row comparisons fail. The reference constructs a literal representative named-card allocation, enumerates independent subset selections and counts resulting red-card counts. It does not reuse the production transition formula.
- The two-pile state-carrying numerical optimizer agrees with the independent named-card enumeration on the 32 small schedule cases, and the known infeasible/feasible 99-card numerical controls pass. The first-mode-zero counterexample check also passes: the numeric marginal TV is 1/2, despite the erroneous global convergence claim in prose.
- The robust zero-exchange family and recommendation constraints/status checks expose the known false certification and ignored/truncated-input cases.
- The arbitrary-pile histogram production API and independent-pass label-history API are absent; those two imports fail at baseline. Their independent oracles and target interfaces are provided in the fixture and standard. The oracle's tiny histogram stationary mass and normalization and label-law normalization were checked separately.
- Both Lean consumers require new canonical theorem exports. They are authored against the inspected source signatures; Lean/Lake is unavailable in the review environment, so their elaboration has **not** been independently checked. Treat any real syntax/name-resolution issue in the consumer as an operator-reviewed fixture correction, not permission to weaken its proposition. The exact required semantics are fixed in the standard. Production must not import or depend on the operator consumer.

The baseline log captures the Python negative run. A failure record is not a separate root-cause defect: most of the 95 failures are repetitions of the same spectral guard bug. The additional checks are necessary regression/consumer tests, not proof of completeness. The standard gives further acceptance evidence required for all remaining contract clauses.
