# Final verification manifest — repository-final-completion campaign

Reproducible record of the final acceptance verification for goal
`20261203162023-wiz03m` (contract
`docs/planning/goals/2026-12-03-repository-final-completion.md`, finish plan
`docs/planning/proof-strategies/2026-12-09-finish-after-9181298.md` §5).
Every row lists the exact command run, the observed result, and the evidence
location. **Regenerated 2026-12-15 at the repaired final candidate revision
`36b58db`**; this supersedes the 2026-12-10 manifest at `05d5258`, which
predated the full repair campaign (the operator-rejection optimizer repair,
obligations O1–O5, the O2 reference-process connection, and the O1 sequential
bridge — 27 commits `73971f3`..`36b58db`), the 2026-12-11 operator frame and
optimizer-legality acceptance checks (`68297a2`), and the two subsequent
operator acceptance reviews.

## 1. Revisions and pins

| Item | Value | Verification |
|---|---|---|
| Gate-execution revision | `36b58db7425af29c4f806a08140f49d177c3a53f` — every gate below ran at this revision; the manifest and evidence docs finalize in the immediately following docs commit (no `Shufflemath/**` change since) | `git rev-parse HEAD`; `git log --oneline 05d5258..HEAD` |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` | `lean-toolchain` (unchanged since `05d5258`) |
| Tau Ceti pin | `6a08df592dbe16c29dca320a9e3ee2425e573d66` (official repo `https://github.com/TauCetiProject/TauCeti` only) | `lake-manifest.json` (unchanged since `05d5258`); `dev/tauceti-integration/prepare_probe.py` `REVIEWED` |
| Mathlib pin | `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52` | `lake-manifest.json` |
| Formalization-tools submodule | `c19148227fb6319e6d88ef0ca6cf79931efba6d0` | `git submodule status` |
| Operator fixture baselines | `5f4dcb1` (original criteria), `484598e` (2026-12-05 additive suite), `8ced998` (2026-12-07 pack), `68297a2` (2026-12-11 frame/legality pack) | `git log`/`git diff` on fixture paths (§2) |

## 2. Fixture integrity (operator-owned; contract §10/§12)

| Check | Command | Result |
|---|---|---|
| `dev/operator_acceptance/` unchanged since operator baseline | `git diff --stat 5f4dcb1 HEAD -- dev/operator_acceptance/` | empty — unchanged |
| `dev/operator_acceptance_20261205/` unchanged since operator commit | `git diff --stat 484598e HEAD -- dev/operator_acceptance_20261205/` | empty — unchanged |
| `dev/operator_acceptance_20261207/` created and untouched | `git diff --stat 8ced998 HEAD -- dev/operator_acceptance_20261207/` | empty — single commit `8ced998` (creation) |
| `dev/operator_acceptance_20261211/` created and untouched | `git diff --stat 68297a2 HEAD -- dev/operator_acceptance_20261211/` | empty — single commit `68297a2` (creation) |
| Fixture worktrees clean | `git status --short dev/operator_acceptance*/` | clean |
| `dev/acceptance_20261210/` check scripts unchanged | `git diff --stat 73971f3 HEAD -- dev/acceptance_20261210/check_obligations.py dev/acceptance_20261210/check_witness_optimizer.py` | empty — both scripts byte-identical since creation `73971f3` |

### Operator fixture sha256 hashes (all four packs; verification contract item 2)

Current worktree hashes (`sha256sum`), each byte-identical to the operator
baseline (`git show <baseline-commit>:<path> | sha256sum` spot-checked for the
pack `run.sh` scripts; whole-pack emptiness above covers every file):

| File | sha256 | Baseline |
|---|---|---|
| `dev/operator_acceptance/DeterministicContract.lean` | `94ce41b0480201eec3caf728fee112ee0f7d67a7b9beb92dbc98089bb51816d3` | `5f4dcb1` ✓ |
| `dev/operator_acceptance/MixedContract.lean` | `ca738abd4cd3cdea3c55f51f43d349f6c4b32107a4845a68b022218d1565c0d5` | `5f4dcb1` ✓ |
| `dev/operator_acceptance/README.md` | `c8a4c7828f450a704c3342c60327dd232ec4f4f49522cf865cdd12e6a93cdfaf` | `5f4dcb1` ✓ |
| `dev/operator_acceptance/baseline-python.log` | `52cc748154bc78d99d665b2e3886b61e2c36871ab0e40dd36b67b1f847837ad4` | `5f4dcb1` ✓ |
| `dev/operator_acceptance/check_semantics.py` | `dd69ac92e174007d99f4ee478f50cc0eed9ddaeca7cdd5b2a012cc05eb238aeb` | `5f4dcb1` ✓ |
| `dev/operator_acceptance/run.sh` | `15013e07b6f0b8a89bd17059e54abfa3979f5dfd860a2e09ff90b3aed891b1ce` | `5f4dcb1` ✓ (hash re-verified at baseline) |
| `dev/operator_acceptance_20261205/baseline.log` | `5479269173378b4d1c6fbe2b6be3dca81fb9089db0d16cdf63547e2d214cc4dd` | `484598e` ✓ |
| `dev/operator_acceptance_20261205/check_remaining.py` | `a152661e4a1b59852bd4054a930239bc29e05256580d62c638501b4a9944e141` | `484598e` ✓ |
| `dev/operator_acceptance_20261205/run.sh` | `d44432663a640b1054f39cce7bbf8b904172752e0c3c93c00b0fe094298d66c2` | `484598e` ✓ (hash re-verified at baseline) |
| `dev/operator_acceptance_20261207/README.md` | `f66e921342bfc4b31577ad04a536477cb26aa45c72e110dbe706948128026967` | `8ced998` ✓ |
| `dev/operator_acceptance_20261207/baseline.log` | `e18b64d360bd2fbb3ff6f696b3edafe240196093ed7beb9a4be76e6b8dccfa18` | `8ced998` ✓ |
| `dev/operator_acceptance_20261207/check_remaining.py` | `11fc7c9069c2fc447b32e5168db75cc6cd197a3f2312efbe3db52796a17451e9` | `8ced998` ✓ |
| `dev/operator_acceptance_20261207/run.sh` | `08ab5eaf1e16c368b7ab7db477ede98b4eac916e55fedda63ea6216d90f16980` | `8ced998` ✓ (hash re-verified at baseline) |
| `dev/operator_acceptance_20261211/FrameContract.lean` | `1a2a4e7e859263389af915121fed358c6645af47ea51f7a7d074a9cb82f6602d` | `68297a2` ✓ |
| `dev/operator_acceptance_20261211/check_frames.py` | `9725cb0cff64d06a39fc37b7202f3a7aa3e12915948d8dea32a19cf161671e69` | `68297a2` ✓ |

Notes recorded for the final assessment:

- The pack `run.sh` scripts run the checkers/consumers but do **not**
  self-verify fixture hashes; integrity rests on the verified git history
  above plus this table (adversarial-audit finding, recorded — the scripts
  are operator-owned and were NOT modified to add self-checks).
- `docs/standards/semantic-acceptance.md` received one agent edit
  (`5943ea7`) separating requirement statements from status claims; the
  substantive requirements (four canonical exports, evidence bar beyond
  consumer compilation) are preserved.
- `dev/acceptance_20261210/`: the two acceptance **check scripts**
  (`check_obligations.py`, `check_witness_optimizer.py`) are byte-identical
  since creation `73971f3` — the hardcoded 5-consumer list never changed.
  The pack's consumers were extended during the repair campaign
  (`db55dfa` biased-history completion; `ec190ec` Dist-site qualification —
  the operator reviewed `ec190ec` and accepted it), and
  `consumers/sequential_bridge.lean` was **added** at `36b58db` exactly as
  the operator directive authorized (a new file; no existing check script or
  consumer list was touched).

## 3. Gates executed at `36b58db` (fresh 2026-12-15 suite; all exit 0)

Two scripted runs, logs captured: `/tmp/gate_verify_pair_r2.log` (targeted
gate + pair certificate) and `/tmp/gates_r2.log` (21-gate batch with section
banners `########## name ##########` + `---- exit=N ----` markers; 21/21 exit
0), plus the canonical aggregator build run before them.

| # | Gate | Command | Result |
|---|---|---|---|
| 1 | Canonical Lean build (pinned Tau Ceti) | `lake build Shufflemath` | exit 0 at `36b58db` (aggregator; only pre-existing linter notes) |
| 2 | Targeted verification gate + optional pair certificate | `./dev/verify_next_phase.sh --pair` | exit 0; ~180-module targeted list rebuilt; `Shufflemath.BernoulliLaplace` + the 2,401-pair native certificate (`dev/BernoulliLaplacePairOptimality.lean`) checked; `Ran 315 tests in 87.269s OK` |
| 3 | Operator acceptance suite (original) | `bash dev/operator_acceptance/run.sh` | exit 0 |
| 4 | Operator acceptance suite (2026-12-05 additive) | `bash dev/operator_acceptance_20261205/run.sh` | exit 0 |
| 5 | Operator acceptance suite (2026-12-07 pack) | `bash dev/operator_acceptance_20261207/run.sh` | exit 0 |
| 6 | Obligation acceptance checks (repair campaign) | `python3 dev/acceptance_20261210/check_obligations.py` | exit 0; `RESULT: all obligation acceptance checks PASS` — all frozen-consumer compiles green |
| 7 | Witness-optimizer acceptance checks | `python3 dev/acceptance_20261210/check_witness_optimizer.py` | exit 0; `RESULT: all witness-optimizer acceptance checks PASS`; P5 exact pins `729313/737280` and `704737/737280` reproduced |
| 8 | Frame/legality checks (2026-12-11 pack) | `python3 dev/operator_acceptance_20261211/check_frames.py` (+ `--lean`) | exit 0 each; `PASS: independent arithmetic and literal allocation event enumeration`; production predicate consumer green |
| 9 | Compiled final typed consumer | `lake env lean dev/final_typed_consumer.lean` | exit 0 at `36b58db` (recompiled against the repaired library; its embedded audit was recorded at row 21 of the 2026-12-10 manifest) |
| 10 | **O1 sequential-bridge consumer (new at `36b58db`)** | `lake env lean dev/acceptance_20261210/consumers/sequential_bridge.lean` | exit 0; the independently specified sequential law equals the history-product law, and the operator's fixture controls are kernel-pinned: collision `25/72`, six deck masses `7/18, 233/1728, 259/1728, 233/1728, 259/1728, 1/24`, exact TV `2/9` |
| 11 | Independent spectral checker A | `python3 dev/tauceti-integration/check_spectrum.py --production` | exit 0 |
| 12 | Independent spectral checker B (signed modes) | `python3 dev/tauceti-integration/check_signed_modes.py` | exit 0 |
| 13 | Remaining-identities oracle | `python3 dev/qwen-hints/2026-12-09/check_remaining_identities.py` | exit 0 |
| 14 | API-edge check | `python3 dev/qwen-hints/2026-12-07-followup/check_api_edges.py` | exit 0 |
| 15 | Tau Ceti import probe (contract item 3) | `lake env lean dev/tauceti-integration/import_probe.lean` | exit 0 |
| 16 | Upstream contribution draft | `lake env lean dev/upstream-contrib/lazy-kernel-mix.lean` | exit 0 |
| 17 | Dependency-upgrade procedure tests | `python3 dev/tauceti-integration/test_prepare_probe.py` | exit 0 |
| 18 | Adversarial falsification suite | `python3 -m unittest tests.test_adversarial_falsification` | exit 0 |
| 19 | Recommendation CLI E2E | `python3 -m experiments.recommend_cli --example 52 --output text` | exit 0 |
| 20 | Mixed-k optimizer E2E | `python3 -m experiments.optimizer_mixed_search --small-example` | exit 0 |
| 21 | Budget optimizer E2E | `python3 -m experiments.optimizer_search 6` | exit 0 |
| 22 | Visualization test suite | `make -C visualizations test` | exit 0; 31 tests (incl. TeX preflight) |

### Visualizations at the final candidate

The `visualizations/` tree is **byte-identical since `05d5258`**
(`git diff --stat 05d5258 HEAD -- visualizations/` empty), so the full fresh
study/glossary renders and exports recorded in the 2026-12-10 manifest (all
commands exit 0 there, with artifact hashes) remain the current render
evidence; the automated 31-test inspection (row 22) re-ran green at `36b58db`,
and the numeric claims in the decks are re-verified by the exact-rational
oracles above (rows 11–13).

### Audits at the final candidate revision

| # | Audit | Method | Result |
|---|---|---|---|
| 23 | End-of-formalization transitive axiom-closure audit | one-shot `lake env lean` probe, `#print axioms` over **111 named headline declarations** (68 baseline + 43 repair-campaign incl. the 9 O1 sequential-bridge declarations); differences-only vs the reviewed 2026-12-10 baseline per AGENTS.md | exit 0; **zero baseline deltas** (102 prior declarations byte-identical vs the `ec190ec` capture), 9 bridge additions **all trio-only** (no `native_decide` at all); no `sorryAx`, no custom axioms. Recorded in `docs/planning/reviews/2026-12-14-final-headline-axiom-closure-repair-campaign.md` |
| 24 | Fresh adversarial semantic audit (repair campaign, 2026-12-14) | read-only fresh-context agent over the repaired surfaces (O1 composition semantics, module-header claims, optimizer statements, dead code) | 1 HIGH, 1 MEDIUM, 2 LOW — **all dispositioned** (§5): HIGH (O1 definitional identity) repaired by the bridge at `36b58db`; MEDIUM (false header promises) fixed; two LOW precision nits recorded without statement changes |

## 4. Semantic-evidence anchors (contract §10)

- First-mode identity + worst-case lower bounds: `experiments/spectral_first_mode.py`
  verified against literal named-card enumeration; independent checker rows 11–12.
- Deterministic-cut headline certificate: `deterministic99MinimalList_cost_and_tv`
  (cost AND TV < 1/1000 from every deterministic start deck; axiom closure =
  trio + the documented Commander physical lineage ×6, identical to the L1
  certificates); immutable operator consumer green (rows 3–5).
- Mixed-size optimizer: `mixed_cost` axiom-free; reject/accept boundaries with
  documented `native_decide` (rows 3–5).
- Repaired arbitrary-pile optimizer (2026-12-11 operator review):
  `genFeasible` enforces the soundness frame and per-step legality; the
  operator's zero-exchange counterexample is rejected
  (`gen_zeroExchange_not_feasible`); witness budget pins reproduced exactly by
  the acceptance checker (row 7).
- Obligations O1–O5 (repair campaign): compiled consumers under
  `dev/acceptance_20261210/consumers/` green (row 6); O1 collision/TV, O2
  correlated cut-first + reference-process connection, O3 minorization, O4
  actual finite fair GSR, O5 balanced periodic control.
- **O1 sequential bridge** (`36b58db`): the multi-pass biased rank law equals
  the law of an independently specified sequential process — `histSeqRankLaw`
  (a `FiniteKernel.apply` iteration of per-pass rank kernels built from the
  production `biasedLabels`, from the identity deck) equals the history-product
  `biasedMultiRankLaw`; the rank-vs-pull orientation identity is proved via
  `biasedLabels_map_precompEquiv`. The typed consumer
  (`consumers/sequential_bridge.lean`, row 10) states the equality with the
  sequential side specified independently, so no shared pushforward can satisfy
  it; the operator's fixture control (N=3, `p₁=(3/4,1/4)`, `p₂=(1/3,2/3)`) is
  cross-checked by an independent exact-rational enumeration performed as a
  session control, and all its values — collision `25/72`, the six ordered-deck
  masses, exact TV `2/9` — are now pinned inside Lean by kernel computation.
- TV-convention bridge: `dist_tv_eq_tvDist_div_two` (bridge, inventory §2).
- Falsification coverage: the independent spectral checkers (rows 11–12) are
  exact named-card oracles independent of the Lean development; the
  2026-12-05 suite (row 4) repairs the historical regressions.
- **Compiled typed consumer** (guide §5): `dev/final_typed_consumer.lean`
  compiles the intended propositions of the operator
  template `dev/qwen-hints/2026-12-07/ConsumerDraft.lean` against the actual
  production exports (rows 9 + §3 of the 2026-12-10 manifest for its full
  theorem list and axiom audit).
  - **Gate wiring decision:** the consumer's `#print axioms` block is
    deliberately NOT wired into `dev/verify_next_phase.sh` — audit output is
    opt-in per AGENTS.md. Its final-revision compile is recorded here (row 9);
    the standalone bridge consumer (row 10) compiles clean with no audit
    block and IS part of the acceptance-batch suite.
  - **"Periodic" positive control (guide §5):** no periodicity theorem exists
    in the compiled library; the periodic/balanced case is a documented
    counterexample scenario. The O5 balanced-periodic obligation
    (`BalancedPeriodic.lean`) is the compiled positive control for periodic
    structure; the arbitrary-pile six-card witness remains the compiled
    positive control for the optimizer.

## 5. Adversarial-audit dispositions

### 2026-12-14 repair-campaign audit (rows 24; full table in the campaign review §5)

- **HIGH — O1 composition identity definitional**: `biasedHistories_comp_pullLaw`
  had both sides as the same history-product pushforward through
  `histPermOfFold` (independently corroborated by the operator's own review).
  **Repaired at `36b58db`** by the sequential bridge (§4); the old identity's
  docstring now states its definitional status honestly and cites the bridge.
- **MEDIUM — false promises in the `BiasedHistories.lean` module header**:
  docstrings advertised a never-implemented deck-side kernel layer.
  **Fixed at `36b58db`**: the headers now describe the implemented
  `histDeckMass` / `histPermOfFold_eq_iff` / `histDeckMass_eq_mass_map` layer.
- **LOW — `gen_zeroExchange_not_feasible` stated at length bound 0** rather
  than the operational 12 (`GeneralOptimizer.lean:1320`): **recorded,
  statement unchanged** — the stated form is the precise regression the
  operator's counterexample demands and the operational rejection follows from
  it; re-stating after the final suite would invalidate pinned evidence for no
  semantic gain.
- **LOW — `oneExchangeCandidate` dead code** with an advertised
  positive-control role (`GeneralOptimizer.lean:1304`): **recorded,
  unchanged** — the role is discharged by `gen_witness_feasible` /
  `gen_sixCard_frame`.

### 2026-12-10 audit (superseded candidate `05d5258`; dispositions preserved)

- **MEDIUM — README stale "still open" claims**: **repaired** (README
  refreshed to the compiled reality; the g9 doc's three research questions are
  the honest residue).
- **MEDIUM — ledger G9 residue lists stale**: **repaired** (both row copies
  aligned with `research-questions-g9.md`).
- **MEDIUM — typed consumer not wired into any gate**: **resolved by
  recording** (row 9 + §4): the non-wiring rationale is documented.
- **LOW — Commander ladder modes 1..4 pinned as anonymous `example`s**:
  **recorded as a limitation** (norm_num pins, oracle-cross-checked; the
  named-theorem pins are the radius pins, trio-only and audited).
- **LOW — scoped `maxHeartbeats` bumps** (`BLRadius.lean:366`,
  `ToySchedule.lean:364/:590`, `SixCardWitness.lean:75`): all
  `set_option ... in` scoped, never global — compliant. No action.
- **LOW — pack `run.sh` scripts do not self-verify hashes**: **recorded**
  (§2 note); integrity rests on verified git history + the 15-hash table,
  which now covers all four packs.
- **LOW — `comparison_table.py` docstring counted "five" families while
  enumerating six**: **repaired** (docstring-only; the 12 tests re-run green).

## 6. Reproduction

From a fresh clone of the official dependencies:

```bash
bash dev/tauceti-integration/bootstrap_deps.sh   # pinned, official-only
lake exe cache get
lake build Shufflemath
lake env lean dev/final_typed_consumer.lean      # typed consumer + opt-in axiom audit
lake env lean dev/acceptance_20261210/consumers/sequential_bridge.lean   # O1 bridge consumer
make test                                        # root canonical suite (Python + visualizations)
./dev/verify_next_phase.sh --pair               # targeted gate + 2,401-pair certificate
bash dev/operator_acceptance/run.sh
bash dev/operator_acceptance_20261205/run.sh
bash dev/operator_acceptance_20261207/run.sh
python3 dev/acceptance_20261210/check_obligations.py
python3 dev/acceptance_20261210/check_witness_optimizer.py
python3 dev/operator_acceptance_20261211/check_frames.py
python3 dev/operator_acceptance_20261211/check_frames.py --lean
python3 dev/tauceti-integration/check_spectrum.py --production
python3 dev/tauceti-integration/check_signed_modes.py
python3 dev/qwen-hints/2026-12-09/check_remaining_identities.py
python3 dev/qwen-hints/2026-12-07-followup/check_api_edges.py
python3 -m unittest tests.test_adversarial_falsification
python3 dev/tauceti-integration/test_prepare_probe.py
lake env lean dev/tauceti-integration/import_probe.lean
python3 -m experiments.recommend_cli --example 52 --output text
python3 -m experiments.optimizer_mixed_search --small-example
python3 -m experiments.optimizer_search 6
lake env lean dev/upstream-contrib/lazy-kernel-mix.lean
# visualization render/export (from visualizations/; tree unchanged since 05d5258):
make study QUALITY=l PDF=1 JOBS=8 RESUME=1
make glossary && make glossary THEME=light
make lint
```

The end-of-formalization axiom-closure probe (§3 row 23) is a one-shot
`/tmp` probe whose 111-declaration list is reproduced in
`docs/planning/reviews/2026-12-14-final-headline-axiom-closure-repair-campaign.md` §4;
run it with `lake env lean <probe>.lean` and capture the output to a file.