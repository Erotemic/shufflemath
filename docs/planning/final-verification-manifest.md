# Final verification manifest — repository-final-completion campaign

Reproducible record of the final acceptance verification for goal
`20261203162023-wiz03m` (contract
`docs/planning/goals/2026-12-03-repository-final-completion.md`, finish plan
`docs/planning/proof-strategies/2026-12-09-finish-after-9181298.md` §5).
Every row lists the exact command run, the observed result, and the evidence
location. **Regenerated 2026-12-10 at the final candidate revision**; this
supersedes the old 2026-12-07 manifest, which predated the epsilon-semantics
documentation (`623cb2f`), the g9 refresh (`b964038`), the ledger witness
recording (`ea7c40d`), and the compiled typed consumer (`05d5258`).

## 1. Revisions and pins

| Item | Value | Verification |
|---|---|---|
| Gate-execution revision | `05d525807271d8f2111e8b3d279c0166f3be0431` — every gate below ran at this revision; the manifest and evidence docs finalize in the immediately following docs commit (no `Shufflemath/**` change since `b964038`) | `git rev-parse HEAD`; `git diff --stat b964038 05d5258 -- Shufflemath/` empty |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` | `lean-toolchain` |
| Tau Ceti pin | `6a08df592dbe16c29dca320a9e3ee2425e573d66` (official repo `https://github.com/TauCetiProject/TauCeti` only) | `lake-manifest.json`; `dev/tauceti-integration/prepare_probe.py` `REVIEWED` |
| Mathlib pin | `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52` | `lake-manifest.json` |
| Formalization-tools submodule | `c19148227fb6319e6d88ef0ca6cf79931efba6d0` | `git submodule status` |
| Operator fixture baselines | `5f4dcb1` (original criteria), `484598e` (2026-12-05 additive suite), `8ced998` (2026-12-07 pack — created there, never modified since) | `git log`/`git diff` on fixture paths (§2) |

## 2. Fixture integrity (operator-owned; contract §10/§12)

| Check | Command | Result |
|---|---|---|
| `dev/operator_acceptance/` unchanged since operator baseline | `git diff --stat 5f4dcb1 HEAD -- dev/operator_acceptance/` | empty — unchanged |
| `dev/operator_acceptance_20261205/` unchanged since operator commit | `git diff --stat 484598e HEAD -- dev/operator_acceptance_20261205/` | empty — unchanged |
| `dev/operator_acceptance_20261207/` created and untouched | `git log --oneline -- dev/operator_acceptance_20261207/` | single commit `8ced998` (creation) |
| Fixture worktree clean | `git status --short dev/operator_acceptance*/` | clean |

### Operator fixture sha256 hashes (all three packs; verification contract item 2)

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

Notes recorded for the final assessment:

- The pack `run.sh` scripts run the checkers/consumers but do **not**
  self-verify fixture hashes; integrity rests on the verified git history
  above plus this table (fresh adversarial-audit finding, recorded — the
  scripts are operator-owned and were NOT modified to add self-checks).
- `docs/standards/semantic-acceptance.md` received one agent edit
  (`5943ea7`) separating requirement statements from status claims; the
  substantive requirements (four canonical exports, evidence bar beyond
  consumer compilation) are preserved.

## 3. Gates executed at `05d5258` (fresh 2026-12-10 suite; all 18 sections exit 0)

Single scripted run, log captured at `/tmp/final_suite_final.log` (section
banners `########## name ##########` + `---- exit=N ----` markers; 18/18
exit 0).

| # | Gate | Command | Result |
|---|---|---|---|
| 1 | Canonical Lean build (pinned Tau Ceti) | `lake build Shufflemath` | exit 0 (aggregator; pre-existing linter warnings only) |
| 2 | Compiled final typed consumer | `lake env lean dev/final_typed_consumer.lean` | exit 0; 18-theorem axiom audit: **all trio-only** (`propext, Classical.choice, Quot.sound`) except `weighted_selection` = trio + `Shufflemath.FiniteDeck.MixedOptimizer.mixedProduction_accept_three_exchanges._native.native_decide.ax_1_1✝` — identical to the production theorem's own closure; **no new admissions** (§4) |
| 3 | Targeted verification gate + optional pair certificate | `./dev/verify_next_phase.sh --pair` | exit 0; targeted module list rebuilt; `Shufflemath.BernoulliLaplace` + the 2,401-pair native certificate (`dev/BernoulliLaplacePairOptimality.lean`) checked; `Ran 315 tests in 92.749s OK`; quality-data interface exercised (exact rational oracles; synthetic records labeled; `worst_case_discrepancy 57/128` at n=6, p=1/2) |
| 4 | Operator acceptance suite (original) | `bash dev/operator_acceptance/run.sh` | exit 0; `Operator semantic regression/consumer gate passed.`; 11 tests OK |
| 5 | Operator acceptance suite (2026-12-05 additive) | `bash dev/operator_acceptance_20261205/run.sh` | exit 0; `Operator semantic regression/consumer gate passed.`; 7 + 11 tests OK |
| 6 | Operator acceptance suite (2026-12-07 pack) | `bash dev/operator_acceptance_20261207/run.sh` | exit 0; `Operator semantic regression/consumer gate passed.`; 10 + 7 + 11 tests OK |
| 7 | Independent spectral checker A | `python3 dev/tauceti-integration/check_spectrum.py --production` | exit 0; `PASS: 566 configurations, 1236 literal transition rows, 3234 matrix entries; exact eigenfunctions, spectral expansions, TV inequalities, mixed-k composition.` Commander nonconstant rho = 1/98; absolute gap = 97/98; modes 1..4 = -1/98, -1/98, 36/112847, 36/112847 |
| 8 | Independent spectral checker B (signed modes) | `python3 dev/tauceti-integration/check_signed_modes.py` | exit 0; `PASS: 566 configurations; 36018 microscopic eigenfunction identities; 3234 macrostate eigenfunction identities; 196 complete common orthogonal bases; all rows reconstructed exactly.` |
| 9 | Remaining-identities oracle | `python3 dev/qwen-hints/2026-12-09/check_remaining_identities.py` | exit 0; PASS (matches the committed identities log: first passing prefix 12; 8191/11796480; 10351/11796480; 54 ops; clumped-word pins; TV 5/12) |
| 10 | API-edge check | `python3 dev/qwen-hints/2026-12-07-followup/check_api_edges.py` | exit 0; 6 tests OK |
| 11 | Tau Ceti import probe (contract item 3) | `lake env lean dev/tauceti-integration/import_probe.lean` | exit 0; all 7 production-dependency declarations resolve |
| 12 | Upstream contribution draft | `lake env lean dev/upstream-contrib/lazy-kernel-mix.lean` | exit 0; zero errors, zero `sorry` (outside the Lake build graph) |
| 13 | Dependency-upgrade procedure tests | `python3 dev/tauceti-integration/test_prepare_probe.py` | exit 0; `OK`; all reviewed dependency pins match the resolved manifest |
| 14 | Recommendation CLI E2E | `python3 -m experiments.recommend_cli --example 52 --output text` | exit 0; honest caveats rendered (no fabricated measurements) |
| 15 | Mixed-k optimizer E2E | `python3 -m experiments.optimizer_mixed_search --small-example` | exit 0; scenario-preference comparison emitted |
| 16 | Budget optimizer E2E | `python3 -m experiments.optimizer_search 6` | exit 0; certificate-framework output |
| 17 | Adversarial falsification suite | `python3 -m unittest tests.test_adversarial_falsification` | exit 0; `Ran 4 tests OK` (independent exact hypergeometric enumeration; worst-case-lower-bound defect class actively hunted, no violation) |
| 18 | Root canonical test entry point | `make test` | exit 0; `Ran 315 tests in 122.970s OK` + visualization `31 passed in 4.35s` |

### Visualization render/export/inspection at the final candidate (guide §5 "original render/export/inspection commands")

Run in parallel with the suite; log at `/tmp/final_viz_render.log`; all
commands exit 0.

| # | Command | Result |
|---|---|---|
| 19 | `make study QUALITY=l PDF=1 JOBS=6 RESUME=1` (from `visualizations/`) | exit 0. The resume guard re-validates every cached scene against current source/resolution/frame-rate; the cache did not validate, so **all 155 study scenes re-rendered fresh** at 480p15 and the HTML + PDF + handout exports were regenerated — a full fresh render, not a cache reuse |
| 20 | `make glossary` (dark) and `make glossary THEME=light`; `make lint` | exit 0 each; 6 glossary scenes re-rendered + exported per theme; lint clean |

Fresh artifacts (gitignored by design; hashes recorded as evidence):
`renders/shufflemath-study.html` `b2c2d88f91ea8df7ff797115e190d2180f16dedc0201b16d125767cf0409df53`,
`renders/shufflemath-study.pdf` `9333b1dd8e4a5bf2d533382cde42ff63da8283bd0af535a247e4c2ed092835db`,
`renders/shufflemath-study.handout.pdf` `df27e12598a707a6afd26bbef474e1b997761a67fd70bc1804af3533f741ed22`,
`renders/shufflemath-glossary.html` `5b623dc091b9751d814f1cd4333d87107cbbbe05787ec543f8aa7e220ebd9a4b`,
`renders/shufflemath-glossary.pdf` `fa47f0061c17f03d26538f06235c61cd0819e4e4fda3e71170e3447ed9ae5976`,
`renders/shufflemath-glossary.handout.pdf` `107e5bd90240107f37348fdd771f5a88c4659f456a434714553a9b952fc90d3b`,
`renders/shufflemath-glossary-light.html` `002a6b50dacc2b3155b5d75ab58a988dd5141953abfc157b014c7882b5ce6939`,
`renders/shufflemath-glossary-light.pdf` `261ddc00873310f38257af32df419b61bf1cb6af20b0db64a9376f22bd15dddb`,
`renders/shufflemath-glossary-light.handout.pdf` `5a8f7baf0a37d0b0c5d10e27f5f54f317cda7335d6ee359c4708778330253650`.
155 per-scene metadata JSONs in `slides-shufflemath-study/`; 627 MP4s under
`visualizations/media/`. Slide inspection: the 31-test visualization suite
(row 18, incl. the TeX preflight) is the automated inspection; numeric claims
in the decks were re-verified independently by the exact-rational oracles
(rows 7–9) and the adversarial audit (row 21).

### Audits at the final candidate revision

| # | Audit | Method | Result |
|---|---|---|---|
| 21 | End-of-formalization transitive axiom-closure audit | one-shot `lake env lean` probe, `#print axioms` over 68 named headline declarations (44 baseline + 24 new headline layer); differences-only vs the reviewed 2026-11-29 baseline per AGENTS.md | exit 0; **zero baseline deltas**; no `sorryAx`, no custom axioms; every non-trio dependency is a documented closed-scalar `native_decide` family. Recorded in `docs/planning/reviews/2026-12-10-final-headline-axiom-closure.md` |
| 22 | Fresh adversarial semantic audit | read-only fresh-context agent over all high-risk semantic/executable surfaces (epsilon conventions, witness statements vs doc claims, mixed-vs-spectral family distinction, placeholder/weakening scan, fixture integrity, oracle non-tautology) | **0 HIGH findings**; 3 MEDIUM (README staleness — repaired; ledger G9 residue staleness — repaired; typed-consumer gate wiring — resolved by recording, §4) and 4 LOW (§5) |

## 4. Semantic-evidence anchors (contract §10)

- First-mode identity + worst-case lower bounds: `experiments/spectral_first_mode.py`
  verified against literal named-card enumeration; independent checker rows 7–8.
- Deterministic-cut headline certificate: `deterministic99MinimalList_cost_and_tv`
  (cost AND TV < 1/1000 from every deterministic start deck; axiom closure =
  trio + the documented Commander physical lineage ×6, identical to the L1
  certificates); immutable operator consumer green (rows 4–6).
- Mixed-size optimizer: `mixed_cost` axiom-free; reject/accept boundaries with
  documented `native_decide` (rows 4–6).
- TV-convention bridge: `dist_tv_eq_tvDist_div_two` (bridge, inventory §2).
- Falsification coverage: the independent spectral checkers (rows 7–8) are
  exact named-card oracles independent of the Lean development; the
  2026-12-05 suite (row 5) repairs the historical regressions.
- **Compiled typed consumer** (guide §5): `dev/final_typed_consumer.lean`
  (commit `05d5258`) compiles the intended propositions of the operator
  template `dev/qwen-hints/2026-12-07/ConsumerDraft.lean` against the actual
  production exports: the actual basis `blProjectedModeBasis` with family
  equality to the independent reference mode `refMode` (proof-irrelevance
  bridge), the List-fold reference radius `refRho` proved equal to the
  Finset-fold `blSpectralRadius`, both exact TV bounds, all-start literal-list
  mixed soundness + unit cost, weighted selection, the named radius pins
  (eight-card 1/6, Commander 1/98), the R1 `fiber_cut_reset` correspondence,
  and the arbitrary-pile six-card positive control. Axiom audit (row 2): all
  trio-only except `weighted_selection`, which inherits exactly the production
  `mixedProduction_accept_three_exchanges` `native_decide` — verified
  identical, **no new admissions**.
  - **Gate wiring decision (audit finding):** the consumer is deliberately
    NOT wired into `dev/verify_next_phase.sh` — its `#print axioms` block is
    an opt-in audit module per AGENTS.md ("keep audit modules opt-in", raw
    axiom output captured rather than flooding stdout). Its final-revision
    compile + audit is recorded here (row 2) and in the ledger GATE-FINAL row.
  - **"Periodic" positive control (guide §5):** no periodicity theorem exists
    in the compiled library; the periodic/balanced case is a documented
    counterexample scenario (ledger 2026-12-07; strategy note 2026-11-20 — a
    full exchange at N=4, m=2, k=2 creates disconnected two-cycles). This is
    recorded honestly in the consumer docstring; nothing is fabricated. The
    compiled positive control is the arbitrary-pile six-card witness.

## 5. Fresh adversarial audit disposition (row 22)

- **MEDIUM — README stale "still open" claims** (contradicted the compiled
  results and the g9 doc the README cites): **repaired** — README refreshed to
  the compiled reality (higher-mode identification resolved; spectral radius +
  pins; dominance refuted by the 8-card counterexample; worst-case mixing time
  bounded from both sides; residue = the three g9 research questions).
- **MEDIUM — ledger G9 residue lists stale** (two identical row copies listed
  "spectral-gap/ladder-dominance theorem, mixing-time lower bounds" as open):
  **repaired** — both copies aligned with `research-questions-g9.md`.
- **MEDIUM — typed consumer not wired into any gate**: **resolved by
  recording** (rows 2 + §4): final-revision compile and axiom audit recorded
  here; the deliberate non-wiring rationale is documented.
- **LOW — Commander ladder modes 1..4 pinned as anonymous `example`s**
  (norm_num + `Nat.choose_eq_factorial_div_factorial`, no `native_decide`,
  oracle-cross-checked) rather than named theorems: **recorded as a
  limitation**. The named-theorem pins are the radius pins
  (`blSpectralRadius_eight_pin`, `blSpectralRadius_commander_pin`, trio-only,
  audited); a library edit to name the ladder entries after the suite ran
  would move the final candidate and invalidate this manifest's evidence for
  no semantic gain.
- **LOW — scoped `maxHeartbeats` bumps** (`BLRadius.lean:366`,
  `ToySchedule.lean:364/:590`, `SixCardWitness.lean:75`): all
  `set_option ... in` scoped, never global — compliant with AGENTS.md. No
  action.
- **LOW — pack `run.sh` scripts do not self-verify hashes**: **recorded**
  (§2 note); integrity rests on verified git history + the 13-hash table,
  which now covers all three packs including `20261207`.
- **LOW — `comparison_table.py` docstring counted "five" families while
  enumerating six**: **repaired** (docstring-only; the 12 tests in
  `tests/test_comparison_table.py` re-run green after the edit).

## 6. Reproduction

From a fresh clone of the official dependencies:

```bash
bash dev/tauceti-integration/bootstrap_deps.sh   # pinned, official-only
lake exe cache get
lake build Shufflemath
lake env lean dev/final_typed_consumer.lean      # typed consumer + opt-in axiom audit
make test                                        # root canonical suite (Python + visualizations)
./dev/verify_next_phase.sh --pair               # targeted gate + 2,401-pair certificate
bash dev/operator_acceptance/run.sh
bash dev/operator_acceptance_20261205/run.sh
bash dev/operator_acceptance_20261207/run.sh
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
# visualization render/export (from visualizations/):
make study QUALITY=l PDF=1 JOBS=8 RESUME=1
make glossary && make glossary THEME=light
make lint
```

The end-of-formalization axiom-closure probe (§3 row 21) is a one-shot
`/tmp` probe whose 68-declaration list is reproduced in
`docs/planning/reviews/2026-12-10-final-headline-axiom-closure.md` §4; run it
with `lake env lean <probe>.lean` and capture the output to a file.