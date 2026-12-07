# Tau Ceti integration kit

Read `docs/planning/proof-strategies/2026-12-05-tauceti-integration.md` first.

- `prepare_probe.py`: reads pinned upstream source metadata from a local Git
  clone, optionally scans historical toolchain/manifest intervals for an exact
  compatible pin, generates an isolated Lake project and records pins, and
  checks the resolved manifest. Does not change production, install software,
  fetch credentials, or run a build.
- `check_spectrum.py`: exact independent named-card spectral oracle, including
  a comparison against the existing production transition evaluator with
  `--production`. Does not certify Lean or change production code.
- `import_probe.lean`: the permanent isolated import probe (verification
  contract item 3) — checks that the seven Tau Ceti declarations production
  code depends on resolve at the pinned revision. Compile with
  `lake env lean dev/tauceti-integration/import_probe.lean`.
- `test_prepare_probe.py`: offline tests of dependency helper against a small
  synthetic Git repository. No network or Lean required.

Run `python3 dev/tauceti-integration/test_prepare_probe.py` and
`python3 dev/tauceti-integration/check_spectrum.py --production` from the root.
The guide describes the actual dependency integration and subsequent proofs.
The operator has reviewed upstream source at the fixed commit and executed
Python checks, but has not compiled Lean or migrated the workspace. Qwen must
compile and validate everything at the selected pin.

## Reproducible dependency bootstrap (operator policy, 2026-12-05)

Shufflemath must be independently reproducible from **public upstream
dependencies**: the official Tau Ceti repository only (no mirrors or local
checkouts), no machine-specific paths, symlinks, or manually copied build
artifacts in the dependency path. Both Mathlib and Tau Ceti publish public
precompiled caches; use them instead of source builds.

One-shot bootstrap (idempotent):

```bash
bash dev/tauceti-integration/bootstrap_deps.sh
```

which performs, from the repository root:

1. **Cache service** (machine config `~/.lake/config.toml`, created only if
   absent, never duplicated):

   ```toml
   [[cache.service]]
   name = "tauceti"
   kind = "s3"
   artifactEndpoint = "https://cache.taucetiproject.org/artifacts"
   revisionEndpoint = "https://cache.taucetiproject.org/revisions"
   ```

2. `lake update` — resolves the pinned graph; the lakefile pins the official
   repository `https://github.com/TauCetiProject/TauCeti` at the reviewed
   commit `6a08df592dbe16c29dca320a9e3ee2425e573d66` (exact-compatible with
   Lean v4.37.0-rc1 and Mathlib `9a422c5`; see `dependency-plan.json`). The
   URL intentionally omits the `.git` suffix: GitHub serves it identically,
   and in credential-proxy environments the `.git` form may be rewritten to
   an unauthorized host.
3. `lake exe cache get` — Mathlib precompiled `.olean`s; never build Mathlib
   from source.
4. `lake cache get --service tauceti --repo TauCetiProject/TauCeti
   --package TauCeti` — Tau Ceti precompiled artifacts. Inspect the output:
   the command can report process-level success while individual large
   artifacts fail transiently (curl broken pipe / exit 55); re-running the
   same command completes the set. If the native mechanism is unavailable for
   a revision, the reviewed pin ships a fallback script:
   `(cd .lake/packages/TauCeti && bash scripts/lake-cache-get.sh .)` — but
   investigate toolchain, revisions, cache availability, and published
   ancestor artifacts before considering source compilation. Compile only
   necessary missing or invalidated modules; never fall back silently to an
   hours-long full dependency build.
5. `lake build Shufflemath` — canonical library against the pinned graph.

Verification after bootstrap:

```bash
lake env lean dev/tauceti-integration/import_probe.lean  # production TauCeti declarations resolve (permanent probe, contract item 3)
lake env lean <import-probe.lean>        # targeted TauCeti imports resolve
bash dev/operator_acceptance/run.sh     # operator consumer gate
./dev/verify_next_phase.sh              # targeted modules + Python suite
```
