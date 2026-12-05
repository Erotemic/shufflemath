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
- `test_prepare_probe.py`: offline tests of dependency helper against a small
  synthetic Git repository. No network or Lean required.

Run `python3 dev/tauceti-integration/test_prepare_probe.py` and
`python3 dev/tauceti-integration/check_spectrum.py --production` from the root.
The guide describes the actual dependency integration and subsequent proofs.
The operator has reviewed upstream source at the fixed commit and executed
Python checks, but has not compiled Lean or migrated the workspace. Qwen must
compile and validate everything at the selected pin.
