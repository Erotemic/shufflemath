#!/usr/bin/env bash
# Targeted verification: build + Python tests.
# NOTE: deliberately does NOT run `lake update` — the dependency pin is left
# alone (mutating the lockfile is not a verification step). If you need to
# refresh dependencies, do it explicitly with `lake update` and commit the
# lockfile diff separately.
#
# The finite 2,401-pair native certificate is optional and expensive; use
# `dev/verify_next_phase.sh --pair` to run it. It builds the full target list,
# then runs BernoulliLaplacePairOptimality.lean and the test suite; the pair
# certificate itself is the slow step (native evaluation over 2,401 pairs).
set -euo pipefail

cd "$(dirname "$0")/.."
lake build
python -m unittest discover -s tests -v
