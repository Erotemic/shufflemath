#!/usr/bin/env bash
# Additive gate. Run from repository root. Never edit prior operator packs.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
python3 "$here/check_remaining.py"
bash dev/operator_acceptance_20261205/run.sh
python3 dev/tauceti-integration/check_spectrum.py --production
python3 dev/tauceti-integration/check_signed_modes.py
lake env lean dev/tauceti-integration/import_probe.lean
printf '\nKnown-regression gates pass. Remaining theorem consumers and full acceptance are mandatory.\n'
