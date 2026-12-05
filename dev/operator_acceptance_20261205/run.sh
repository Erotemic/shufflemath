#!/usr/bin/env bash
# Additive operator gate, not a replacement for the original gate.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
python3 "$here/check_remaining.py"
bash dev/operator_acceptance/run.sh
