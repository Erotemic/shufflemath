#!/usr/bin/env bash
# Run from the target repository root. Script may live in a separate trusted copy.
# A successful run is necessary, not sufficient, for final repository acceptance.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
test -f Shufflemath.lean
printf 'Target revision: '; git rev-parse HEAD
python3 "$here/check_semantics.py"
lake build Shufflemath
for file in DeterministicContract.lean MixedContract.lean; do
    printf '\nOperator Lean consumer: %s\n' "$file"
    # Run the proof consumers from their trusted location. They import the
    # canonical built library, not a test-only replacement implementation.
    log=$(mktemp)
    if ! lake env lean "$here/$file" > "$log" 2>&1; then
        cat "$log"; rm -f "$log"; exit 1
    fi
    cat "$log"
    # Fail on missing proofs; review every printed axiom set separately.
    if grep -Eq 'sorryAx|declaration uses .sorry.' "$log"; then
        rm -f "$log"; echo 'Rejected: placeholder proof dependency' >&2; exit 1
    fi
    rm -f "$log"
done
printf '\nOperator semantic regression/consumer gate passed.\n'
printf 'Still required: complete evidence ledger, full repo gate, axiom review, render/export checks, independent falsification, operator acceptance.\n'
