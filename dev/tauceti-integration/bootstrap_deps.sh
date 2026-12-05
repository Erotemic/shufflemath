#!/usr/bin/env bash
# Reproducible Tau Ceti dependency bootstrap for Shufflemath.
#
# Official repository only (https://github.com/TauCetiProject/TauCeti), pinned
# in `lakefile.lean` to the reviewed commit; public precompiled caches for both
# Mathlib and Tau Ceti; no local checkouts, machine-specific paths, symlinks,
# or manually copied build artifacts anywhere in the dependency path.
#
# Idempotent: safe to re-run; recovers transient cache-download failures.
# Run from anywhere; resolves the repository root itself.
set -euo pipefail

root=$(git -C "$(dirname "$0")/../.." rev-parse --show-toplevel)
cd "$root"

# 1. Tau Ceti cache service in the machine-level Lake config
#    (~/.lake/config.toml). Preserves existing configuration; never duplicates
#    the entry. Official downstream instructions:
#    https://taucetiproject.org/index.html
cfg="${LAKE_CONFIG:-$HOME/.lake/config.toml}"
mkdir -p "$(dirname "$cfg")"
touch "$cfg"
if ! grep -q 'name = "tauceti"' "$cfg"; then
  cat >>"$cfg" <<'EOF'

# Tau Ceti public precompiled-artifact cache service
# (official downstream instructions: https://taucetiproject.org/index.html)
[[cache.service]]
name = "tauceti"
kind = "s3"
artifactEndpoint = "https://cache.taucetiproject.org/artifacts"
revisionEndpoint = "https://cache.taucetiproject.org/revisions"
EOF
  echo "bootstrap: added tauceti cache service to $cfg"
else
  echo "bootstrap: tauceti cache service already configured in $cfg"
fi

# 2. Resolve the pinned dependency graph (official TauCetiProject URL).
lake update

# 3. Mathlib precompiled artifacts. Never build Mathlib from source.
lake exe cache get

# 4. Tau Ceti precompiled artifacts. The public cache can drop large transfers
#    transiently (curl broken pipe); re-running the same command resumes and
#    completes the download set.
if ! lake cache get --service tauceti --repo TauCetiProject/TauCeti --package TauCeti; then
  echo "bootstrap: cache get reported failures; retrying once"
  lake cache get --service tauceti --repo TauCetiProject/TauCeti --package TauCeti
fi

# 5. Canonical library against the pinned dependencies.
lake build Shufflemath

echo "bootstrap complete: official TauCeti pin resolved, public caches applied, library built"