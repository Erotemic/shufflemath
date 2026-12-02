#!/usr/bin/env bash
# Run as the agent user. Installation and configuration are intentionally separate.
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
# shellcheck source=versions.env
source "$here/versions.env"
export PATH="$PATH:$HOME/.local/bin:$HOME/.cargo/bin:$HOME/.elan/bin"
export PI_CODING_AGENT_DIR="${PI_CODING_AGENT_DIR:-$HOME/.pi/agent}"

usage() {
    cat <<'EOF'
Usage: setup.sh COMMAND
  inventory      Record versions and package declarations (no upgrades)
  install-base   Fresh agent VM: install missing Pi, Context Mode, GLLA
  install-tools  Install missing pinned LeanCTX engine and Pi package; cache Lean LSP
  configure      Merge additive settings, opt into telemetry, register global Lean LSP
  verify         Check configuration, tool versions, doctor, MCP connectivity
  all            install-tools + configure + verify (existing Inkling installation)
  selftest       Run local configuration merge tests (no real host changes)
EOF
}

require() {
    local cmd
    for cmd in "$@"; do
        if ! command -v "$cmd" >/dev/null 2>&1; then
            printf 'Missing prerequisite: %s\n' "$cmd" >&2
            return 1
        fi
    done
}

# Avoid reading project packages or activating untrusted repo resources during
# global package installs/listing. In particular do not run lean-ctx init in a repo.
in_neutral_dir() (
    local tmp
    tmp="$(mktemp -d)"
    trap 'rm -rf -- "$tmp"' EXIT
    cd -- "$tmp"
    "$@"
)

install_pi_package_if_missing() {
    local name="$1" version="$2" packages
    packages="$(in_neutral_dir pi list)"
    if grep -Fq -- "$name" <<< "$packages"; then
        printf 'Preserving existing Pi package: %s (check inventory for exact version)\n' "$name"
    else
        in_neutral_dir pi install "npm:${name}@${version}"
    fi
}

install_base() {
    require node npm python3 git
    # Pi 1.5.2 needs Node >=22.19; do not upgrade Node automatically.
    node -e 'const [a,b]=process.versions.node.split(".").map(Number); if (a<22 || (a===22 && b<19)) { console.error("Pi requires Node >=22.19"); process.exit(1); }'
    if ! command -v pi >/dev/null 2>&1; then
        npm install --global --prefix "$HOME/.local" --ignore-scripts \
            "@earendil-works/pi-coding-agent@$INKLING_PI_VERSION"
    else
        printf 'Preserving existing Pi: %s\n' "$(pi --version)"
    fi
    require pi
    install_pi_package_if_missing context-mode "$INKLING_CONTEXT_MODE_VERSION"
    install_pi_package_if_missing pi-goal-list-loop-audit "$INKLING_GLLA_VERSION"
    printf '%s\n' 'Base packages installed/preserved. Configure provider authentication and GLLA auditor settings inside Pi; see README.md.'
}

install_leanctx_source() (
    # Reproduce the observed source build, not an arbitrary newer release.
    require cargo git
    local tmp
    tmp="$(mktemp -d)"
    trap 'rm -rf -- "$tmp"' EXIT
    git -C "$tmp" init -q
    git -C "$tmp" fetch --depth=1 https://github.com/yvgude/lean-ctx.git "$INKLING_LEANCTX_REV"
    git -C "$tmp" checkout -q --detach FETCH_HEAD
    test "$(git -C "$tmp" rev-parse HEAD)" = "$INKLING_LEANCTX_REV"
    cargo install --locked --path "$tmp/rust/crates/lean-ctx" --root "$HOME/.cargo"
)

install_tools() {
    require pi uvx python3
    if ! command -v lean-ctx >/dev/null 2>&1; then
        install_leanctx_source
    else
        printf 'Preserving existing LeanCTX: %s\n' "$(lean-ctx --version)"
    fi
    require lean-ctx
    install_pi_package_if_missing pi-lean-ctx "$INKLING_PI_LEANCTX_VERSION"
    uvx "lean-lsp-mcp==$INKLING_LEAN_LSP_VERSION" --version
}

configure_stack() {
    require pi lean-ctx uvx python3
    local state=0
    python3 "$here/configure.py" mcp-state || state=$?
    case "$state" in
        0) ;; # Keep an already matching registration (and any extra fields).
        3) pi mcp add lean-lsp -- uvx "lean-lsp-mcp==$INKLING_LEAN_LSP_VERSION" ;;
        *) return "$state" ;;
    esac
    python3 "$here/configure.py" mcp-state
    python3 "$here/configure.py" apply
    # Explicit user opt-in: contribute pseudonymous usage counts.
    lean-ctx telemetry on
    lean-ctx telemetry status
    printf '%s\n' 'Configuration applied. Reload the existing Pi session once at a safe checkpoint; do not start a duplicate active goal.'
}

verify_stack() {
    require pi lean-ctx uvx python3
    python3 "$here/configure.py" check
    python3 "$here/configure.py" mcp-state
    printf 'Pi: '; pi --version
    printf 'LeanCTX: '; lean-ctx --version
    uvx "lean-lsp-mcp==$INKLING_LEAN_LSP_VERSION" --version
    lean-ctx telemetry status
    lean-ctx doctor
    local listing
    listing="$(pi mcp list)"
    printf '%s\n' "$listing"
    if ! grep -Eq 'lean-lsp: connected' <<< "$listing"; then
        printf '%s\n' 'Lean LSP connection not confirmed; inspect pi mcp list output.' >&2
        return 1
    fi
    printf '%s\n' 'CLI checks complete. Still perform the in-session smoke test in docs/standards/inkling-tooling.md.'
}

inventory() {
    printf 'Pi agent dir: %s\n' "$PI_CODING_AGENT_DIR"
    local cmd
    for cmd in pi node npm python3 uv cargo lean-ctx lake lean; do
        if command -v "$cmd" >/dev/null 2>&1; then
            printf '%s: ' "$cmd"
            "$cmd" --version || true
        else
            printf '%s: not on PATH\n' "$cmd"
        fi
    done
    if command -v pi >/dev/null 2>&1; then
        printf '\nGlobal Pi package declarations:\n'
        in_neutral_dir pi list || true
    fi
    if command -v npm >/dev/null 2>&1; then
        printf '\nPi npm installation inventory (if using the standard npm prefix):\n'
        npm ls --prefix "$PI_CODING_AGENT_DIR/npm" --depth=0 || true
        printf '\nGlobal npm installation inventory:\n'
        npm ls --global --depth=0 || true
    fi
    if command -v cargo >/dev/null 2>&1; then
        printf '\nCargo install receipts:\n'
        cargo install --list || true
    fi
    printf '\nCheck /lean-ctx, ctx_stats, /glla version inside Pi for effective versions. Review this output before sharing; local paths may be present.\n'
}

case "${1:-help}" in
    help|-h|--help) usage ;;
    selftest) PYTHONDONTWRITEBYTECODE=1 python3 "$here/test_configure.py" ;;
    *)
        if [ "$(id -u)" -eq 0 ]; then
            printf '%s\n' 'Run as the target agent user, not root.' >&2
            exit 1
        fi
        case "$1" in
            inventory) inventory ;;
            install-base) install_base ;;
            install-tools) install_tools ;;
            configure) configure_stack ;;
            verify) verify_stack ;;
            all) install_tools; configure_stack; verify_stack ;;
            *) usage >&2; exit 2 ;;
        esac
        ;;
esac
