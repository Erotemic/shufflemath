# Inkling tooling setup (Pi on AIVM)

This directory records the agent tooling established on the AIVM Linux VM on
2026-12-02, while finishing Shufflemath. It is intended to be copied into the
AIVM provisioning repository eventually. The setup is user-level and is not a
Shufflemath runtime dependency. It does not install model credentials or migrate
an active goal. Keep the Lean version and Mathlib dependencies controlled by the
project's `lean-toolchain` and Lake manifests, independently of agent tooling.

## 1. Configure the working Inkling VM

Run as the `agent` user, in the existing project or in a neutral directory.
Review the scripts and third-party package sources first. The scripts do not
require sudo. Prefer a safe checkpoint in the active agent before reloading.

```bash
cd ~/code/shufflemath
dev/inkling-setup/setup.sh inventory
dev/inkling-setup/setup.sh configure
dev/inkling-setup/setup.sh verify
```

`configure` assumes Pi, LeanCTX, its Pi package, and `uvx` are already installed.
It merges the known-good settings, preserves unrelated JSON keys, opts into
LeanCTX telemetry, and registers the pinned Lean LSP server globally only if
it is absent. A conflicting existing server entry is an explicit error, not an
implicit overwrite. An already matching registration is left alone. The script
is safe to run again. `verify` deliberately runs real connectivity checks and
may start MCP subprocesses; it does not start an agent or a goal.

In the existing Pi session, at a safe point, run `/reload`, then `/lean-ctx` and
`/mcp`. See [the tool-use policy and in-session smoke test](../../docs/standards/inkling-tooling.md).
Do not launch a second session that automatically owns the same active goal.

If LeanCTX has not been installed yet but the Pi/GLLA/Context Mode stack already
exists, use:

```bash
dev/inkling-setup/setup.sh all
```

`all` runs `install-tools`, `configure`, and `verify`. It does not install or
update the existing Pi, GLLA, or Context Mode stack.

## 2. Fresh VM provisioning

Start with your ordinary AIVM account and its provider/login configuration. The
scripts assume these prerequisites are on PATH: `bash`, Python 3, `git`, `node`
(22.19+ for the pinned Pi), `npm`, `uvx`, and `cargo`/a suitable Rust toolchain
for building LeanCTX. A C toolchain and CMake may be required by Rust dependencies.
Install Lean through the project's normal elan/Lake setup. Do not use a newer
Lean toolchain merely because the agent package was updated.

```bash
dev/inkling-setup/setup.sh selftest
dev/inkling-setup/setup.sh install-base
dev/inkling-setup/setup.sh all
```

`install-base` installs missing Pi, Context Mode, and GLLA packages; `install-tools`
installs missing LeanCTX components and warms the exact Lean LSP package in the
uv cache. Both preserve already-installed tools rather than upgrading them. Pi
package installations run in a temporary neutral directory and are global for
the agent user. The LeanCTX engine is built from the exact observed upstream
source commit, using `cargo install --locked --path rust/crates/lean-ctx` in a
temporary checkout. No clone or generated binary is left in Shufflemath.

The pinned npm package install commands are equivalent to these manual steps
(on a fresh VM, after inspecting the version targets in `versions.env`):

```bash
# Only install if Pi is missing. Keep your normal AIVM installation if present.
npm install --global --prefix "$HOME/.local" --ignore-scripts \
    @earendil-works/pi-coding-agent@1.5.2
export PATH="$PATH:$HOME/.local/bin:$HOME/.cargo/bin:$HOME/.elan/bin"
pi install npm:context-mode@1.0.169
pi install npm:pi-goal-list-loop-audit@0.40.1
# Install LeanCTX engine using setup.sh install-tools (pinned source build).
# That script also installs npm:pi-lean-ctx@3.12.10 if not already present.
uvx lean-lsp-mcp==0.33.0 --version
```

Do not automatically install a second Context Mode MCP server alongside its
working Pi extension: test the native `ctx_*` tools first. If the historical
Context Mode npm version needs a separate CLI/server or is unavailable, consult
that version's installation instructions or reproduce the working checkout
recorded by `pi list`. Do not silently substitute a newer major release.

For a new Pi account, use `/login` or the existing AIVM provider setup, then
configure the GLLA auditor (via `/glla` in Pi). A detached auditor must have a
model/provider it can authenticate to independently; do not assume an
extension-only provider will be available to the detached worker. Verify the
base stack in an idle or disposable project before activating a real campaign.
This script neither provisions secrets nor copies auth, session, memory or
`.pi-glla` state. Never commit those files as part of tooling provisioning.

## 3. Version targets and evidence

| Component | Target | Evidence / status |
|---|---|---|
| Pi | 1.5.2 | Observed on the working VM |
| Context Mode | 1.0.169 | Observed in diagnostic; no major-version upgrade |
| GLLA (`pi-goal-list-loop-audit`) | 0.40.1 | Previously observed campaign version; reconfirm current version |
| LeanCTX engine | 3.12.10 | Observed source build, `6bc616005d0c701eba8c7ed968127eef6411538b` |
| `pi-lean-ctx` | 3.12.10 | Version declared at the matching upstream source commit; actual installed npm version not printed |
| Lean LSP MCP | 0.33.0 | Observed package version and 22-tool global server connection |

The source commit was resolved from the abbreviated hash printed by
`lean-ctx doctor`. The `pi-lean-ctx` version in `versions.env` is the matching
upstream target, not a claim that the unversioned installation selected that
exact npm release. GLLA's currently active version also needs recapture.
The provisioning commands for a fresh machine are not a claim that this whole
stack was installed from scratch and tested at those pins.

Capture the working VM's actual versions before standardizing a VM image:

```bash
dev/inkling-setup/setup.sh inventory
pi list
```

Use `/glla version`, `ctx_stats`, and `/lean-ctx` inside Pi to cross-check
reported versions and loaded extensions. `inventory` tries the standard Pi npm
prefix and global npm inventory; if the package was installed from git or a
local checkout, inspect its actual `package.json` and Git revision instead.
Avoid committing private paths, provider credentials, or full session logs.
Record the confirmed pins in `versions.env` or the AIVM equivalent.

The pins are environment-overridable (for example `INKLING_GLLA_VERSION=...`),
so changing a target is deliberate. Existing installations are preserved even
when they differ from those targets. These are top-level version pins, not a
fully hermetic lock of the VM, npm and uv transitive dependency graphs.

## 4. Configuration and rationale

The default Pi agent directory is `~/.pi/agent`; the scripts respect
`PI_CODING_AGENT_DIR` if explicitly set. The managed extension configuration is
`extensions/pi-lean-ctx/config.json` under that directory.

```json
{
  "env": {
    "LEAN_CTX_COMPRESSION_LEVEL": "lite",
    "LEAN_CTX_SAVINGS_FOOTER": "never"
  },
  "routeShell": false,
  "mode": "additive",
  "enableMcp": true,
  "toolProfile": "lean",
  "toolPrefix": "lc_"
}
```

Other configuration fields and environment keys are retained. Explicit process
environment variables can override file settings; check `/lean-ctx` if the
observed values differ. The `lc_` prefix applies to dynamically registered
bridge tools; the core LeanCTX tools retain names such as `ctx_read`. Context
Mode's `ctx_search` and LeanCTX's `lc_ctx_search` remain distinct. Native Pi
`read`, `bash`, `edit`, and `write` remain available. The lean tool profile keeps
schema overhead lower than promoting every MCP tool individually.

Telemetry is deliberately **on**, per the operator's preference to contribute
usage statistics. Inspect the effective status and payload with:

```bash
lean-ctx telemetry status
lean-ctx telemetry show
```

The engine describes its telemetry as pseudonymous usage counts. Opting in does
not authorize session publication, provider request interception, or other
services. No proxy, daemon, systemd linger, global shell hooks, or project trust
policy change is needed for this setup. Do not run `lean-ctx setup`, `doctor
--fix`, `wrap`, or `init --agent pi` as part of every provisioning run: they may
change additional host settings or repository instructions. Installing the Pi
package directly and merging the configuration avoids that side effect.

## 5. Lean LSP MCP registration

The tested command was:

```bash
pi mcp add lean-lsp -- uvx lean-lsp-mcp==0.33.0
pi mcp list
```

Pi writes the user-level server entry to `~/.pi/agent/mcp.json` (or the custom
agent directory). The expected entry, not an instruction to replace the entire
file, is:

```json
{
  "mcpServers": {
    "lean-lsp": {
      "command": "uvx",
      "args": ["lean-lsp-mcp==0.33.0"]
    }
  }
}
```

The working transcript reports `lean-lsp: connected, 22 tools (codemode, global)`.
The stdio transport can infer/switch projects; no fixed project root is baked
into global registration. For an unusual project layout, diagnose using the
server's project-path option or pass `LEAN_PROJECT_PATH` for a project-specific
server instance. A connected server alone is not proof that its LSP session has
successfully elaborated the actual project. Use the smoke test.

### Trust warning and duplicate local registration

A project-local `.pi/mcp.json` is ignored by Pi when the project is untrusted.
The global registration avoids that specific problem. The warning may remain
even when the global server works. If an earlier local `lean-lsp` entry exists,
remove only that entry (from the correct checkout):

```bash
pi mcp remove lean-lsp --local
pi mcp list
```

Inspect the local file first; do not delete other project MCP entries or change
trust policy. Paths such as `/home/agent/code/shufflemath` and
`/home/joncrall/code/shufflemath` may resolve to the same checkout; `pwd -P` and
`git rev-parse --show-toplevel` identify the actual location. On the tested VM,
Pi printed the latter canonical path. Do not globally approve arbitrary project
resources merely to configure Lean LSP.

### Updating a deliberate server pin

If `configure` reports an existing conflicting global `lean-lsp` entry, inspect
its command/arguments and any custom environment settings privately. Preserve
needed fields. If replacement is intended, update the registration explicitly:

```bash
pi mcp add lean-lsp -- uvx lean-lsp-mcp==0.33.0
```

For a newer version, change `versions.env` and the explicit registration together,
then rerun the smoke test. A deliberate existing custom server is not overwritten
by our configuration helper.

## 6. Troubleshooting and safe iteration

- `lean-ctx doctor` passing checks does not establish in-session operation.
  `/lean-ctx` should report additive mode, embedded bridge connected, prefix
  `lc_`, and the lean profile. The observed successful session registered 10
  bridge tools; the count may differ with versions.
- If `bash` is missing, inspect effective `routeShell` and `mode` and check for
  environment overrides. Avoid forcing LeanCTX's replace mode.
- If two tools have similar names, use the exact registered name. `ctx_search`
  is Context Mode's indexed memory; `lc_ctx_search` is LeanCTX's MCP search.
  Recover an archived LeanCTX result using its own `lc_ctx_call`/`ctx_expand`
  mechanism, not Context Mode's session index.
- If `lean-lsp` is absent in-session but `pi mcp list` shows it connected, reload
  at a safe checkpoint and check Pi's tool discovery/Code Mode. Do not assume
  all 22 schemas are directly visible as ordinary tools.
- For bad Lean diagnostics, check project root, elan/Lake version, compiled
  imports, and exact file/line. Refresh/restart the LSP if stale. Use `lake env
  lean <file>` as a targeted check and the project's canonical build/verification
  path for acceptance. Do not treat an editor diagnostic or a tool's summary as
  a replacement for compilation.
- For another repetition stall, inspect the exact proof state, make a concrete
  tool call, try a materially different proof or a small scratch lemma. Do not
  repeatedly execute unchanged tactics against unchanged goals.
- Keep Context Mode v1.0.169 while validating this baseline. Treat its v2 upgrade
  as a separate experiment; no mass update of Pi extensions mid-goal.
- If optional daemon, linger, proxy, Claude/Codex or other LSP diagnostics warn,
  do not repair unrelated integrations. They are not requirements for this stack.
- To revert only the integration, remove the global Lean LSP registration with
  `pi mcp remove lean-lsp` and restore the prior LeanCTX config from your own
  backup if desired. Do not run a full LeanCTX uninstall (which may remove its
  stores), purge Context Mode, or remove GLLA state merely to troubleshoot.

## 7. Verification and performance measurements

Run `setup.sh selftest` to check the config merge without touching the real host.
Run `setup.sh verify` and the in-session smoke test on the intended VM. Keep
installation and verification separate from the active mathematical goal.

A useful comparison should control for the model, context settings, task,
initial source state and acceptance criterion. Compare actual provider input and
output tokens (including cached input where available), elapsed time, tool calls,
compactions and accepted results. For theorem proving, count only genuinely
compiled and semantically accepted results. LeanCTX's reported compression
ratio for a file is a diagnostic, not an estimate of theorem success or billing.
A failed task with a small context is not a successful efficiency improvement.

## References

- Pi package management: https://docs.pi.dev/latest/packages
- Pi source and installation: https://github.com/earendil-works/pi
- Context Mode: https://github.com/mksglu/context-mode
- GLLA: https://github.com/DraconDev/pi-goal-list-loop-audit
- LeanCTX source baseline: https://github.com/yvgude/lean-ctx/commit/6bc616005d0c701eba8c7ed968127eef6411538b
- LeanCTX Pi extension at that source revision: https://github.com/yvgude/lean-ctx/tree/6bc616005d0c701eba8c7ed968127eef6411538b/packages/pi-lean-ctx
- Pi extension docs: https://pi.dev/packages/pi-lean-ctx
- Lean LSP MCP version: https://pypi.org/project/lean-lsp-mcp/0.33.0/
- Lean LSP MCP repository: https://github.com/oOo0oOo/lean-lsp-mcp
