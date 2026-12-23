# AGENTS.md

## THE GOAL — read `docs/GOAL.md` first

**Given any deck size N, a shuffler's cost profile (split / riffle / stack /
move / count times, possibly size-dependent, and the largest pile they can
riffle) and a TV threshold epsilon, find a strategy that reaches full-deck
TV <= epsilon in minimum total time, and prove it is optimal.** The proof must
cover both directions: the strategy achieves epsilon, and every cheaper legal
strategy does not. Ideal finite GSR comes first, then per-operation defects.

[`docs/GOAL.md`](docs/GOAL.md) is the canonical statement and the
**definition of done**. It overrides any other goal, contract, ledger or
handoff in the repo. Hard rules:

- **The project is NOT complete** until `docs/GOAL.md`'s definition of done
  is met with evidence. That requires `OPTIMAL` (gap 0, machine-checked
  against production semantics) at the headline sizes, including N = 500. A
  `BOUNDED` row, small-N optima, a restricted-family optimum, conjectural
  certificates or a well-documented gap do **not** complete it.
- **Never stop, and never report completion, while the goal is open.** Every
  handoff says `NOT COMPLETE`, gives [L, U] and U/L at the headline
  instances, and names the next step.
- **Measure progress by the optimality gap.** Before a task, state which
  bound it moves and by roughly how much. Prefer structural mathematics and
  reuse of proved foundation results over brute force or new probes.
- **Only the operator may narrow the goal.** If you think part of it is
  unattainable, argue it mathematically, keep working on the rest, and
  raise it with the operator.
- Current status and gaps: `docs/planning/human-time-planner-ledger.md`.
  Latest independent review and prioritized next steps:
  `docs/planning/reviews/2026-12-23-progress-review.md` (newest review wins).

## What this is

`shufflemath` studies constrained physical card shuffling: which finite
sequences of cuts, riffles, stacks and exchanges drive a deck to uniform
fastest, measured in a person's actual time. `README.md` has the motivation;
`docs/` has the literature, the problem statement, and the Lean theorem
ladder. Three tracks serve the goal above: literature, exact finite
computation (`experiments/`), and Lean formalization (library
`Shufflemath`).

## Commit attribution

Every agent-authored commit must carry a `Co-authored-by:` trailer naming the exact model (and weights/config variant, when known) that produced it, per its own runtime identification — never copied from earlier commits; if undeterminable, say so. It must also contain the appropriate email identifier, see docs/standards/commit-co-author.md for the model-family → email map

## Active roadmap and next task

- **Active application goal (operator direction 2026-12-15):**
  `docs/planning/goals/2026-12-15-human-time-optimal-shuffling.md` is the
  detailed specification of `docs/GOAL.md` and the binding direction for new work: actual minimum elapsed human time at a
  full-deck TV threshold, ideal physical model first, then per-operation
  defects. Read the companion proof scaffold in
  `docs/planning/proof-strategies/2026-12-15-human-time-planner.md` and run
  `python dev/human_shuffle_planner/check_reference.py`.
- **Accepted foundation campaign:** the December 3 completion contract and
  `docs/planning/final-repository-acceptance.md` remain the historical
  verification contract/ledger for the accepted foundation at `55face78f7e7`.
  Preserve its evidence and fixtures; it is not the finish line for the
  original application objective. Maintain a separate concise H0-H6 ledger
  for the planner, including actual optimality gaps.
- **Current working state:** use the new goal and actual executable results;
  prior dated handoffs in `docs/agent_handoff.md` are history, not a queue.
- **Standing operator direction:** read `docs/standards/autonomous-goal-execution.md`. Resolve
  false intermediate conjectures autonomously, continue independent open tasks instead of
  requesting routine decisions, and preserve the actual acceptance contract. This does not
  override explicit holds, hard stops, or harness approval requirements.
- **Build/verify before touching Lean:** `lake exe cache get`, then
  `lake build Shufflemath` (aggregator) and `./dev/verify_next_phase.sh` (gate; do not use
  `dev/verify.sh` — it runs `lake update` and mutates the manifest). The expensive exhaustive
  pair certificate is opt-in: `./dev/verify_next_phase.sh --pair`.

## Build and verify

```bash
cd ~/code/shufflemath
lake exe cache get
lake build Shufflemath          # canonical aggregator (all public modules)
./dev/verify_next_phase.sh      # full targeted gate (adds the targeted module list + Python tests)
```

The toolchain and Mathlib versions are pinned (`lean-toolchain`,
`lake-manifest.json`). Prefer `lake exe cache get` before every targeted
`lake build`. The library uses Lean 4.34's **`module`** system: every
`Shufflemath/*.lean` and the `Shufflemath.lean` aggregator start with a `module`
header, use `public import`, and wrap their body in an `@[expose] public section`.
Keep new or edited Lean files in that shape.

### Lean proof development and diagnostic output

- **Compilation, not an axiom-print inventory, is the routine proof-development
  check.** Keep `lake build <module>` and focused Lean commands quiet on
  success so genuine elaboration/type errors are easy to find. Do not add
  `#print axioms`, bulk `#check`/`#print`, or per-theorem axiom reporting to
  proof modules, default Lake targets, automatic `prove` commands, or CI.
- Do not repeatedly scan for `sorry` or `admit`, or advertise their absence as
  a meaningful result. Handle actual compiler warnings and errors when they
  occur. Do not manufacture a new proof-obligation gate merely to check that
  contributors wrote ordinary Lean proofs.
- Transitive axiom dependency review is a **separate, explicitly requested,
  end-of-formalization audit**. Compare named theorem dependencies against a
  previously reviewed baseline/allowed set, report **differences only**, and
  keep raw `#print axioms` output captured rather than flooding stdout. An
  audit is not a prerequisite for every edit.

### Proof-development discipline

- Work on one clearly named open task from the current acceptance matrix per patch, with
  the prerequisites, proposed theorem, and target build command stated.
- Distinguish canonical project/count/resample oracles, physical perfect-
  local shuffles, and finite-GSR shuffles; they are not pointwise equal.
  Preserve named-card pile membership when shuffling *within* a pile.
- Do not replace an explicit theorem hypothesis (especially
  `HasCommanderFiberCounts` or `hMembershipExchange`) by an invented axiom,
  `sorry`, `admit`, or a weakened theorem statement. Avoid enumerating 99!
  permutations with `native_decide`; prefer structural cardinality proofs.
- Routine proof checks are quiet, targeted `lake build` commands. Do not
  add bulk `#check`/`#print`, axiom inventories, or repeated placeholder
  scans to default builds, CI, or normal reports. Only on explicit request
  at the **end of a formalization** should an axiom audit compare against
  a reviewed baseline, report differences, and capture raw output. Keep
  audit modules opt-in. Avoid globally disabling heartbeat limits.
- Do not hold up substantive Lean progress over non-blocking style-only
  linter suggestions. Use independent Python computations only as tests,
  not evidence that an uncompiled Lean theorem was proved.
- Do not use worktrees for this repo. Preserve the user's working tree;
  do not reset uncommitted work without explicit permission. Stage only
  changed files. If committing, include one `Co-authored-by` trailer for
  the current model, not the historical October session's model name.

## Lean tooling (`submodules/aiq-lean-formalization-tools`)

The shared Lean formalization tooling (`leanq`, `aiq-lean`,
`lake-build-report`, and the `scripts/setup-lake-cache.sh` build-cache
helper) all come from the `submodules/aiq-lean-formalization-tools`
submodule, which is **committed in this repo** (a gitlink; see
`.gitmodules`). You do not need to add it or vendor any copy separately.

**Fresh clone / new agent — run once, in this order.** `git clone` does not
check out the submodule, and the console commands are not on `PATH` until the
editable install is run, so a brand-new checkout needs both lines (the
`pip install -e` alone fails on the empty submodule dir):

```bash
git submodule update --init submodules/aiq-lean-formalization-tools
python -m pip install -e submodules/aiq-lean-formalization-tools
```

That provides three console commands:

- `aiq-lean` — source censuses, clause-by-clause semantic reviews, coverage
  inventories, Python-only source audits (`aiq-lean source scan --root .`),
  import/namespace policies, and HTML reports. The Python-only subcommands
  need no Lean toolchain.
- `leanq` — queries the *elaborated* Lean environment: declaration kinds,
  axiom closure, forward/reverse dependencies, and the project semantic
  graph. Requires a built `.lake` (`lake build` first).
- `lake-build-report` — Lake build diagnostics.

Use the evidence layer that matches the question: structural questions
about sources go to `aiq-lean source`; questions that depend on
elaboration go to `leanq` or a compiler probe. When a census or review
ledger tracks a declaration, edit the ledger by hand in the same commit as
any rename or move of that declaration.

To update the tools: `git submodule update --remote
submodules/aiq-lean-formalization-tools`, commit the new pin, and reinstall
with the `pip install -e` line above.

## Build cache on guest VMs (virtiofs)

When this repo is a virtiofs share (AIVM guest VMs), put `.lake` on VM-local
ext4 with `submodules/aiq-lean-formalization-tools/scripts/setup-lake-cache.sh`
(caches under `/var/cache/lake`); the mount does not survive a reboot, so
re-apply with its `--all`.

Use a **bind mount, not a symlink**: a symlink would be a real file in the
shared tree, so the host would see it too and it would dangle there,
breaking host-side `lake build`, editors, and tooling. A bind mount changes
nothing on disk — the host's own `.lake` stays underneath, untouched and
still usable by the host. Only this VM sees the substitution.

Consequence worth knowing: the two caches are then independent. Builds run
in the VM do not warm the host's cache, and vice versa. That is the price
of letting both sides build at once without fighting over the same oleans.

- `setup-lake-cache.sh` (no args) sets up the cache for the repo at `$PWD`;
  `--status` reports without changing anything; `--unmount` restores the
  host's `.lake`; `--all` re-applies every recorded cache after a reboot.
- If `.lake` already holds a build, seed the derived cache directory first
  (`sudo cp -a .lake /var/cache/lake/<repo>/.lake`) so the VM's first build
  is incremental instead of a cold rebuild.
- On a checkout already on local disk (ext4/xfs/btrfs/...), the script
  refuses to mount — a cache there buys nothing.

The script header documents the full rationale, flags, and owner-marker
behavior; read it before improvising around it.

<!-- BEGIN llm_resource_tally v0.3.0 (managed block — regenerated by `install`; edits below will be overwritten) -->
## LLM resource accounting
A git post-commit hook — and Claude Code hooks when wired — records the measured token and model
usage this repository costs. It is automatic bookkeeping and is not part of whatever task you were
given.

- Rows and mutable rollups are written under `.llm_resource_tally/local/`, which is gitignored.
  Recording therefore never modifies a tracked file and never blocks a commit, merge, rebase, or
  stash.
- Never hand-edit, hand-count, revert, or clean up ledger rows, and never let accounting block the
  repository work you were asked to do. Recording is best-effort by design.
- Treat totals as coverage of observed, allocated work rather than proof of complete history.
  Cross-repo/submodule duplicate guards are local to this user and machine, and
  `python3 .llm_resource_tally/tool doctor` can identify common gaps but cannot prove historical
  completeness.
- **Publish before you hand off substantial work.** Run
  `python3 .llm_resource_tally/tool publish`: it snapshots local rows onto the append-only ledger
  at `.llm_resource_tally/ledger/` and refreshes lifetime totals at
  `.llm_resource_tally/lifetime-totals.json`. Stage and commit what it writes in whichever
  repository owns those paths, preferably as its own commit so accounting stays out of unrelated
  diffs. This is routine — nobody should have to remember to ask you for it, and unpublished rows
  exist only on this machine.
- If accounting itself looks unhealthy, run `python3 .llm_resource_tally/tool doctor` — it checks
  hook wiring, backends, transcript retention, and ledger health, and names what to fix. Otherwise
  continue the repository task normally.
- After a fresh clone, run `python3 .llm_resource_tally/tool install` once to arm git-local hooks.
  It is offline and idempotent, and it reads the committed `.llm_resource_tally/settings.json`
  policy.
<!-- END llm_resource_tally -->

<!-- BEGIN lean-ctx extension section (harness-managed; do not remove) -->
# LeanCTX (lean-ctx) — Context Gateway tools for Pi

This project uses the **pi-lean-ctx** extension. It exposes `ctx_*` tools backed by **lean-ctx**,
and runs an embedded MCP bridge (on by default) that holds a **persistent session cache**.
LeanCTX selects task-relevant context, applies supported controls and records observable context operations.

## What to do (as Pi agent)

Prefer the `ctx_*` tools over Pi's built-ins — only the `ctx_*` tools are compressed and cached;
the native `read`/`bash`/`grep`/`find`/`ls` are **not** routed through lean-ctx in additive mode.

| Prefer | Over (native) | Why |
|--------|---------------|-----|
| `ctx_read` | `read`, `cat`/`head`/`tail` | Cached + compressed; eligible unchanged re-reads return compact references |
| `ctx_shell` | `bash` | Command-specific output shaping |
| `ctx_search` | `grep` | Compact, ranked matches |
| `ctx_glob` | `find` | Compressed, .gitignore-aware file matching |
| `ctx_tree` | `ls` | Compact directory maps |

- Use `ctx_shell` for commands with side effects (build/test/git/etc.); set `raw=true` only when exact
  bytes matter (a diff to apply, hashes, encoded output); for large logs narrow the command
  (`grep`, `sed -n 'A,Bp'`, `head`/`tail`) instead.
- Use `ctx_read` with `mode=anchored` for files you will edit, then patch by anchor via
  `ctx_patch` (reachable through `ctx_call` in the default `lean` profile) — no old-text echo.
  For line ranges pass `offset`/`limit` (aliases of `start_line`) or `mode=lines:N-M` — all cached
  through the bridge, so repeated reads stay cheap.

## Advanced lean-ctx commands

Prefer the `lean_ctx` tool (installed by the extension) to run `lean-ctx` directly:

- `lean-ctx overview`
- `lean-ctx session …`
- `lean-ctx knowledge …`
- `lean-ctx gain` / `lean-ctx stats` (terminal summary; the user's full views: `lean-ctx cockpit`)
- `lean-ctx index …`

## MCP bridge

The embedded bridge is on by default and shows up in `/lean-ctx` (it reports `connected` plus a
tool count). To force the one-shot CLI path (no cross-call cache), set `LEAN_CTX_PI_ENABLE_MCP=0`.

<!-- lean-ctx -->
## lean-ctx

lean-ctx is active — the MCP tools replace native equivalents.
Full rules: LEAN-CTX.md (open on demand — do not auto-load).
<!-- /lean-ctx -->
<!-- END lean-ctx extension section -->
