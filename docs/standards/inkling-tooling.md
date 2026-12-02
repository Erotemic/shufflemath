# Inkling tool roles and smoke test

See [the setup runbook](../../dev/inkling-setup/README.md) for executable
provisioning and version targets. This is guidance for the agent and operator,
not a new mathematical goal or an authorization to modify existing goals.

## Division of responsibilities

| Component | Role |
|---|---|
| Native Pi | Exact file reads/edits, ordinary shell execution, agent host |
| GLLA | Persistent goals, run-to-done continuation, independent completion audit |
| Context Mode | Indexed session knowledge, sandboxed output, context-compaction recovery |
| LeanCTX | Focused source retrieval, cached reads, repository search, recoverable archive output |
| Lean LSP MCP | Semantic goal/type inspection, diagnostics, theorem search, targeted tactic experiments |
| Lean / Lake | Authoritative elaboration, proof checking, canonical build and audit |

LeanCTX is configured in additive mode. Its MCP tools do **not** replace native
Pi tools. If an auto-generated LeanCTX instruction block in `AGENTS.md` claims
otherwise, correct just that sentence after reviewing the diff. Preserve the
existing goal policy, handoff and acceptance contract. Suggested text:

> LeanCTX operates alongside native Pi tools and Context Mode. Use compressed
> and indexed retrieval when appropriate. Preserve access to exact source text,
> compiler diagnostics, theorem signatures, and proof states. See
> `docs/standards/inkling-tooling.md` for the tool roles and verification workflow.

Do not automatically rewrite `AGENTS.md` during provisioning, especially when
an agent may be editing its own repository instructions. Review the change and
commit it separately if appropriate. No changes to goal state are required.

## Proof development policy

- Search before creating a new theorem. Use `lc_ctx_search`/`ctx_grep` for code,
  `ctx_search` for remembered findings, and `lean_local_search` for Lean
  declarations. Use structural reads to navigate; expand relevant exact source
  before editing or auditing a theorem.
- Inspect the actual goal (`lean_goal`), expected type (`lean_term_goal`),
  declarations/hover (`lean_hover_info`), and diagnostic messages. When tools are
  accessed through Pi Code Mode, discover their schemas before calling.
- Use `lean_multi_attempt` to try genuinely different tactics on a local proof
  state. Use `lean_run_code` only when appropriate for trusted scratch Lean code.
  Avoid speculative broad proof searches, expensive indexing, or repeated full
  builds when a targeted Lean invocation suffices. Remote theorem search tools
  may send queries outside the VM; use local search first and follow the
  project's data handling rules.
- Inspect exact source and raw compiler output for sensitive distinctions:
  permutation orientation, quantified initial states, assumptions, dependent
  index types, and the difference between a sufficient numerical budget and an
  actual executable-protocol theorem. Do not rely on a compressed outline for
  such claims.
- If a tactic fails, inspect the changed or unchanged goal. After repeated
  failures, attempt an explicit intermediate equality, a smaller lemma, an
  alternative representation, or a different independent open task. Make a
  tool call rather than repeating a diagnostic in prose. If LSP is stale, use
  the targeted CLI check; refresh the server rather than treating stale output
  as proof evidence.
- Run the project's required `lake build`/verification scripts for final
  acceptance and record actual evidence. `lean_verify` is an auxiliary audit
  tool, not a replacement for semantic review, transitive axiom-dependency
  inspection or the canonical verification path.
- Keep the existing autonomous execution policy authoritative. Do not request
  new goal scope for routine proof decisions, weaken a contract, or classify a
  blocked task as complete. Tool installation is not a reason to reset the
  campaign, and tool diagnostics are not evidence of mathematical completion.

## Operator smoke test

Use a safe checkpoint in the existing session or an idle test project without
an active goal. Run `/reload` once, then `/lean-ctx`, `/mcp` and `/glla status`
(or the installed version's status command). The `/lean-ctx` output should
report additive mode, embedded connection, lean profile and `lc_` prefix.
Confirm the native tools are still available. The tested configuration showed
22 Lean LSP tools connected in global Code Mode, but their names need not all
appear as directly registered tools. Tool discovery should reveal them.

The following diagnostic can be pasted directly into Pi:

> Perform a bounded, read-only-in-intent integration smoke test. Do not edit
> repository files, alter goal state, purge caches, initiate a new goal, or
> upgrade tools. The tools may create normal runtime caches; use trusted code.
> Identify native Pi, GLLA, Context Mode, LeanCTX, and Lean LSP MCP tools, including
> tools accessible through Code Mode. Run a native shell command such as
> `git rev-parse --show-toplevel`. Exercise Context Mode's `ctx_stats` and one
> indexed prior-session query if available. Use LeanCTX `ctx_read` or
> `lc_ctx_search` for a small existing source file and recover exact source if a
> compact result was returned. Verify both search families are accessible.
> Discover the Lean LSP schemas, identify a current project source file with
> actual imports and a known existing proof, and run `lean_file_outline`,
> `lean_local_search`, `lean_goal` at a valid tactic location, and
> `lean_diagnostic_messages`. If appropriate, inspect a declaration with
> `lean_hover_info`. Report the file/line, returned goal or type, actual
> diagnostics, and any failure or project-root mismatch. Do not create a proof
> with a deliberate error merely to test a diagnostic tool. If Code Mode cannot
> discover Lean LSP or it cannot elaborate the project, report that as a failed
> smoke test, not as a successful one. Keep the test short. Then resume only
> the existing authorized campaign if it was already running.

The earlier working diagnostics established Context Mode indexed recovery,
LeanCTX source retrieval/search/archive recovery, native Bash/read, and GLLA's
active state. Lean LSP was later registered globally and the Pi CLI reported
22 connected tools. **The actual project elaboration via Lean LSP remains a
separate smoke-test requirement.** Do not conflate connection with successful
proof-state inspection. The setup scripts cannot perform this in-session test
on their own without launching a new agent/model session.
