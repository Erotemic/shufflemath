# Nonstop campaign: provably time-optimal shuffling, current state → done (2026-12-18)

> **HISTORICAL, superseded 2026-12-25** by the rewritten [`docs/GOAL.md`](../../GOAL.md). Its definition of done (gap 0) no longer applies.

This is a **detailed specification of [`docs/GOAL.md`](../../GOAL.md)** — the
complete work program from the current state to the definition of done. It does
**not** narrow the goal; it operationalizes it. `docs/GOAL.md` is canonical and
wins on any conflict. The independent acceptance audit
([`reviews/2026-12-18-acceptance-audit.md`](../reviews/2026-12-18-acceptance-audit.md))
supplies the prioritization below.

**Working principle: nonstop.** Work continues through every increment until
every item of the definition of done is closed. There is no "final" handoff and
no early stop. After each increment: update the ledger's `[L, U]` headline
table, commit and push, publish the tally, and pick the next highest-value open
lever. A handoff or status report must say **NOT COMPLETE**, give the current
`[L, U]` and `U/L` at every headline instance, and name the next step.

## Status: NOT COMPLETE

The certified interval at the headline instance is far from `OPTIMAL`, and the
gap is dominated by the **upper bound**:

| Headline (reference profile, ideal model) | Certified L | Certified U | U/L | Status |
|---|---|---|---|---|
| N=500, eps=1/1000 | 228 s | 230496 s | ~1011× | BOUNDED (121476 s conjectural, unproved) |
| N=500, eps=1/100 | 228 s | 190476 s | ~835× | BOUNDED |
| N=99, eps=1/1000 | 33 s | 599 s | ~18× | BOUNDED (Lean-proved 187-riffle protocol wired in, A1 done 2026-12-18) |
| N=52, eps=1/100 | 15 s | 2656 s | ~177× | BOUNDED |
| N=6, eps=1/100 / 1/1000 | 9 s | 24 s / 33 s | ~2.7× / 3.7× | BOUNDED (exact oracle not completed) |
| N≤4 | — | — | 1 | OPTIMAL |

The routing certificate's pair-coupling coalesces only when two discrepant cards
land in the same pile, giving a claimed contraction `1-q ≈ 0.92` per round when
the measured true degree-2 contraction is ≈ **0.018** per round; exact
measurement shows TV reaches 1/100 at `t = 3` where the certificate needs
`t = 33–187`. **The upper bound is loose by ~1000× because of the certificate
method, not because good plans are absent.** Per GOAL.md, "a large gap on one
side (currently the upper bound) is where effort pays most."

## The definition of done (from GOAL.md — restated, not relaxed)

The project is complete only when **all** hold, each with executable evidence:

1. **Declared model** — finite operation grammar, cost-profile schema, full-deck
   TV objective; frozen, documented, implemented by the interpreter. *(DONE: H0.)*
2. **General optimal planner** — for *every* N, profile, ε, a legal plan with
   exact time and an **optimality certificate** (feasibility `TV ≤ ε` *and*
   exclusion of every cheaper legal plan), status `OPTIMAL`, gap 0, practical on
   the headline instances. Either a **structural theorem** characterizing optimal
   strategies + a solver, or an **exact algorithm with proven-sound pruning**
   terminating with `L = U`. *(OPEN — the crux.)*
3. **Headline instances solved to optimality** — N = 52, 99, 100, 200, **500**,
   1000, and 503-cap47; ε = 1/100 and 1/1000; ≥2 materially different profiles
   plus one size-dependent profile showing a regime change. *(OPEN.)*
4. **Machine-checked proofs against production semantics** — feasibility and
   exclusion proved in Lean (or by a Lean-proved-sound verifier) over the *same*
   operations, kernels and costs the planner executes; **not** conditional on an
   external bound (no `hpair`-style hypothesis). *(OPEN — P4.)*
5. **Defect model** — items 2–4 for a declared per-operation defect/uncertainty
   model (robust optimality), defect = 0 reducing exactly to the ideal case.
   *(OPEN — H5.)*
6. **Usable** — CLI/API taking (N, profile, ε) printing ordered instructions,
   time breakdown, TV certificate, optimality status; reproducible end-to-end
   report over the instances above. *(PARTIAL — H4 CLI exists; needs the
   optimality certificates and report.)*

`BOUNDED` with `L < U`, small-N-only optima, restricted-family optima,
upper/lower bounds alone, conjectural certificates, Lean not connected to
production semantics, or a theorem inventory do **not** complete it.

## The complete work program

Ordered by leverage. Each item names the bound it moves and roughly by how much
(GOAL.md working rule). Work top-down; when an item stalls, **write down exactly
what is blocking it and switch to the next highest-value open item** — change
approach, not goal. Refute false conjectures with counterexamples and keep going.

### Phase A — Collapse the upper bound (moves U; the ~1000× gap)

- **A1 — Wire proved certificates into the planner (audit P1).** Add the
  deterministic two-pile Bernoulli–Laplace family as a planner family,
  generalizing the Lean-proved `deterministic99MinimalList_cost_and_tv`
  (`Shufflemath/FiniteDeck/DeterministicCutCertificate.lean:841`, cost
  `95·c₀ + 92·c₁ + 3·cCut` = 187 riffles + 3 cuts): any two-pile split, any
  exchange count X, per-round riffle counts optimized against exact `d_s(r)`.
  Interpreter-verified, citing the Lean theorem. **Moves U at N=99: 3892 s →
  ~567 s** (proved plan) or lower (auditor estimates ~152 riffles certify
  ε=1/1000). Reuses proved foundation instead of re-deriving; validates the
  per-round optimization machinery A2 needs.
  **Status 2026-12-19: family protocol DONE — U(99) 599 → 482 s certified.**
  The exact-`rifflePassTV` telescope (not the counting bound) certifies the
  148-riffle four-phase `(19,18)×4` family
  (`deterministic99Family148_cost_and_tv`, opaque-finTwo bridge; ledger entry
  2026-12-19). Wired as `plan_deterministic_exchange` (482 s, 11 tests green).
  Remaining A1 scope: per-round count optimization for arbitrary splits/exchange
  counts X (the family case is the DP optimum of this restricted family,
  exploration-grade).
- **A2 — N=500 upper bound via the L² overlap chain (audit P2).** The deck law
  reduces to the overlap-table (double-coset) chain. Establish an **L² bound**:
  exact degree-k contraction from the k-card pile chains, plus a rigorous bound
  on the high-degree tail; a batch telescope with exact `d50(r)`; per-round
  riffle-count optimization (only the final round needs full within-pile
  uniformity; earlier rounds need only the set-partition projection).
  **Moves U at N=500: 230496 s → ~3600 s** if the 3–4-routing-round estimate
  holds (~1 h vs ~64 h). **Report conjectural until the tail bound is proved**,
  then formalize under A4. This is the main open mathematical step at the
  headline instance.
  **Status 2026-12-19 (increment 4 step 2): spectrum side EXACT through
  degree 5** — complete rational factorization of the labeled degree-k chains
  for k≤5 (`labeled_spectrum.py`: rank trick + zero deflation + complete
  rational-root enumeration); laws C(k,2) for λ₂ (k≤5), C(k,3) for the r₃ rate
  with closed formula `2(p−2)(s−m)/(p·s(s−1)(s−2))`, rank sequences
  2^{k−1} / (3^{k−1}+1)/2, exact rate dominance (no tail: finite rank, full
  split), γ = 9/490 confirmed as the exact chain bottleneck at N=500 with
  r₃ = 3/4900. Remaining A2: constant assembly + rigorous residual decay
  (spectrum-independent), general-k structural theorem. Ledger: A2 increment 4
  step 2 entry.
  **Status 2026-12-19 (increment 4 step 3): lever structure measured.** Pair
  coupling is 1/p-rate-limited (Cauchy–Schwarz meeting bound) and the proven
  `(1−q)^t` bound is 2.4–4.1× loose in t_min against the pair object's own
  true decay ρ_∞ (measured r=3–10, p=6–12) — an s_max Lyapunov tightening at
  s=50 is a real in-architecture lever (U → ~56–96 k s extrapolated). The
  TRUE TV process hits the ideal γ² rate at small n (0.1145/0.1252 vs
  γ²=0.1111 at (9,3,4)/(9,3,3)), and the chain form `(n−1)γ^{2t}` tracks it
  within ~1.3× at (9,3,4) but fails at t=1 at (8,2,4) — the residual term is
  necessary. Ranked levers: s_max Lyapunov (2.4–4.1×), multi-macro all-pairs
  (1.9×), γ chain (~55×, gaps a/b/c). Ledger: A2 increment 4 step 3 entry.
  **Status 2026-12-19 (increment 4 step 4): k=6 labeled spectrum.** p=2 (8,8)
  full exact split pinned in tests: rank 32 = 2^5, `{1, (−1/14)¹⁵, (9/490)¹⁵,
  (−1/98)}`, C(6,2)=15 multiplicity law and rate dominance hold at k=6. p=3
  (6,6,6) and (12,12,12) both rank 122 = (3⁵+1)/2 (s-independent) with law
  roots exact (λ₂¹⁵, r₃²⁰, λ₂²/2³⁰, −λ₂²/(s−2)²⁴, all below |λ₂|); degree-32
  leftover UNEXAMINED (rational-root enumeration hit the candidate cap; a
  root-modulus check is the follow-up) — full split does NOT hold at k=6 for
  p=3, unlike k=5. Spectrum side now EXACT through k=6. Ledger: A2
  increment 4 step 4 entry.
- **A3 — Headline matrix.** Apply the A1/A2 machinery to every headline size
  (52, 99, 100, 200, 500, 1000, 503-cap47), both ε, ≥2 profiles + the
  size-dependent regime-change profile. **Moves U at every headline row**;
  shrinks `U/L` toward the GOAL.md matrix.
- **A4 — Production semantics in Lean (audit P4).** Define `route_fixed` and the
  batch kernel as `permutationActionKernel` of the production permutations, so
  every planner certificate is a statement about what the planner executes.
  **Makes A1–A3 certificates count** toward item 4; removes `hpair`-style
  hypotheses. No bound moves directly; it is the machine-checkability gate.

### Phase B — Strengthen the lower bound (moves L)

- **B1 — Per-card incidence lower bound (audit P3).** `TV(deck) ≥ TV(one card's
  position)`; every card needs at least `r_min` riffle participations — the
  minimum that spreads one card's position ε-uniformly across N positions using
  cap-sized piles and free deterministic moves. Then riffles ≥ `N·r_min/cap`,
  additively combined with forced handling time (separate resources).
  **Moves L at N=500: 228 s → higher iff `r_min ≥ 8`** (10·r_min·3 s vs 228 s).
  Ingredients already exist in Lean: `SingleRiffleMarginal.lean`,
  `PositionKernel.lean`, `ProjectionTVExclusion.lean`. Compute `r_min`, then
  formalize the additive bound.
- **B2 — Mixing-rate lower bound (the research core).** A rate lower bound valid
  for **every** plan in the grammar, robust to cheap deterministic
  rearrangement — the genuine blocker to closing any gap from below and the
  long-term heart of the project (audit finding 4). Long-lead; explore in
  parallel with A. Feeds C1.
- **B3 — Exact N=6 rows.** Complete the exact oracle (or a structural exclusion)
  at N=6 to turn `[9, 24]` / `[9, 33]` into `OPTIMAL`. The 3-hour oracle rerun
  was stopped on operator order; use integer-mass / admissible-pruning oracle
  improvements (H4 note) rather than the naive rerun. **Moves the N=6 rows from
  BOUNDED to OPTIMAL.**

### Phase C — Close to OPTIMAL (gap 0)

- **C1 — The general optimal planner (GOAL.md item 2 — the crux).** Produce
  **either** (i) a **structural theorem** characterizing optimal strategies for
  all N and profiles ("an optimal plan has form F with parameters solving finite
  problem P") + a solver for P, **or** (ii) an **exact algorithm with
  proven-sound pruning** terminating with `L = U` on every input, practical on
  the headline instances. This is what makes the planner `OPTIMAL` rather than
  `BOUNDED`. Depends on B2 (rate bound) and A2/A4 (chain bound + semantics).
- **C2 — Headline instances at OPTIMAL.** With C1, emit `OPTIMAL` (gap 0) plans
  + certificates for every headline instance and committed evidence. **Closes
  item 3.**
- **C3 — Defect model / robust optimality (H5, item 5).** Items 2–4 for the
  declared defect model; defect = 0 reduces exactly to the ideal case. The
  robust optimizer and minorization Lean lemmas exist; the exclusion side and
  the defect-model optimality certificate are open. **Closes item 5.**
- **C4 — Usable end-to-end (item 6).** CLI/API + a reproducible end-to-end
  report over all headline instances with optimality status. **Closes item 6.**

### Deprioritized (per the 2026-12-18 audit — do not lead with these)

- Further `chunkCount`-type Lean arithmetic: the cover-potential / exchange-step
  module. Design preserved in
  [`2026-12-18-stack-monotonicity-analysis.md`](../2026-12-18-stack-monotonicity-analysis.md);
  revisit only if B1's formalization needs the forced-handling term or the lower
  bound becomes the binding constraint.
- The bivariate power-sum two-card evaluator (deferral documented in
  [`2026-12-18-two-card-power-sum-deferral.md`](../2026-12-18-two-card-power-sum-deferral.md)).
- Larger exhaustive searches; probes that move neither U nor L.

## Nonstop rules (binding on every session)

1. **Never declare the project complete, and never stop working, while any item
   of the definition of done is open.** A status report is fine; it must say
   `NOT COMPLETE`, give `[L, U]` and `U/L` at every headline instance, and name
   the next step.
2. **After each increment:** update the ledger headline table with actual
   executable evidence, commit + push substantive results, publish the tally,
   then pick the next highest-value open lever. Do not write a "final" handoff.
3. **Before starting a task, state which bound it moves and by roughly how
   much.** Prefer work that shrinks the gap on both sides; the upper-bound side
   currently pays most.
4. **Reuse what is already proved.** Check the accepted foundation and the Lean
   ladder before building a new certificate; planner families should consume
   existing Lean results rather than re-derive weaker ones.
5. **Prefer structural mathematics to brute force.** A general theorem that
   explains *why* a strategy is optimal is worth more than a larger search.
6. **When stuck, change approach, not goal.** Write down exactly what is
   blocking; try a materially different mathematical approach; work independent
   open items. Refute false conjectures with counterexamples and keep going.
7. **Only the operator can narrow this goal.** If some part seems unattainable,
   give a mathematical argument, then carry on with the remaining open work and
   raise it. Do not quietly redefine "done".
8. **"Documented limitation", "deferred", "out of scope for this increment",
   "fallback status" are never reasons the goal is done.**

## Execution discipline

- **Exact arithmetic everywhere** (`fractions.Fraction`); no floating point in
  any certificate.
- **Quiet, targeted Lean builds** (`lake exe cache get`, then
  `lake build <module>`); no `sorry`/`admit`/axiom substitution; no bulk
  `#print`/`#check`/axiom inventories in proof modules or default builds.
- **Gate:** `./dev/verify_next_phase.sh` (never `dev/verify.sh` — it mutates the
  manifest). Preserve the user's working tree; stage only changed files; never
  stage `.pi-glla/*`, `claude-trace*.jsonl`, `dev/probe-arbitrary-pile.lean`; no
  worktrees.
- **Commit attribution:** every agent commit carries
  `Co-authored-by: Qwen4-35B-A3B-Unsloth-IQ4-XS (196k-f16-eager) <noreply@qwen.ai>`
  (the producing model per its runtime identification; see
  [`docs/standards/commit-co-author.md`](../../standards/commit-co-author.md)).
- **Publish the tally** (`python3 .llm_resource_tally/tool publish`) before any
  handoff, as its own commit.
- **Ledger is the source of truth** for `[L, U]`; keep the headline table and
  the executable-examples log current with real runs, never a theorem inventory
  alone.

## Current next step

**A2** — N=500 upper bound via the L² overlap chain (the long-lead research
push): exact degree-k contraction from the k-card pile chains plus a rigorous
high-degree tail bound, batch telescope with exact `d50(r)`, per-round
riffle-count optimization. **Moves U at N=500: 230496 s → ~3600 s** if the
3–4-routing-round estimate holds (report conjectural until the tail bound is
proved). B1 (per-card incidence lower bound) developed in parallel. A4
(production semantics in Lean) is the machine-checkability gate and now also
owes the formalization of the riffle-convention bridge established in A1
(`perm_A(w) = sigma(w)^-1` word-wise; palindromic plans get
`law_P = inv#law_L`, hence equal TV between conventions).

A1 is **complete** (2026-12-18): the deterministic two-pile family is wired
in (`routing.plan_deterministic_exchange`, merged into `planner.plan`),
interpreter-verified at 599 s for N=99 eps=1/1000 — the Lean theorem's own
567 s export prices the three block swaps as primitive cuts, while the
planner's grammar honestly prices the same permutation via `route_fixed`
(2 cuts + 2 stacks + 4 moves = 12 s each). Headline row now [33, 599] s,
U/L ≈ 18×. Tests: `tests/test_deterministic99_planner.py` (structure, cost,
route_fixed ↔ twoPileSwap alignment, gating, planner merge, convention
bridge, exact plan-law fixtures).