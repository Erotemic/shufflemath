# Progress review — Qwen campaign, `978bd4c..eb47534` (2026-12-18 → 2026-12-21)

Reviewer: Claude Opus 5.5. Follows the
[2026-12-18 acceptance audit](2026-12-18-acceptance-audit.md); **this review's
priorities supersede that audit's P1–P4 ordering**. Project status:
**NOT COMPLETE** (see [`docs/GOAL.md`](../../GOAL.md)).

## Verdict: on the right path, but the main track is starting to drift

The campaign is pointed at the real goal. It has delivered one certified
headline improvement and diagnosed the N = 500 upper-bound problem correctly.
Since 2026-12-19, though, the N = 500 work (A2) has been pinning exact spectra
on toy instances instead of building the general theorem a 500-card
certificate needs. Cheap wins on other headline rows are also being left on
the table.

## What I checked and confirmed

- **Goal discipline is good.** `2026-12-18-nonstop-optimality-campaign.md` is
  a faithful operationalization of `GOAL.md`. Every commit since states NOT
  COMPLETE with current [L, U]. Nothing claims completion.
- **A1 — N = 99 upper bound 3892 s → 482 s, certified.**
  `deterministic99Family148_cost_and_tv`
  (`Shufflemath/FiniteDeck/DeterministicFamily99.lean:313`) is unconditional:
  cost 76·c₀ + 72·c₁ + 3·cCut, TV < 1/1000 from every start deck. The "opaque"
  in its notes is a proof technique (abstract arguments in an `rfl` lemma),
  not a Lean `opaque` or axiom. `lake build Shufflemath.FiniteDeck.DeterministicFamily99`
  succeeds (rebuilt 2026-12-21). `human_shuffle_plan.py --n 99 --epsilon 1/1000`
  returns 482 s citing the theorem.
- **A2 diagnosis is correct.** The exact pair-mode rate λ₂ = −9/490 for the
  dense 10×50 table, and the hand proof that the labeled degree-2 sector has
  rank 2 (no hidden degree-2 modes), agree with this reviewer's independent
  hand calculation (P(same|same) − P(same|diff) = 0.0816 − 0.1). The
  residual-aware conjectural bound of 4156–4396 s is honestly labelled.
- **B1 conclusion is credible.** The per-card marginal bound is weak because
  deterministic moves can place a card at the fast-mixing centre of a pile;
  the whole-deck relaxation gives about 165–180 s, below 228 s. The
  single-card kernel orientation fix (the Lean `posMatrix` M-form is the
  transpose of the forward kernel) must be reconciled before A4/B1 build on
  `SingleRiffleMarginal.lean`.

## Problems

### 1. A2 is pinning toy instances instead of proving the general theorem

Commits `1bc0c99` and `8cf3808` compute k = 6, 7 labeled spectra on (8,8) and
(6,6,6) and leave degree-32/42 leftovers unexamined. Facts at k ≤ 8 on small
instances cannot certify a 500-card chain, whose degree runs to 500. The
increment-3 open list — (a) the constant, (c) residual decay, (d) the
high-degree tail — has not advanced since it was written.

Make the missing step concrete:

- Let V_k be the functions of the pile memberships of at most k labeled cards,
  and W_k = V_k ⊖ V_{k−1}. The ideal round P preserves each V_k. W_1 is killed
  exactly, because one card's next pile is uniform. Then
  χ²(δ_x P^R, U) ≤ Σ_{k≥2} dim(W_k) · ‖P^R|_{W_k}‖², with dim W_k ≤ C(N,k)·p^k.
- Choose an **involutive** routing (dense transpose: pile i's cell j ↔ pile j's
  cell i). Then P = H T H is self-adjoint and the norm equals the spectral
  radius ρ_k. Otherwise bound singular values.
- **Rate dominance (all ρ_k ≤ γ) is not enough.** The state space has
  |X| = 500!/(50!)^10 ≈ 10^489 points, so a uniform γ = 9/490 needs about 143
  rounds. You need **decay in k**: roughly ρ_k ≤ c^k with C(N,k)p^k c^{2Rk}
  summable to below 4ε².
- **Your own data already show it.** The measured maxima ρ_4 = 4.1e−4 and
  ρ_8 = 3.25e−7 fit ρ_k ≈ 0.155^k ≈ (1.1/√s)^k at s = 50.
  - *Heuristic mechanism:* a card alone in its source pile moves independently
    and uniformly, so it contributes nothing to a "new" degree-k mode. The
    cards must therefore travel in clusters of size ≥ 2 sharing a source pile.
    A cluster of size a contributes a sampling-without-replacement cumulant of
    order s^{−(a−1)}, so pairs dominate and give ρ_k ≲ C_k · s^{−k/2}.
  - *Target theorem:* ρ_k ≤ (c/√s)^k with explicit c, for k up to some K
    (cluster/cumulant expansion plus a Schur-test norm bound).
  - *Separate argument:* the very-high-degree range k > K, where combinatorial
    factors in C_k blow up. **That range is the genuine research core of A2.**
    Say so and attack it directly. Do not keep sampling small k.
- Use existing spectra only to *test a stated general conjecture*, never as
  ends in themselves.

### 2. The residual, not the chain, sets the plan cost at N = 500

By A2 increment 3's own numbers, the chain term at R = 4 is 5.7e−5, while the
flat finite-GSR residual R·p·d_s(r) forces r = 19–21 riffles per pile per
round. Two levers:

1. Prove (c), that the residual is also contracted by later rounds
   (telescope R_{j+1} ≤ γR_j + δ).
2. Exploit the fact that only the final round needs full within-pile
   uniformity. Earlier rounds need only the projection onto the routing
   partition (which cards go to which cell), whose TV is at most d_s(r) and
   likely far smaller.

### 3. Cheap headline wins not taken (A3)

The (50,49) family generalizes to any two-pile split. Reviewer estimates use
exact `literature_model_checks.fixed_exchange_tv` / `single_tv`, the same
TV ≤ q_X + (X+1)(d_m(r) + d_o(r)) bound, and reference prices with exchanges
costed as 3 cuts. They are not interpreter-run:

| Row | Current U | Two-pile family estimate |
|---|---|---|
| N=52, ε=1/100 | 2656 s | ≈284 s (26+26, k=13, X=2, r=15; TV ≤ 7.6e−3) |
| N=52, ε=1/1000 | — | ≈452 s (X=3, r=18) |
| N=100, ε=1/100 | — | ≈302 s (50+50, k=25, X=2, r=16) |
| N=100, ε=1/1000 | 3892 s | ≈476 s (X=3, r=19) |

Generalize `DeterministicFamily99` in Lean over (n, m, k, X, r), checking
whether `BernoulliLaplaceGeneral.lean` already supplies the general ideal
q_X. Then plan every N ≤ 2·cap through it. This moves two headline rows by
about 8–9x for little effort.

### 4. The lower bound has not moved (228 s since 2026-12-15)

Sequencing A first is right, because U dominates the gap. But B2, a rate
lower bound valid for every plan in the grammar, is the research core of
OPTIMAL and has not started. Keep a thread on it.

### 5. Minor

- The planner notes say "cost 147 is infeasible". That only means this bound
  fails at 147; the goal forbids reading a failed bound as infeasibility.
  Reword to "not certified by this family bound".
- `tv_upper` is reported as `1/1000` rather than the certified 9.4015e−4.
- About nine untracked `dev/probe_*.lean` scratch files are accumulating.
  Delete them, or commit the useful ones under a clear name.

## Prioritized next steps

1. **A3 quick win:** a general two-pile family, Lean plus planner, for every
   N ≤ 2·cap. Moves N = 52 and N = 100.
2. **A2 general theorem:** state ρ_k ≤ (c/√s)^k, test it against existing
   data, prove it for the cluster regime, and isolate and attack the k > K
   regime. Stop toy-instance spectra that test no stated conjecture.
3. **A2 residual:** prove the residual telescope, and/or use the
   routing-partition projection for non-final rounds. Together with step 2
   this is the route from 230496 s to a certified few-thousand-second U at
   N = 500.
4. Then A3 at N = 200/500/1000 via A2, A4 (production semantics), and a
   standing B2 thread.
