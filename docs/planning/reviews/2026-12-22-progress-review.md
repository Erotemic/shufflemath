# Progress review — Qwen campaign, `0b66591..75b58e2` (2026-12-21 → 2026-12-22)

Reviewer: Claude Opus 5.6. Follows the
[2026-12-21 review](2026-12-21-progress-review.md); **these priorities replace
that review's list**. Project status: **NOT COMPLETE** (see
[`docs/GOAL.md`](../../GOAL.md)).

## Verdict: honest work, but both headline tracks need redirecting

- A3 was delivered and is a real gain. Self-correction on the lower bound was
  good.
- Most of the last day went into eigenvalue ladders that a short trace argument
  makes unnecessary. That argument moves N=500 from 230496 s to **5176 s**
  (eps=1/1000) and from 190476 s to **3576 s** (eps=1/100). Derivation, checker
  and next steps:
  [`2026-12-22-plancherel-routing-certificate.md`](../proof-strategies/2026-12-22-plancherel-routing-certificate.md).
- Two recorded claims are wrong and must be withdrawn (sections 1 and 2).

This was a targeted review: I did not rebuild Lean or rerun the full gate, and
I did not recheck the ladder certificates or the two-pile rows.

## 1. The per-card lower bound (330 / 1260 / 671.3 s) is dead, not "open"

Addendum 12 correctly found the gap, but addenda 14–15 keep looking for a
repair. There is none:

- **Counterexample to the claim.** The bound says every plan with TV <= eps at
  N=500 has at least 110 riffle *actions*, and addendum 15 asks whether
  `part_c >= r_min = 11` is forced. The N=500 plan with 4 routes has 50 riffle
  actions, every card takes part in exactly **5**, and TV <= 5.2e-4. The
  answer is no. (This uses the paper-plus-Python certificate above.)
- **Why.** Support adds up over *branches*, not along a card's path. Two
  participations already reach 50*50 > 500 positions.

This refutes the derivation, not the number: no plan under 330 s is known. But
330 s has no proof.

**Still wrong in the repository today:**

- `planner._knapsack_lower` takes the max with
  `profile_per_card_time_lower_bound`, so the CLI still prints
  `lower_bound_seconds: 330` at N=500 as a valid bound.
- `tests/test_human_shuffle_bounds.py` pins 330 and 6713/10.
- The ledger headline table still lists 330, 1260 and 6713/10 as "Certified L".

Remove it from the planner, then restore **228 s** (N=500), **513 s** (N=1000)
and **921/2 s** (N=503). The Lean support-growth lemmas are fine as lemmas;
`participation_double_count` has a hypothesis that real plans do not satisfy.

## 2. "The residual does NOT accumulate" is false

The 2026-12-21 lever-1 entry and addendum 6 claim
TV(actual_R, ideal_R) <= TV(actual_1, ideal_1). The proof assumes the ideal
state is still uniform within piles after routing. It is not. A routed pile
is a *stack of slices from different source piles*, so its order carries source
information, and the finite riffle does not fix it.

Exact counterexample, N=4, two piles of 2, one pass, swap one card per pile:
TV(actual, ideal) by round is **0.3125, 0.4258**, 0.3701, 0.2527. The fixity
defect at round 2 is 0.3125, not 0. Two and three passes also violate it.

- The Lean theorem `pileProtocol_tv_le_single_injection` is true but only
  covers more riffling on the *same* piles. Its `hfix` cannot be discharged
  across a route, so stop trying.
- The remark that the 99-card telescope is "4x loose, sharp value
  `q3 + 1*bound`" is unsupported. Withdraw it.
- The flat residual is valid. I found no planner bound that uses the false one.
- The 4156 s figure used the smaller residual, so drop it. The 4396 s figure
  is also not a target: its plan has 4 routes but the last follows the final
  riffle, so only 3 of them mix.

## 3. A2: the ladder work was accurate but aimed at the wrong quantity

The c_k table, the intertwining and the k=6 Sturm bounds are careful, and
catching the float Durand–Kerner error was good work. But the shape ladder omits
the fiber extras, and an eigenvalue bound omits multiplicities, so even a proof
that rho_k <= (c/sqrt s)^k would not have produced a certificate. The previous
review's framing encouraged this; that is on the reviewer. The trace bound
handles all three gaps at once, including k > K.

## 4. A3: good, not finished

N=52, 99 and 100 now sit at 269–482 s. The general Lean theorem over
(n, m, k, X, r) is still pending, so only the N=99, eps=1/1000 row is
machine-checked.

## 5. Lower bound: suggestions

With U fixed, L becomes the main gap: 5176/228 is about 23x.

- **Useful exact fact:** in one GSR pass on s cards, each originally adjacent
  pair stays adjacent and in order with probability exactly 1/2 + 2^-s,
  whatever its position (checked by enumeration for s = 2..11).
- Let phi(g) be the probability that gap g holds an original adjacent pair. A
  pass costs at most one bit per gap in the pile, so sum log2 phi falls by at
  most s-1. Uniformity forces sum phi <= about 1 + 499*eps. With **no cuts**
  this sketch gives about 86 passes, 258 s, at eps=1/1000.
- Cuts destroy gaps directly, so a valid bound must charge for them. My rough
  estimate with cuts does not beat 228 s by itself. Treat this as an ingredient
  to combine with the support knapsack, not a ready bound.
- Test any new bound against the 50-action N=500 plan before formalizing it.
  (Correction, 2026-12-23: that plan has 50 riffle actions but 1100 **passes**.
  It does not contradict the 86-pass figure. Cuts can be charged; see the
  [2026-12-23 review](2026-12-23-progress-review.md).)
  That check would have caught section 1 at once.

## Prioritized next steps

1. **Correct the record** (sections 1 and 2): planner, tests, ledger table and
   the two proof notes. Small, and it comes first because the CLI is reporting
   an unproved bound.
2. **Wire in the trace certificate** and update the N=200, 500 and 503 rows,
   labelled "paper proof + exact Python, Lean pending". Moves U about 19–53x.
3. **N=1000:** the sharper dimension bound only (guide, section 5.4).
4. **Tighten U:** mixed pass counts, other tables, the 3-route eps=1/1000 plan.
5. **Lean:** trace certificate, then the general two-pile theorem.
6. **B2 lower bound:** now the larger share of the remaining gap once U is wired.

Stop: Q15+ ladders, labelled spectra, `hfix`, and the per-card participation
repair.

## Current intervals (reference profile unless noted)

| Row | L | U in planner | U with trace certificate | U/L after |
|---|---|---|---|---|
| N=500, 1/1000 | 228 | 230496 | 5176 | 22.7 |
| N=500, 1/100 | 228 | 190476 | 3576 | 15.7 |
| N=200, 1/1000 | 75 | 23564 | 1212 | 16.2 |
| N=200, 1/100 | 75 | 18956 | 1020 | 13.6 |
| N=503 (size-dep.), 1/1000 | 460.5 | 514249 | 12232.1 | 26.6 |
| N=503 (size-dep.), 1/100 | 460.5 | 425616 | 10760.9 | 23.4 |
| N=1000, 1/1000 | 513 | 1705276 | — | 3324 |
| N=1000, 1/100 | 513 | 1417156 | — | 2762 |
