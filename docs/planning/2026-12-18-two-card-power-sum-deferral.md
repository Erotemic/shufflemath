# Bivariate power-sum two-card evaluator: analyzed and deferred (2026-12-18)

Companion note to `2026-12-17-ashuffle-marginal-evaluators.md`, which lists the
**bivariate power-sum two-card evaluator** (the K2 tensor at production scale
`a = 65536`) as "the next increment" and the last missing input for the §D2
pair-survival DP at (n = 500, p = 10, r = 16).  This note records a scaling
analysis of that extension and the decision to **defer** it, so a future
session does not re-derive the same obstruction.  Operator direction 3 (GPT
feedback): *"prioritize scalable multi-pass GSR marginals over Hecke"* — the
single-card power-sum evaluator is done and production-scalable; this note is
about the two-card step.

## What was established (the route is real, the obstacle is organization)

The two-card evaluator conditions on the labels `(ellA, ellB)` of the cards at
positions `i < j`; the other `s−2` cards split by position into before-`i` /
between / after-`j` intervals, and within an interval each label counts toward
`rank_A`/`rank_B` per the stable-sort rule (a 4-category multinomial with
thresholds determined by `(ellA, ellB)`), convolved across intervals.  The
current implementation **enumerates the `a²` label pairs**, so it is feasible
for `a ≲ 64` but not at `a = 65536`.

The power-sum route extends in principle: the summand is **piecewise
polynomial in `(ellA, ellB)`** (the thresholds are piecewise linear), so
case-splitting on the order pattern of `(ellA, ellB)` and using bivariate
exact power sums closes it the same way the single-card route does.  The
**region case-split is clean** — this part is not the problem.

## The obstruction (why it is deferred, not abandoned)

The cost is not in the case-split but in the **convolution**:

* Each interval contributes a generating function, and the rank law is a
  **triple convolution of interval generating functions**.  There is no cheap
  organization of this triple convolution at the production dimension — the
  naive organization is what makes the `a²` enumeration unavoidable, and the
  power-sum expansion does not collapse it to a single closed form the way the
  single-card (single-interval) case does.
* Scaling-analysis estimate: the **K2 tensor alone is on the order of
  3·10⁶ exact rationals** at production parameters, and the **§D2 pair-DP
  downstream is on the order of 10¹⁰ exact rational operations** — and the DP
  needs **its own reorganization** before it is practical at all, independent
  of the two-card evaluator.  (These are order-of-magnitude estimates from the
  scaling analysis, not measured runtimes; the point is the regime, not the
  digits.)

So the two-card evaluator is not a small extension of the single-card one: it
requires (i) a non-naive organization of the triple convolution and (ii) a
separate reorganization of the production D2 DP.  Neither is a routine
increment.

## Decision

**Defer** the bivariate power-sum two-card evaluator (and, with it, the §D2
pair-survival DP at production scale) in favor of the scalable multi-pass GSR
marginal direction the operator prioritized.  The single-card power-sum
evaluator remains verified and production-scalable; the D2 bridge
(`K1`/`K2` from marginals == enumeration for `s = 4,5,6`) remains verified.
Revisit the two-card step only with a concrete organization of the triple
convolution — not by re-running the same scaling analysis.

## What this does not change

No bound, incumbent, or certificate is touched by this note.  The certified
interval is unchanged: **[228, 230496] s proven, 121476 s conjectural**.  This
is a scoping decision about which upper-bound computation to pursue, recorded
so the deferral rationale survives the session.