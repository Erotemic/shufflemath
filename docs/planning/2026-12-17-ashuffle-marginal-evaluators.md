# Multi-pass GSR marginals via the inverse a-shuffle: verified evaluators, production-scale single card, and the D2 dependency closed (2026-12-17)

Operator-directed increment (priority: scalable multi-pass GSR marginals over
Hecke). Tool: `dev/human_shuffle_planner/ashuffle_marginal_probe.py` (pure
Python, exact rational arithmetic). The object: the exact law `Q =
batch_law(s, r)` of `r` sequential forward-GSR passes on `s` cards is the
**Bayer a-shuffle with `a = 2^r`** in the inverse/lifting representation —
independent uniform labels in `{0,...,a-1}`, stable sort. This replaces the
infeasible `batch_law(50, 16)` enumeration with combinatorial marginal
evaluators for exactly the information the §D2 coupled-pair DP consumes.

## Conventions (verified, not assumed)

The project's `forward_noise`/`riffle_step` realizes the FORWARD GSR; GPT's
binomial-convolution formula computes the INVERSE a-shuffle. The two laws are
inverse permutations, so the position kernel transposes:

* single card: `forward[i][y] = inverse[y][i]`;
* two cards: `forward[(i,j)][x][y] = inverse[(x,y)][i][j]` (the two-point
  function swaps source and target slots; for `x > y`,
  `inverse[(x,y)][u][v] = inverse[(y,x)][v][u]`).

Both relations verified **exactly** against literal deck enumeration:
single card for `s = 2..6, r = 1..3`; two cards for `s = 3..5, r = 1..2` plus
`s = 3,4` at `r = 3` (a = 8). A direct (untransposed) match fails at every
tested scale — the transpose is forced by the project's gather convention
`new[i] = old[perm[i]]`.

## Single-card evaluator — verified and production-scalable

The formula (card at position `i`, label `ell`; an earlier card precedes it iff
its label is `<= ell`, a later one iff `< ell`):

```
P(Y = y | i) = (1/a) sum_{ell=0}^{a-1}
    [ Bin(i, (ell+1)/a) * Bin(s-1-i, ell/a) ] (y).
```

**Scalability (the operator's power-sum route).** Expanding, each summand is a
polynomial in `ell` of degree `<= s-1` over the fixed denominator `a^s`:

```
P(Y=y|i) = (1/a^s) sum_{x1} C(i,x1) C(s-1-i,y-x1)
             * sum_{ell} (ell+1)^{x1} (a-1-ell)^{i-x1} ell^{y-x1}
                                  (a-ell)^{s-1-i-y+x1},
```

and the label sum is an exact integer power sum `S_j(a-1)` via the telescoping
recurrence `S_j(n) = [(n+1)^{j+1} - sum_{k<j} C(j+1,k) S_k(n)]/(j+1)`. Cost is
polynomial in `s` and **independent of `a`**: no label enumeration anywhere.
Verified: the power-sum evaluator equals the direct label enumeration exactly
for all tested `(s, a)` with `s = 2..6, a = 2..64`. At the **production scale
`s = 50, a = 65536`** the evaluator runs in ~34 s and the kernel is doubly
stochastic (all row and column sums exactly 1).

## Two-card evaluator — verified; scalable route identified but open

Conditioning on the labels `(ellA, ellB)` of cards at positions `i < j`, the
other `s-2` cards split by position into before-`i` / between / after-`j`
intervals; within an interval each label counts toward `rank_A`/`rank_B` per
the stable-sort rule (4-category multinomial with thresholds determined by
`(ellA, ellB)`), giving

```
rank_A = [ellB < ellA] + Before(<=ellA) + Between(<ellA) + After(<ellA)
rank_B = [ellA <= ellB] + Before(<=ellB) + Between(<=ellB) + After(<ellB)
```

convolved across intervals. Verified exactly against literal enumeration.
**Status:** the current implementation still enumerates the `a^2` label pairs,
so it is feasible for `a <= ~64` but NOT at `a = 65536`. The power-sum route
extends: the summand is piecewise polynomial in `(ellA, ellB)` (thresholds are
piecewise linear; case-split on the order pattern), so bivariate exact power
sums close it the same way. That extension is the next increment.

## The D2 dependency check — closed

`residual_pair_kernels(s, r)` (the §D2 pair-DP input builder) consumes exactly:

1. `alpha = uniform_component(s, r) = (a)_s / a^s` — **already closed-form**
   (falling factorial), scales to `s = 50`;
2. the 1-slot CARD-MAP marginal `single[u][v] = P_Q(card u moves to v)`, read
   off the inverse permutation;
3. the 2-slot CARD-MAP marginal `pair_rows[(u,v)][x][y] = P_Q(card u moves to
   x, card v moves to y)`.

**Bridge verified:** building `K1 = (single - alpha/s)/(1-alpha)` and
`K2 = (pair_rows - alpha/(s(s-1)))/(1-alpha)` purely from the a-shuffle
formulas (transposed single card, slot-swapped two cards) reproduces the
enumeration-based `residual_pair_kernels` output EXACTLY for `s = 4,5,6`. So
the DP's kernel input no longer requires `batch_law` enumeration — only the
two-card power-sum extension stands between it and production scale. At the
production parameters, `alpha = 0.98148`: 16 riffle passes on 50 cards leave a
98% uniform component, and the residual `R = (Q - alpha H)/(1-alpha)` carries
only ~1.85% of the mass — the pair-DP's contraction signal lives in that thin
residual.

## What this does and does not establish

*Verified (exact rational arithmetic):* the a-shuffle identity's marginal
consequences (single card, s = 2..6, r = 1..3; two cards, s = 3..5, r = 1..2,
plus a = 8 spot checks); the power-sum evaluator's exactness and a-independence;
production-scale kernel validity (doubly stochastic, valid residual K1); the
D2 bridge (K1/K2 from marginals == enumeration).
*Not yet:* the two-card power-sum extension (K2 at a = 65536); the §D2
pair-survival DP at (n = 500, p = 10, r = 16); Lean formalization of the
correspondence (operator sequence: enumeration verification first — done —
then Lean).
*Unchanged:* every incumbent and bound; the certified interval [228, 230496] s
with 121476 s conjectural. No claim here improves any bound; this is an
enabling computation for the upper-bound side.

## Next steps

1. **Bivariate power-sum two-card evaluator** (K2 at production scale) — the
   last missing input for the §D2 DP at (n=500, p=10, r=16).
2. **Run the §D2 pair-survival DP** with a-shuffle kernels; measure the exact
   per-macro decay and compare against the chained/proven and all-pairs/
   conjectural rates (the 121476 s certificate's mechanism check).
3. **Lean:** formalize `batch_law(s,r) = a-shuffle(2^r)` (inverse
   representation) and the marginal formulas against production semantics.

All numbers are synthetic-model computations; none is a human-time claim or a
Lean-certified theorem.