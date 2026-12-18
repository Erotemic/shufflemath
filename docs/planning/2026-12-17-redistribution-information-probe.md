# Redistribution-information probe: the entropy knapsack is dominated, membership accounting caps at the deck bound, and the cell fiber is the real routing obstruction (2026-12-17)

Research increment for **operator direction 2** (lower-bound improvements):
the entropy-knapsack relaxation and redistribution-information accounting,
tested on small exact examples before any Lean investment. Tool:
`dev/human_shuffle_planner/redistribution_info_probe.py` (pure Python, exact
rational arithmetic with 60-digit decimal logs for the irrational entropies;
runs in ~40 s). The candidate theorems are (A) entropy continuity, (B)
entropy-by-support domination, (C) membership-pattern accounting for
cut-and-route macros, and (D) the deck-vs-membership bound comparison.

**Headline result: the information-theoretic lower-bound toolkit is exhausted
at the incumbent 228 s support-knapsack bound.** Every quantity in direction 2
(entropy knapsack, membership entropy, cell-fiber reach) is provably
*dominated* by the deck-support count already in `bounds.py`. No improvement
to the certified interval [228, 121476] s at N=500 from these bounds; two
candidate improvement routes are closed with theorems, and the one genuinely
new obstruction (the cell fiber) recovers direction 1's mixing dichotomy from
the membership side.

## (A) Entropy continuity — verified (scaffold F1 ingredient)

For any law within TV ≤ ε of uniform on m outcomes,

```
H(mu) >= log2(m) - h(eps) - eps*log2(m-1)        (h = binary entropy).
```

Verified on the extremal one-atom-raised family (which achieves TV = ε
exactly and is the most concentrated admissible law) for m ∈ {4, 6, 8, 12} ×
ε ∈ {1/10, 1/100, 1/1000}. All 12 cases hold with positive margin; the tightest
margin is +1.3e-02 at ε = 1/1000. This is the inequality that converts a TV
target into an entropy deficit — it is correct, and it is exactly what makes
the entropy knapsack a *weaker* relaxation than the support knapsack below.

## (B) Entropy is dominated by support — the entropy knapsack can never beat the support knapsack

For every distribution, `H <= log2(support)`, with equality iff uniform on the
support. The forward GSR noise on s cards has entropy

```
h_s = s - (s+1) log2(s+1) / 2^s          (verified: closed form matches the
                                           literal word law to < 1e-30, s=2..14)
```

and support `2^s - s`. **`h_s < log2(2^s - s)` strictly for every s >= 2**
(gap 1.89e-01 at s=2, monotonically shrinking to 2.34e-03 at s=14, → 0 as s
grows but never reaching 0: the noise law is never uniform on its support).
Hence for any schedule, replacing the support target `prod (2^s_i - s_i) >=
(1-eps) N!` by the entropy target `sum h_{s_i} >= deficit` weakens every
per-riffle constraint: the entropy knapsack is *implied by* the support
knapsack and can never certify a longer time bound. This makes the operator's
"the single-riffle entropy deficit is negligible at s=50" note exact: at s=50
the deficit is `(s+1) log2(s+1)/2^s ~ 5.7e-14` bits.

**Knapsack comparison at N=500, ε=1/1000 (reference profile, cap 50):**

| relaxation | bound | mechanism |
|------------|-------|-----------|
| support knapsack (`bounds.profile_time_lower_bound`) | **228.0000 s** | 76 ticks, product `2^s - s >= (1-eps)·500!` |
| entropy knapsack (deficit / best bits-per-second) | **225.8145 s** | deficit 3763.57 bits (`log2(500!) ~ 3767`), best size s=50 |

The entropy bound is 99.04% of the support bound — strictly weaker, exactly as
(B) predicts. The entropy-knapsack route is **closed as an improvement
mechanism** at every deck size and profile.

## (C) Membership-pattern (redistribution) accounting

The pile-membership pattern (which cards sit in each position block, sorted)
is a **projection** of the deck, so `TV(mem) <= TV(deck)` by data processing:
a redistribution bound is a *necessary* condition, never stronger than the
full-deck TV bound. What the accounting does provide is an exact description
of the redistribution dynamics. Composing the fixed cut-and-route macro
(within-pile forward GSR, then the deterministic chunk-stack route) into the
evolving exact deck distribution and projecting:

**Verified caps, all three tables, all macros:**

1. membership entropy `H(mem_m) <= log2(N!/prod n_j!)` (the uniform
   membership entropy — a projection never exceeds it);
2. entropy accumulation `H(mem_m) <= m * sum_i h_{n_i}` (data processing: the
   deck entropy grows by at most the riffle noise per macro);
3. macro-1 reach: membership support `<= min(riffle product, cell fiber)`,
   where the **cell fiber** is `(prod_i n_i!)/(prod_ij c_ij!)` — the strategy
   doc D count, and exactly the operator's "routing exposes at most
   `log2(n_i!/prod c_ij!)` bits" quantity.

**The cell fiber is a genuine obstruction and recovers the mixing dichotomy.**
The (3,3) block-swap table `[[0,3],[3,0]]` has fiber = 1: membership *never*
spreads — H = 0 and TV(mem) = 0.95 constant across 3 macros while the deck
support grows 25 → 36 (≪ 720 target). This is direction 1's non-mixing
dichotomy (`c = 1`, `<H_A,H_B> != S_N`) seen from the membership side: the
fiber is 1 exactly when every pile sends all its cards to a single destination
block (a relabeling route), and then the membership pattern is a constant.
For mixing tables the fiber bounds the per-macro redistribution: (2,2,2)
cyclic (fiber 8): H grows 2.4338 → 3.4986 → 4.3614 toward the uniform 6.4919,
TV(mem) 0.911 → 0.732 → 0.666, deck support 8 → 64 → 360; (2,2) dense
(fiber 4): H 1.6226 → 1.9805 toward 2.5850, TV(mem) 0.4375 → 0.3958.

**Routing is not the bottleneck: the GSR noise is.** The operator's routing
exposure bound `log2(n_i!/prod c_ij!)` per pile is *looser* than the riffle's
own entropy injection `h_{n_i}`: at 10 piles of 5, routing can expose
`sum log2(5!) = 69.07` bits per macro while the within-pile GSR injects only
`10 * h_5 = 45.15` bits (and at realistic sizes the gap widens: `h_50 = 50`
vs a 50-card pile's routing exposure). Since membership entropy must climb to
~145 bits (10×5) before it can approach uniform, the *shuffle*, not the
route, sets the redistribution rate. The cell fiber only binds when it drops
below the riffle product — i.e., for near-relabeling tables.

## (D) Bound comparison: deck support dominates membership fiber everywhere

Minimum macro counts to the (1-ε)·N! target at ε = 1/1000:

| config | deck-support macros | membership-fiber macros |
|--------|--------------------:|------------------------:|
| N=6 (3,3) block-swap | >= 3 | NON-MIXING (fiber 1: membership never spreads) |
| N=6 (2,2,2) cyclic | >= 4 | >= 3 (optimistic: fastest-possible fiber growth) |
| N=4 (2,2) dense | >= 3 | >= 2 (optimistic) |

The deck count dominates in every case, as (B)/(C) predict: the membership
bound is a projection, and even the *optimistic* fiber-growth count (which
assumes the membership support multiplies by the full fiber each macro,
faster than the true dynamics) cannot exceed the deck-support count.

## What this does and does not establish

*Verified (exact rational arithmetic; the small-deck enumerations are exact,
the entropy logs are 60-digit decimal approximations of exact rationals):*
(A) the entropy-continuity inequality on the extremal family; (B) strict
domination `h_s < log2(2^s - s)` for s = 2..14 and the closed-form match to
1e-30; (C) all three membership caps on three tables including the non-mixing
block swap; (D) deck-support dominance of the fiber counts.
*Theorem-level facts (standard, used but not re-proved here):* `H <=
log2(support)` with equality iff uniform; data processing under projection and
post-composition; the multinomial cell-fiber count.
*Closed routes:* the entropy knapsack (dominated by the support knapsack at
every scale); membership/redistribution as a *stronger-than-deck* bound (it is
a projection, strictly weaker); routing exposure as the binding constraint
(looser than the GSR injection at every realistic size).
*New obstruction, weaker than the incumbents:* the cell fiber
`(prod n_i!)/(prod c_ij!)` is a real per-macro membership restriction that
recovers the mixing dichotomy combinatorially (fiber 1 ⟺ relabeling route ⟺
membership never spreads), but its bound on macro counts is dominated by the
deck-support count everywhere tested.
*Unchanged:* every incumbent and bound in the H2/H3 ledger rows. The
information-theoretic lower-bound toolkit caps at the 228 s support knapsack;
improving the certified interval requires a deck-level spectral/structural
argument (direction 1's isotypic/Hecke route, the documented open problem),
not more information counting. No Lean changes in this increment.

## Next steps

1. **Upper-bound side (standing direction):** the deterministic all-pairs
   121476 s incumbent remains the only deterministic certificate; the gap
   [228, 121476] s is open. Feasible-schedule improvements are not blocked by
   any result here.
2. **Direction 1 continuation:** the isotypic/Hecke eigenvalue computation for
   the coset-intersection matrix remains the leading open route to a
   deck-level bound — and, per (B)/(C) above, the *only* remaining route to
   improving the lower bound at N=500.

All numbers are synthetic-model computations on the ideal/finite-GSR models;
none is a human-time claim or a Lean-certified theorem.