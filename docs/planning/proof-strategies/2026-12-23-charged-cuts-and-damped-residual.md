# Hint guide: charge the cuts, damp the early error

**Date:** 2026-12-23. **Author:** Claude Opus 5.6.
**Status:** paper proofs plus exact Python; not Lean, not independently reviewed.
**Moves both sides:** N=500, eps=1/1000 goes from [228, 5041] to **[285, 4672]**.

| Row (reference profile unless noted) | L now | L here | U now | U here |
|---|---|---|---|---|
| N=500, 1/1000 | 228 | **285** | 5041 | **4672** |
| N=500, 1/100 | 228 | **264** | 3528 | **3435** |
| N=1000, 1/1000 | 513 | **607** | 24556 | **24016** |
| N=1000, 1/100 | 513 | **589** | 19744 | **19738** |
| N=200, 1/1000 | 78 | **102** | 1188 | **1134** |
| N=200, 1/100 | 75 | **87** | 984 | **927** |
| N=100, 1/1000 and 1/100 | 33 | **43 / 40** | 482 / 305 | - |
| N=99, 1/1000 and 1/100 | 33 | **43 / 37** | 482 / 296 | - |
| N=52, both | 15 | **22** | 434 / 269 | - |
| N=503 size-dep., 1/1000 | 460.5 | **535.9** | 10231.7 | **9841.5** (see 3) |
| N=503 size-dep., 1/100 | 460.5 | **492.9** | 7305.2 | **7299.6** (see 3) |

Checkers: `experiments/human_shuffle/bounds.py` (since 2026-12-24 with the stronger count of [surviving pairs](2026-12-24-surviving-pairs.md)) and
`damped_residual_plan.py`. Tests: `tests/test_surviving_pairs.py`, `tests/test_human_shuffle_bounds.py`.

## 1. Lower bound: cuts can be charged

### 1.1 The recorded refutation is a units error

Addendum 19 says the N=500 plan reaches eps with "50 passes < 86". That plan has
50 riffle **actions**, each of r = 22 passes, so **1100 passes** (1055 in the
current one). It does not contradict 86 passes. The 2026-12-22 review's phrase
"50-action plan" invited the mix-up. B2 is not blocked.

What is true: the no-cuts argument says nothing about plans with cuts, and one
step in addendum 19 needs repair. "phi'(g) <= alpha phi(g) + gain" is not a
per-gap statement, because a surviving pair moves to another gap. 1.2 fixes both.

### 1.2 The argument

Fix a script in the ideal grammar. Let phi(g) = P(gap g, inside a pile, holds
some pair x, x+1 in order). Initially phi = 1 at all n-1 gaps.

**Lemma (doubly stochastic).** In one pass on s cards let A(g,g') be the
probability that a pair adjacent in order at gap g is adjacent in order at g'.
Every row sum **and every column sum** of A is a := 1/2 + 2^-s.
- Row: the survival fact you proved in addendum 19.
- Column: output gap g' holds two formerly adjacent cards iff letters g', g'+1
  are equal (probability 1/2), or they are 0,1 and the word is 0^c 1^(s-c) with
  c = g'+1 (one word).

So A = a M with M doubly stochastic, and the new phi' >= a M phi pointwise. Pairs
that become adjacent only add. The pass is independent of the past.

**Potential.** For an integer K >= 1 put z = 2^K - 1, h(t) = log2(1 + z t),
H = sum over gaps of h(phi(g)). h is increasing, concave, h(0) = 0, h(1) = K.

- *Pass on s cards:* H falls by less than s-1. Jensen with M doubly stochastic
  gives sum h((M phi)(g')) >= sum h(phi(g)), and h(t) - h(a t) < 1 since a > 1/2.
- *Cut:* removes one gap, so H falls by at most **K**.
- *Stack, move:* H does not fall. `route_fixed` is priced as cuts, stacks, moves.
- *End:* TV <= eps gives phi(g) <= 1/n + eps, so H <= (n-1) h(1/n + eps).

With c cuts and passes on s_1, s_2, ... cards, for **every** K:

    sum_i (s_i - 1) + K c  >=  (n-1) [ K - log2(1 + z (1/n + eps)) ].

This is the missing charge: a cut destroys one gap, worth at most K bits. A
50-card pass can destroy 49 bits. Log alone has no finite cut charge; capping it
at slope z does.

### 1.3 Handling is not free either

- The script starts and ends with one pile, so **#stacks = #cuts**.
- Every card must be riffled at least once, else its final position is
  deterministic and TV >= 1 - 1/n.
- Hence at least ceil(n/cap) - 1 cuts. Potential proof: let u_i be the number of
  not-yet-riffled cards in pile i, and P = sum_i max(0, ceil(u_i/cap) - 1). A cut
  lowers P by at most 1. A stack does not lower P. A riffle needs u_i <= cap,
  where the term is already 0. P goes from ceil(n/cap) - 1 to 0.

At N=500 that is 9 cuts and 9 stacks, 36 s, valid **on top of the support
knapsack too**: 228 + 36 = 264. Minimise riffle time + (cut+stack) c over c, with
the best K for each c: 83 passes + 9 cuts = 285.

### 1.4 What to do

1. Move the checker into `bounds.py`, use it in `_knapsack_lower`, update rows.
2. Lean. All of it is finite and elementary: two word counts, Jensen for a
   doubly stochastic matrix, a potential over a script. Work with the product
   form prod(1 + z phi(g)) over Rat; no logarithms are needed.
3. Then sharpen it. The next step looks like about one more bit per gap:
   **for every antisymmetric F(a,b) = -F(b,a), the vector psi(g) = E F(card at g,
   card at g+1) satisfies psi' = (1/2) M psi exactly**, no gain term. (Unequal
   letters cancel under swapping them; total checked for s <= 8.) With F = sign,
   uniform has psi = 0, so the final target is 2 eps per gap, not 1/n + eps.
   *Open:* stacking can create negative gaps that cancel positive ones, so the
   concave step fails as written. Charge those at the stack.
4. Further out: one cut costs 4 s and buys at most K bits, and the bound picks
   the minimum 9 cuts. The real plans use hundreds. A bound that sees why
   *routing* is needed (cards must change piles) is where the large factor is.

## 2. Upper bound: early riffles can be sloppy

The flat residual (R+1) * sum d charges an error in round 1 as much as one in the
last round. The later ideal rounds shrink it.

Let c_k bound the ideal k-route chain from any start (c_0 = 1), and D_j be the TV
error of phase j. Replace phases by ideal ones from first to last. The error of a
phase with k routes still to come then passes through k ideal (route, phase)
steps. The first only turns a fixed deck into a uniform-within-piles allocation;
the other k-1 mix. Two starts therefore end within 2 c_{k-1}, so

    TV <= c_R + sum_j w_j D_j,   w = 1 for k = 0,   w = min(1, 2 c_{k-1}) for k >= 1.

Also use D_j = 1 - prod_i (1 - d_{n_i}(r_i)), slightly below the sum.

At N=500, R=4 the weights are 0.0022, 0.12, 1, 1, 1, and passes per phase become
122, 180, 210, 210, 210 instead of 5 x 211.

**You already have the theorem.** `weightedTelescope` in
`Shufflemath/Perturbation.lean` is exactly this bound, for any kernels, any
length, any number of piles. The planner has been using its `crudeTelescope`
special case.

Further savings, in order of promise:
- **Better c_1 and c_2.** The trace bound is useless at one route, so w = 1 for
  the last three phases, which hold 630 of the 932 passes. Any c_1 < 1/2 helps.
- **Coarser error before a route.** After phase j comes a route and an ideal
  phase, so only *which slice* each card lands in matters, not the order inside a
  slice. The projected riffle error is at most d and probably smaller. One pass
  saved per pile per phase is worth 30 s at N=500. Unproved; measure it first.

## 3. A pricing bug to fix first

`apply_action` for `route`/`route_fixed` prices destination stacks with
`total = 0` before looping over `recv[1:]`; it should start at `recv[0]`. The
comment above it says "actual cumulative size". Constant prices are unaffected.
Under `size_dependent_example` the undercharge is **9.2 s per route** at N=503,
so both the current U values there and the ones in the table are too low by about
28 s (3 routes) or 37 s (4 routes). Test it by comparing a route with the same
cuts, moves and stacks written out.
