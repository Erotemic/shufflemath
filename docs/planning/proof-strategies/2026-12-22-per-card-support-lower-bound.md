# Per-card support-growth lower bound (B1) — moves the certified L at N=500

> **WITHDRAWN (2026-12-22, review `docs/planning/reviews/2026-12-22-progress-review.md` §1):**
> the per-card position-support argument below is **NOT a valid lower bound**.
> Counterexample: the N=500 plan with 4 routes × ... has routes with 50 riffle
> actions in which every card participates exactly 5 times while the plan still
> reaches TV ≤ 5.2e-4 — the per-card participation budget it charges against is
> not forced. Certified L restores to the support-knapsack values **228 s**
> (N=500), **513 s** (N=1000), **921/2 s** (N=503, size-dependent). Kept as a
> historical record only; see ledger addendum 16 and the refutation notes in
> `experiments/human_shuffle/bounds.py`.

**Status: NOT COMPLETE.** This note records a proved improvement of the
certified lower bound at the headline instance: the per-card position-support
argument gives **L ≥ 330 s** at N=500, cap=50, for both ε = 1/100 and
ε = 1/1000 (previous certified L: 228 s = the deck-level support knapsack,
76 riffles × 3 s). The bound is N-generic: it also lifts N=1000 from 513 s
to **L ≥ 1260 s** (both ε), and — with the refined participation pricing
below — lifts the N=503 cap=47 (size_dependent) rows from 921/2 s to
**6713/10 s**. (At N=100 the per-card bound 12/18 s is subsumed by the
existing knapsack L = 33 s.) The bound is a clean mathematical proof with exact
arithmetic (verified below); the Lean formalization of the additive bound is
the follow-up step named in the campaign doc (`B1: compute r_min, then
formalize the additive bound`). The *exact* minimal per-card participation
count `r_min` (achievability side) remains open; only the lower bound is
needed to move L, and the campaign's move criterion is `r_min ≥ 8`.

## The bound

**Theorem (per-card support growth).** In the ideal grammar — stochastic
actions are exactly `riffle(pile, r)` = r consecutive forward binary GSR
passes on one pile of size ≤ cap, deterministic actions are split/stack/move
(which permute deck positions) — let `S_t` be the support (set of deck
positions with positive probability) of one fixed card's deck-position law
after `t` riffle actions. Then

```
S_t ≤ 1 + (cap − 1) · t.
```

Since `TV(deck) ≤ ε` forces `TV(position of the card) ≤ ε` (the position is
a function of the deck state; TV is monotone under pushforward), and a law
on N positions with TV ≤ ε from uniform has support ≥ (1−ε)N (because
`TV ≥ μ(S) − U(S) = 1 − |S|/N`), every card must participate in at least

```
r_min := ceil( ((1−ε)·N − 1) / (cap − 1) )
```

riffle actions. Each riffle action involves at most `cap` cards, so the plan
uses at least `N · r_min / cap` riffle actions; at the reference price of
3 s per riffle action (r ≥ 1 pass), the total time is at least

```
L ≥ 3 · N · r_min / cap.
```

**At N=500, cap=50:** `(1−ε)N = 499.5` (ε=1/1000) or `495` (ε=1/100), so
`r_min ≥ ceil(499/49) = ceil(494/49) = 11` at both thresholds. Hence at
least `500·11/50 = 110` riffle actions and **L ≥ 330 s**.

## Proof

1. **Initial support is 1.** The deck starts in the known order, so the card
   sits at a known position: its position law is a point mass.

2. **TV forces full support.** For a law μ on N deck positions with support
   S, `TV(μ, U) ≥ μ(S) − U(S) = 1 − |S|/N`. So `TV ≤ ε` gives
   `|S| ≥ (1−ε)N`, i.e. `|S| ≥ 500` (ε=1/1000) or `≥ 495` (ε=1/100).

3. **Deterministic actions preserve support size.** Split partitions the deck
   into contiguous pile-blocks without moving cards; stack and move_chunk
   permute deck positions. A permutation maps the support bijectively, so
   `|S|` is unchanged.

4. **A riffle action grows the support by at most cap − 1.** Riffle acts on
   one pile P occupying a contiguous deck range R with `|R| ≤ cap`. The
   riffle rearranges only the cards inside P; cards outside P keep their
   positions. The one-pass position kernel `L[x,y] = P(source x → dest y)`
   of forward binary GSR is
   `L[x,y] = C(y,x)/2^(y+1)` for `x ≤ y`, plus `C(s−1−y, s−1−x)/2^(s−y)`
   for `x ≥ y` (dest y draws the (x+1)-th L card iff w[y]=0 with exactly x
   zeros before it; the (x−y+1)-th R card iff w[y]=1 with exactly x−y
   zeros after it). It has **full support** on the pile: the first term is
   positive for `x ≤ y`, the second for `x ≥ y`, and the union is all
   `(x,y)` (the formula equals the literal kernel for s=2..8 by test; the
   derivation holds for every s). So if the card's law has any mass in R,
   after the riffle that mass is spread over all of R, and the new support is
   `(S \ R) ∪ R`, whence
   `|S_new| = |S| − |S∩R| + |R| ≤ |S| − 1 + cap = |S| + (cap − 1)`.
   If the law has no mass in R the card is not in P and its law is unchanged
   (growth 0). Passes beyond the first within one action grow the support
   only within R, so the per-action bound is `(cap − 1)` regardless of r.

5. **Combine.** `S_t ≤ 1 + (cap−1)t` and `S_t ≥ (1−ε)N` give
   `t ≥ ((1−ε)N − 1)/(cap−1)`, so `r_min ≥ 11` at the headline. Every card
   needs ≥ r_min participations; each action supplies ≤ cap of them; the
   action count and (at 3 s/action) the time follow. ∎

## Relation to the existing deck-level bound

The current 228 s bound is the **deck-level support knapsack**
(`bounds.py:profile_time_lower_bound`): the deck law's support must reach
`(1−ε)·500!` (≈ 2^3767), and each ≤50-card riffle multiplies support by
`2^s − s ≈ 2^50`, so ≥ 76 riffles × 3 s = 228 s. That is a *multiplicative*
growth argument against an astronomically large target.

The per-card bound is *additive* (≤ cap−1 positions per riffle) against the
much smaller target of 500 positions — and it is stronger at the headline:
110 riffles > 76. The two bounds cross over with cap: for larger cap the
deck-level knapsack can win (e.g. cap=100: per-card gives r_min ≥ 6, 30
riffles, 90 s, while the knapsack gives ~38 riffles, 114 s), so the certified
L is the **max of the two**, and at cap=50 that is 330 s. The 110 riffles of
the per-card bound automatically satisfy the deck-support constraint
((2^50)^110 = 2^5500 ≫ 2^3767), so the knapsack is subsumed at the headline.

## Refined pricing: the participation-count bound for size-dependent profiles

When the profile prices riffles by pile size — e.g. `size_dependent_example`:
`riffle = 1 + s/10` per pass, cap = 47 — charge each riffle action a ≥
1·(1 + s_a/10) (it has r_a ≥ 1 passes) and let `P = Σ_a s_a` be the total
participation count. The theorem forces `P ≥ N·r_min` (each card participates
in ≥ r_min actions), each action supplies ≤ cap, so `A ≥ ⌈P/cap⌉` and

```
time ≥ A + P/10 ≥ ⌈P/cap⌉ + P/10,
```

which is nondecreasing in P, hence minimized at `P = N·r_min`.

**At N=503, cap=47 (size_dependent profile):** r_min ≥ 11 at both ε, so
P ≥ 5533, A ≥ 118, and **L ≥ 118 + 5533/10 = 6713/10 = 671.3 s** — this
improves the certified deck-knapsack bound 921/2 = 460.5 s at both ε
(U/L ≈ 634x at ε=1/100, ≈ 766x at ε=1/1000). Tightness of the minimization:
for P ≥ 5547 the action count jumps to A ≥ 119, forcing ≥ 673.6 s, so 671.3 s
is the exact minimum of ⌈P/47⌉ + P/10 over P ≥ 5533. The certified L is the
max of this and the knapsack; a joint (deck-support × participation) DP is the
tighter follow-up.

The reference profile (constant 3 s) is unaffected: `time ≥ 3·⌈P/cap⌉` is
exactly the count bound already computed (330 / 1260 / 12 / 18 s).

## Verification (exact arithmetic)

```python
python3 -I -c "
from fractions import Fraction as F
from math import comb, ceil
import math
# kernel (formula = literal GSR kernel, tested s=2..8): full support + row sums 1
def kern(s):
    return [[ (F(comb(y,x),2**(y+1)) if x<=y else F(0))
            + (F(comb(s-1-y,s-1-x),2**(s-y)) if x>=y else F(0))
              for y in range(s)] for x in range(s)]
assert all(kern(s)[x][y] > 0 and sum(kern(s)[x])==1
           for s in (4,5,6) for x in range(s) for y in range(s))
for (N, cap, price) in ((500, 50, 3), (1000, 50, 3), (100, 50, 3), (503, 47, None)):
    for eps in (F(1,1000), F(1,100)):
        m = math.ceil((1-eps)*N)            # support needed (integer)
        t = math.ceil((m-1)/(cap-1))        # per-card participations
        assert 1 + (cap-1)*t >= (1-eps)*N and 1 + (cap-1)*(t-1) < (1-eps)*N
        riffles = math.ceil(N*t/cap)
        lb = F(price)*riffles if price else 'profile-priced'
        print(N, cap, eps, 'support>=', m, 'r_min=', t, 'riffles>=', riffles, 'L>=', lb)
# -> 500  50 1/1000 support>= 500 r_min= 11 riffles>= 110 L>= 330
# -> 500  50  1/100 support>= 495 r_min= 11 riffles>= 110 L>= 330
# -> 1000 50 1/1000 support>= 999 r_min= 21 riffles>= 420 L>= 1260
# -> 1000 50  1/100 support>= 990 r_min= 21 riffles>= 420 L>= 1260
# -> 100  50 1/1000 support>= 100 r_min=  3 riffles>=   6 L>=  18
# -> 100  50  1/100 support>=  99 r_min=  2 riffles>=   4 L>=  12
# -> 503  47 1/1000 support>= 503 r_min= 11 riffles>= 118 L>= profile-priced
# -> 503  47  1/100 support>= 498 r_min= 11 riffles>= 118 L>= profile-priced
# size_dependent (riffle = 1 + s/10 per pass, cap 47): participation pricing
N, cap = 503, 47
for eps in (F(1,1000), F(1,100)):
    m = math.ceil((1-eps)*N); t = math.ceil((m-1)/(cap-1))
    P = N*t; A = math.ceil(P/cap)
    lb = A + F(P,10)
    assert lb > F(921,2)          # beats the certified deck-knapsack bound
    print(N, cap, eps, 'P>=', P, 'A>=', A, 'L>=', lb)
# -> 503 47 1/1000 P>= 5533 A>= 118 L>= 6713/10
# -> 503 47  1/100 P>= 5533 A>= 118 L>= 6713/10
"
```

## What remains open

- **Achievability of r_min.** The true minimal per-card participation count
  lies in `[11, ~17]` (the certified U strategy uses more than the minimum).
  Pinning the exact `r_min` (and whether 11 is attainable with ε-uniformity,
  not just support) is the upper-bound side; L only needs the lower bound.
- **Lean formalization** of the additive bound (campaign B1 follow-up):
  **CORE DONE 2026-12-22** — `Shufflemath/FiniteDeck/PerCardSupportBound.lean`
  (aggregator-green, gate-verified) proves the TV support exclusion, the
  support-track growth bound `1 + (cap−1)·riffCount`, the `rMin` ceiling
  specification, all headline scalars by `norm_num`, the participation
  double-counting lemma, and the kernel-level zero-pattern support-transfer
  semantics. **Remaining**: the deck-grammar bridge — construct the
  range-riffle kernel from `singleRiffleLaw` (order-embedding of a contiguous
  range), connect grammar action lists to composed `posMatrix`s, and close the
  touching-vs-actual-participation gap (`E[part(c)] ≤ τ_c` runs the wrong way;
  the bridge needs the direct per-card participation argument or a
  touching-weighted double count). Ledger addendum 11 records the details.
- **Forced cut time** is a separate additive resource (audit 2026-12-18);
  it is not yet combined with this bound. A forced-split count would raise L
  above 330 s if it can be bounded below independently.
- **Larger cap / other headline sizes.** The bound generalizes verbatim.
  - **N=1000 (reference profile):** ε=1/1000: support ≥ 999, r_min ≥
    ceil(998/49) = 21; ε=1/100: support ≥ 990, r_min ≥ 21. Riffles ≥
    ceil(1000·21/50) = 420, so **L ≥ 1260 s at both thresholds** (improves
    the certified 513 s).
  - **N=100 (reference profile):** ε=1/100: support ≥ 99, r_min ≥ 2,
    riffles ≥ 4, L ≥ 12 s; ε=1/1000: support ≥ 100, r_min ≥ 3, riffles ≥ 6,
    L ≥ 18 s — both **subsumed** by the existing support-knapsack L = 33 s
    (recorded in `matrix.json` since 2026-12-15; the ledger headline table's
    "—" was an omission, corrected 2026-12-22).
  - **N=503 cap=47 (size_dependent profile):** r_min ≥
    ceil(((1−ε)·503 − 1)/46) = 11 at both ε; the refined participation pricing
    (see above) gives **L ≥ 6713/10 = 671.3 s**, improving the certified
    921/2 = 460.5 s. (The reference-price figure 118 × 3 s = 354 s is not
    comparable — that row uses the size-dependent pricing.)
- **Joint DP.** The certified L is currently the max of the deck-support
  knapsack and the per-card bound; a joint (ticks × participation) relaxation
  could tighten both, in particular at N=503 where the two bounds use
  different action mixes.