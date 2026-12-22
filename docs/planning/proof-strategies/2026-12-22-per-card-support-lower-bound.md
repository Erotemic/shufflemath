# Per-card support-growth lower bound (B1) — moves the certified L at N=500

**Status: NOT COMPLETE.** This note records a proved improvement of the
certified lower bound at the headline instance: the per-card position-support
argument gives **L ≥ 330 s** at N=500, cap=50, for both ε = 1/100 and
ε = 1/1000 (previous certified L: 228 s = the deck-level support knapsack,
76 riffles × 3 s). The bound is N-generic: it also lifts N=1000 from 513 s
to **L ≥ 1260 s** (both ε) and establishes first lower bounds at N=100
(**12 s / 18 s**); the N=503 cap=47 rows need per-profile pricing (see below). The bound is a clean mathematical proof with exact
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
   positions. The one-pass position kernel
   `M[x,y] = C(x,y)/2^(x+1) + C(s−1−x, s−1−y)/2^(s−x)` has **full support**
   on the pile: the first term is positive for `y ≤ x`, the second for
   `y ≥ x`, and the union is all `y` (verified numerically at s=4,5,6; the
   formula gives it for every s). So if the card's law has any mass in R,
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

## Verification (exact arithmetic)

```python
python3 -I -c "
from fractions import Fraction as F
from math import comb, ceil
import math
# kernel full support + rows sum to 1, s=4,5,6 (formula-checked for all s)
def kern(s):
    return [[ (F(comb(x,y),2**(x+1)) if y<=x else F(0))
            + (F(comb(s-1-x,s-1-y),2**(s-x)) if (s-1-y)<=(s-1-x) else F(0))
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
"
```

## What remains open

- **Achievability of r_min.** The true minimal per-card participation count
  lies in `[11, ~17]` (the certified U strategy uses more than the minimum).
  Pinning the exact `r_min` (and whether 11 is attainable with ε-uniformity,
  not just support) is the upper-bound side; L only needs the lower bound.
- **Lean formalization** of the additive bound (campaign B1 follow-up): the
  ingredients exist — `SingleRiffleMarginal.lean`, `PositionKernel.lean`
  (full-support kernel + composition), and the support/knapsack plumbing.
- **Forced cut time** is a separate additive resource (audit 2026-12-18);
  it is not yet combined with this bound. A forced-split count would raise L
  above 330 s if it can be bounded below independently.
- **Larger cap / other headline sizes.** The bound generalizes verbatim.
  - **N=1000 (reference profile):** ε=1/1000: support ≥ 999, r_min ≥
    ceil(998/49) = 21; ε=1/100: support ≥ 990, r_min ≥ 21. Riffles ≥
    ceil(1000·21/50) = 420, so **L ≥ 1260 s at both thresholds** (improves
    the certified 513 s).
  - **N=100 (reference profile):** ε=1/100: support ≥ 99, r_min ≥ 2,
    riffles ≥ 4, **L ≥ 12 s**; ε=1/1000: support ≥ 100, r_min ≥ 3,
    riffles ≥ 6, **L ≥ 18 s** (new lower bounds; the matrix row currently
    has no certified L).
  - **N=503 cap=47:** r_min ≥ ceil(((1−ε)·503 − 1)/46) = 11 at both ε and
    at least ceil(503·11/47) = 118 riffle actions — a *combinatorial* count,
    independent of the profile. But the certified matrix rows for N=503
    cap=47 use the **size_dependent** profile (certified L = 921/2 = 460.5 s),
    whose riffle cost varies with pile size, so the time bound requires that
    profile's pricing; the reference-price figure (118 × 3 s = 354 s) is not
    comparable to that row. Wiring the per-card bound into
    `bounds.py:profile_time_lower_bound` with per-profile tick costs is the
    follow-up that decides whether N=503's L improves.