# Clumpy riffles: the exact law on small decks, and why a U bound is still missing

> The planner has the exact law for at most 7 cards since then (`clumpy.py`). The pass counts in the table below are one too high: the script counted the
> unshuffled deck as the first pass. For n = 5, 6, 7 they are 7, 8, 8 at 1/2, 11 at 3/5 and 18 at 7/10; at 9/10 and n = 5 it takes 132 passes.
> **Corrected 2026-12-25**, see section 2 of the [review](../reviews/2026-12-25-progress-review.md): at stay = 9/10 and n = 5 TV is 0.23 after 40 passes, not above 0.5;
> independence of n is not shown; the union bound is refuted at stay = 3/5, not by the example at 1/3.

Task C (`human-time-planner-ledger.md`): U for clumpy riffles, first for one hand.
Milestone M4. Finished when the planner accepts `stay` for U on one-hand decks.

## The model (exact, from `tests/test_clumpy_riffles.py`)

A pass is a word `w` in `{0,1}^s` with

```
P(w) = 1/2 * stay^{#agreements} * (1 - stay)^{#disagreements}
```

(the first letter is fair; each later letter equals the previous with probability `stay`).
The cut is `k = #zeros(w)`; letter 0 takes the next card of the upper packet `deck[0:k]`,
letter 1 of the lower packet `deck[k:]`. `stay = 1/2` is GSR. This is the law behind
`WordLaw.clumpy` / `keeps_clumpy` in `Shufflemath/HumanTime/Keeping.lean` (L side only).

## Exact law of r clumpy riffles on small decks (exact Fractions, `/tmp/clumpy-tv.py`)

TV after m passes from the point mass, n = 5, 6, 7, stay in {1/3, 1/2, 3/5, 7/10, 9/10}.
The asymptotic per-pass decay rate `r = TV(m-1)/TV(m)` and the first m with TV <= 1/100:

| stay | r (n=5, 6, 7) | m for TV <= 1/100 | TV never reaches 1/100 within 40/24 passes |
|---|---|---|---|
| 1/3  | 2.14, 2.11, 2.09 | 8 | no |
| 1/2  | 2.00, 2.00, 2.00 | 8, 9, 9 | no |
| 3/5  | 1.56, 1.58, 1.60 | 12 | no |
| 7/10 | 1.30, 1.32, 1.34 | 19 | no |
| 9/10 | 1.03, 1.04, 1.04 | — | yes (TV stays near 0.5-0.9) |

Two facts stand out:

1. **The decay rate is not `1/stay`.** For GSR (`stay = 1/2`) the rate is 2 = `1/stay`,
   matching the birthday bound `n(n-1)/2^{m+1}`. For every other stay the rate differs,
   and in particular `TV(m)/stay^m` *grows* with m for all of them (e.g. n=5, stay=1/3:
   1.5 -> 17 over m=1..6). So the natural candidate bound `TV <= C(N) * stay^m` is
   **false**: the clumpy law decays slower than `stay^m` whenever `stay != 1/2`.
2. **The rate is nearly independent of n** for n = 5, 6, 7 (it drifts down slightly with n
   for sticky stays). So the slowdown is a property of `stay`, not of deck size, at least
   at small n. At `stay = 9/10` the chain barely mixes at all: TV stays above 0.5 for 40
   passes at n=5.

## Why the usual routes do not give a bound

- **The GSR birthday bound is GSR-specific.** `riffles_tv` in `Shufflemath/HumanTime/Riffles.lean`
  proves `TV <= n(n-1)/2^{m+1}` through a *pointwise mass lower bound* `mass(q) >= (1 - eta)/n!`
  obtained from the closed descent form `gsrPermutationLaw_mass`. The clumpy word law is a
  **Markov** law, not a product law, so it has no descent closed form and no pointwise mass
  bound of that kind. There is no clumpy analogue of `mass_passes_ge`.
- **Pair survival does not imply a TV bound.** The test verifies that a specific pair stays
  adjacent-in-order with probability `stay` per pass, hence `stay^m` over m passes. But the
  GSR TV bound does not come from pair survival either — it comes from the descent mass
  formula. A union bound over pairs would give `TV <= C(n,2) * stay^m`, which the data
  already violates (n=5, stay=1/3, m=6: TV = 2.4e-2 > 10 * (1/3)^6 = 1.4e-2). So the pair
  route is dead as a U bound.
- **Comparison to GSR is useless.** `TV(one clumpy pass, one GSR pass)` is close to 1 for
  sticky words (the clumpy law concentrates on runny words), so no coupling or data-processing
  argument transfers a GSR bound to the clumpy law.
- **No Lean U-side clumpy machinery exists.** `clumpy` appears in `Keeping.lean` only as the
  L-side `time_ge_of_keeps` / `clumpy_time_ge`. There is no clumpy upper-bound theorem.

## What a bound would need

A proven decay rate `r(stay) < 1` for the clumpy riffle chain on `S_N` — i.e. a spectral-gap
or strong-uniform-time statement for a random walk on `S_N` whose step law is a *Markov-word*
riffle — together with a pre-factor controlling the early non-monotone phase (TV rises before
it falls at sticky stay). Neither is known. The small-deck data above is the empirical shape
a bound must match; the bound itself is the open step.

**Status: the exact-law half of task C is done (data above); the bound half is blocked.**
Next task: D (`many_hands_between` factor) per the ledger's task order.