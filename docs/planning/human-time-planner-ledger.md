# Ledger: human-time-optimal shuffle planner

> **Project status: NOT COMPLETE.** Definition of done: [`docs/GOAL.md`](../GOAL.md).
> Every headline row below is `BOUNDED`; only N <= 4 is `OPTIMAL`.
> Older entries: [`human-time-planner-ledger-history.md`](human-time-planner-ledger-history.md).

## Headline intervals (ideal model, seconds)

Written by `python3 dev/human_shuffle_planner/headline_table.py` (about a
minute). Regenerate after any change to a bound; do not edit by hand, and do not
repeat these numbers elsewhere.

<!-- headline-table -->
| Instance | L | U | U/L | Status | Plan behind U | Bound behind L |
|---|---|---|---|---|---|---|
| N=6, 1/100 | 9 | 24 | 2.7x | BOUNDED | exact single-pile pass count: 8 passes, exact TV | adjacency: 0 cuts, 13 pass gaps |
| N=6, 1/1000 | 9 | 33 | 3.7x | BOUNDED | exact single-pile pass count: 11 passes, exact TV | adjacency: 0 cuts, 13 pass gaps |
| N=52, 1/100 | 22 | 123 | 5.6x | BOUNDED | two-sided: piles=1x50+1x2, R=2 routes, passes/phase=[12, 12, 11] | adjacency: 1 cuts, 248 pass gaps |
| N=52, 1/1000 | 22 | 166 | 7.5x | BOUNDED | two-sided: piles=1x50+1x2, R=3 routes, passes/phase=[11, 13, 13, 10] | adjacency: 1 cuts, 275 pass gaps |
| N=99, 1/100 | 37 | 256 | 6.9x | BOUNDED | two-sided: piles=1x50+1x49, R=2 routes, passes/phase=[28, 24, 24] | support knapsack + 1 cuts/stacks |
| N=99, 1/1000 | 43 | 343 | 8.0x | BOUNDED | two-sided: piles=1x50+1x49, R=3 routes, passes/phase=[24, 28, 27, 22] | adjacency: 1 cuts, 622 pass gaps |
| N=100, 1/100 | 40 | 232 | 5.8x | BOUNDED | two-sided: piles=2x50, R=2 routes, passes/phase=[23, 23, 22] | adjacency: 1 cuts, 546 pass gaps |
| N=100, 1/1000 | 43 | 313 | 7.3x | BOUNDED | two-sided: piles=2x50, R=3 routes, passes/phase=[20, 26, 25, 20] | adjacency: 1 cuts, 630 pass gaps |
| N=200, 1/100 | 87 | 756 | 8.7x | BOUNDED | two-sided: piles=4x50, R=3 routes, passes/phase=[48, 48, 48, 40] | support knapsack + 3 cuts/stacks |
| N=200, 1/1000 | 102 | 879 | 8.6x | BOUNDED | two-sided: piles=4x50, R=3 routes, passes/phase=[57, 60, 60, 48] | adjacency: 3 cuts, 1425 pass gaps |
| N=500, 1/100 | 264 | 2814 | 10.7x | BOUNDED | two-sided: piles=10x50, R=3 routes, passes/phase=[111, 120, 125, 110] | support knapsack + 9 cuts/stacks |
| N=500, 1/1000 | 285 | 3688 | 12.9x | BOUNDED | two-sided: piles=10x50, R=4 routes, passes/phase=[110, 130, 139, 125, 100] | adjacency: 9 cuts, 4042 pass gaps |
| N=1000, 1/100 | 589 | 12391 | 21.0x | BOUNDED | two-sided: piles=20x50, R=4 routes, passes/phase=[340, 300, 300, 305, 300] | support knapsack + 19 cuts/stacks |
| N=1000, 1/1000 | 607 | 13441 | 22.1x | BOUNDED | two-sided: piles=20x50, R=4 routes, passes/phase=[400, 375, 360, 380, 380] | adjacency: 19 cuts, 8651 pass gaps |
| N=503, 1/100 (size-dep., cap 47) | 492.9 | 5872.72 | 11.9x | BOUNDED | two-sided: piles=8x46+3x45, R=3 routes, passes/phase=[154, 152, 151, 133] | support knapsack + 10 cuts/stacks |
| N=503, 1/1000 (size-dep., cap 47) | 535.9 | 7737.77 | 14.4x | BOUNDED | two-sided: piles=8x46+3x45, R=4 routes, passes/phase=[143, 165, 176, 165, 132] | adjacency: 10 cuts, 4056 pass gaps |
<!-- /headline-table -->

The profile is `reference_constant_time` unless the row says otherwise.

## What backs the numbers

| Side | Certificate | Proof | Lean |
|---|---|---|---|
| U, routed plans | ideal chain: Plancherel trace, [2026-12-22](proof-strategies/2026-12-22-plancherel-routing-certificate.md) | paper + exact Python | no |
| U, routed plans | finite riffles: two-sided residual, [2026-12-24](proof-strategies/2026-12-24-two-sided-residual.md) | paper + exact Python | no |
| N=52 at 1/100: 22 <= optimum <= 141 | `fifty_two` in `Shufflemath/HumanTime/UpperBound.lean` | Lean | **yes, both directions, one model** |
| U, N=99 fallback, 482 s | `deterministic99Family148_cost_and_tv` | | **yes** |
| L, N >= 52 | charged cuts and support, [2026-12-23](proof-strategies/2026-12-23-charged-cuts-and-damped-residual.md) section 1 | Lean | **yes**, for every legal script: `Shufflemath/HumanTime/LowerBound.lean` (`time_ge_500`, ...) |

The Lean theorems give the L column exactly, except the size-dependent rows: 534.9
and 492 there against 535.9 and 492.9 from the exact knapsack. Their scripts are the
planner's grammar (`Shufflemath/HumanTime/Script.lean`): riffles by coin words, cuts,
stacks; a route is cuts and stacks, and moves are free. The paper proofs behind U
have had no independent review.

## Definition of done

| Item | State |
|---|---|
| 1. Declared model | done: `experiments/human_shuffle/{profile,actions}.py` |
| 2. General optimal planner | open: gap > 0 for every N >= 5 |
| 3. Headline instances optimal | open: see the table |
| 4. Lean proofs against production semantics | L done for the headline rows; U done for N=52 at 1/100 (141 s), open elsewhere |
| 5. Defect model | partial: `experiments/human_shuffle/{defects,robust}.py`, loose bounds, no Lean |
| 6. Usable CLI and report | CLI done (`human_shuffle_planner_cli`), report shows gaps |

## Log

One entry per landed change: what changed, evidence, next step.

- **2026-12-24, first machine-checked interval.** `fifty_two`: some legal script brings
  52 cards within 1/100 of uniform in 141 s, and no legal script does it in under 22 s.
  Same `Script` semantics on both sides, standard axioms only. The proof links coin
  words to the exact r-pass law (`expect_passes`), adds up phase errors, and shows that
  two uniform routes leave every deck at least 99.67% of its probability. Moves are
  free in the Lean model; the planner charges 1 s each, so its price for the same plan
  is higher. Next: the two-sided residual in Lean would bring 141 down to the
  planner's plan.
- **2026-12-24, resting pile.** With a cap of 50 and 52 cards, riffle one pile of 50
  and swap the other two cards on every route. Those two always come from a freshly
  riffled pile, so they never need riffling. N=52: U 214 to 123 at 1/100 and 283 to
  166 at 1/1000. Exact law checked for decks of 4 to 6. Every two-pile plan now uses
  the exact ideal chain, which also helps N=99.
- **2026-12-24, sharper ideal chain.** No factor for the number of shapes, exact
  degrees 1 and 2, a sharp least-dimension recursion, and a rounding fix
  ([proof](proof-strategies/2026-12-24-sharper-chain.md)). N=1000 needs 4 routes, not
  7: U 22147 to 13441 at 1/1000. N=503 and N=200 also improve.

- **2026-12-24, lower bound in Lean.** Every headline L is now a Lean theorem over
  all legal scripts, standard axioms only. Doubling one letter of a riffle word shows
  that the gap kernel contains half an ordinary riffle on one card fewer, so no word
  counting is needed; this replaces the 1741-line `HumanTimeChargedCuts.lean`.
  Next: the two-sided upper bound in Lean, and a stronger lower bound.

- **2026-12-24, two-sided residual.** Riffle errors are damped by ideal rounds on
  both sides and their leading part mostly cancels. U falls 7-32% on every row
  from N=52 up. It replaces the flat and damped searches, and the old coupling
  search now runs only when this family finds nothing. Evidence:
  `tests/test_two_sided_residual.py` and brute force on six small tables.
