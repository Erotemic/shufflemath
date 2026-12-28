# Ledger: human-time-optimal shuffle planner

> **Project status: M1 to M6 are met as worded (2026-12-26).** Weak spots: the general factors of M2 are large, and so are the plans for clumpy riffles (M4).
> The tasks still open below improve on that. Goal and milestones: [`docs/GOAL.md`](../GOAL.md), rewritten 2026-12-25.
> `OPTIMAL` so far: N <= 6 at 1/100 and 1/1000, and N=7 at 1/100. Every row below from N=52 on is `BOUNDED`.
> Older entries: [`human-time-planner-ledger-history.md`](human-time-planner-ledger-history.md).

## Proved in Lean, both columns

What the planner prints. Perfect riffles, seconds, prices of `reference_constant_time` unless the row says otherwise. One Lean theorem,
`catalogue_good` (`Catalogue.lean`), covers every row. For every answer the planner also writes a Lean file with the printed steps, prices
and numbers, and prints nothing unless Lean accepts it (`Answer.lean`, `lean_check.py`). `headline_table.py` writes the
headline tables. The U/L column is rounded to the nearest tenth. Use the exact fraction for a guarantee. At 99 and 100 cards both 133/53 and 148/53 are below three.

<!-- proved-table -->
| Instance | L | U | U/L | Status | Plan behind U | Bound behind L |
|---|---|---|---|---|---|---|
| N=52, 1/3 | 23 | 56 | 2.4x | BOUNDED | Lean-proved plan for 52 cards within 1/3 | Lean: 5 passes, 2 cuts and stacks |
| N=52, 1/10 | 23 | 72 | 3.1x | BOUNDED | Lean-proved plan for 52 cards within 1/10 | Lean: 5 passes, 2 cuts and stacks |
| N=52, 1/100 | 30 | 84 | 2.8x | BOUNDED | Lean-proved plan for 52 cards within 1/100 | Lean: 6 passes, 3 cuts and stacks |
| N=52, 1/1000 | 30 | 103 | 3.4x | BOUNDED | Lean-proved plan for 52 cards within 1/1000 | Lean: 6 passes, 3 cuts and stacks |
| N=99, 1/3 | 53 | 133 | 2.5x | BOUNDED | Lean-proved plan for 99 cards within 1/3 | Lean: 11 passes, 5 cuts and stacks |
| N=99, 1/10 | 53 | 148 | 2.8x | BOUNDED | Lean-proved plan for 99 cards within 1/10 | Lean: 11 passes, 5 cuts and stacks |
| N=99, 1/100 | 56 | 250 | 4.5x | BOUNDED | Lean-proved plan for 99 cards in two halves (two_piles_work, Shufflemath/HumanTime/AnswerTwoPiles.lean) | Lean: 12 passes, 5 cuts and stacks |
| N=99, 1/1000 | 59 | 337 | 5.7x | BOUNDED | Lean-proved plan for 99 cards in two halves (two_piles_work, Shufflemath/HumanTime/AnswerTwoPiles.lean) | Lean: 13 passes, 5 cuts and stacks |
| N=100, 1/3 | 53 | 133 | 2.5x | BOUNDED | Lean-proved plan for 100 cards within 1/3 | Lean: 11 passes, 5 cuts and stacks |
| N=100, 1/10 | 53 | 148 | 2.8x | BOUNDED | Lean-proved plan for 100 cards within 1/10 | Lean: 11 passes, 5 cuts and stacks |
| N=100, 1/100 | 59 | 250 | 4.2x | BOUNDED | Lean-proved plan for 100 cards in two halves (two_piles_work, Shufflemath/HumanTime/AnswerTwoPiles.lean) | Lean: 13 passes, 5 cuts and stacks |
| N=100, 1/1000 | 59 | 337 | 5.7x | BOUNDED | Lean-proved plan for 100 cards in two halves (two_piles_work, Shufflemath/HumanTime/AnswerTwoPiles.lean) | Lean: 13 passes, 5 cuts and stacks |
| N=200, 1/3 | 123 | 454 | 3.7x | BOUNDED | Lean-proved plan for 200 cards within 1/3 | Lean: 25 passes, 12 cuts and stacks |
| N=200, 1/10 | 123 | 511 | 4.2x | BOUNDED | Lean-proved plan for 200 cards within 1/10 | Lean: 25 passes, 12 cuts and stacks |
| N=200, 1/100 | 132 | 741 | 5.6x | BOUNDED | Lean-proved plan for 200 cards within 1/100 | Lean: 28 passes, 12 cuts and stacks |
| N=200, 1/1000 | 135 | 972 | 7.2x | BOUNDED | Lean-proved plan for 200 cards within 1/1000 | Lean: 29 passes, 12 cuts and stacks |
| N=500, 1/3 | 404 | 1804 | 4.5x | BOUNDED | Lean-proved plan for 500 cards within 1/3 | Lean: 76 passes, 44 cuts and stacks |
| N=500, 1/10 | 404 | 2092 | 5.2x | BOUNDED | Lean-proved plan for 500 cards within 1/10 | Lean: 76 passes, 44 cuts and stacks |
| N=500, 1/100 | 413 | 2934 | 7.1x | BOUNDED | Lean-proved plan for 500 cards within 1/100 | Lean: 79 passes, 44 cuts and stacks |
| N=500, 1/1000 | 422 | 3893 | 9.2x | BOUNDED | Lean-proved plan for 500 cards within 1/1000 | Lean: 82 passes, 44 cuts and stacks |
| N=1000, 1/3 | 953 | 6406 | 6.7x | BOUNDED | Lean-proved plan for 1000 cards within 1/3 | Lean: 171 passes, 110 cuts and stacks |
| N=1000, 1/10 | 953 | 6904 | 7.2x | BOUNDED | Lean-proved plan for 1000 cards within 1/10 | Lean: 171 passes, 110 cuts and stacks |
| N=1000, 1/100 | 953 | 8212 | 8.6x | BOUNDED | Lean-proved plan for 1000 cards within 1/100 | Lean: 171 passes, 110 cuts and stacks |
| N=1000, 1/1000 | 974 | 10987 | 11.3x | BOUNDED | Lean-proved plan for 1000 cards within 1/1000 | Lean: 178 passes, 110 cuts and stacks |
| N=503, 1/3 (size-dep., cap 47) | 618.88 | 3403.46 | 5.5x | BOUNDED | Lean-proved plan for 503 cards within 1/3 | Lean: prices by size |
| N=503, 1/10 (size-dep., cap 47) | 619 | 4621.6 | 7.5x | BOUNDED | Lean-proved plan for 503 cards within 1/10 | Lean: prices by size |
| N=503, 1/100 (size-dep., cap 47) | 630.99 | 5535.6 | 8.8x | BOUNDED | Lean-proved plan for 503 cards within 1/100 | Lean: prices by size |
| N=503, 1/1000 (size-dep., cap 47) | 653.54 | 7177.24 | 11.0x | BOUNDED | Lean-proved plan for 503 cards within 1/1000 | Lean: prices by size |
<!-- /proved-table -->

Clumpy riffles: the next card comes from the same packet as the last one with probability `stay` (1/2 is GSR; clumps have mean
length 1 / (1 - stay)). L (`charged_cuts_time_lower_bound(..., stay=...)`), in seconds at 1/100 and 1/1000 respectively.
Regenerate both clumpy tables with `python3 dev/human_shuffle_planner/headline_table.py --clumpy-only`.

<!-- clumpy-floors -->
| Deck | perfect | stay 0.6 | stay 0.7 | stay 0.8 |
|---|---|---|---|---|
| N=52 | 30 / 30 | 33 / 36 | 42 / 45 | 60 / 63 |
| N=99 | 59 / 59 | 65 / 71 | 83 / 92 | 119 / 134 |
| N=100 | 59 / 59 | 65 / 71 | 83 / 95 | 122 / 137 |
| N=200 | 132 / 138 | 144 / 162 | 183 / 213 | 261 / 309 |
| N=500 | 413 / 425 | 416 / 491 | 515 / 623 | 719 / 893 |
| N=1000 | 953 / 974 | 953 / 1091 | 1115 / 1373 | 1514 / 1931 |
| N=503, cap 47 | 634.46 / 654.36 | 637.26 / 789.06 | 840.36 / 1057.96 | 1247.36 / 1522.14 |
<!-- /clumpy-floors -->

Plans for clumpy riffles (`--riffle-stay`, reference profile, 2026-12-27), L to U in seconds and X = U / L rounded up to a tenth. U is a paper proof + Python in doubles with a
margin for rounding, no review, not in Lean ([proof](proof-strategies/2026-12-26-clumpy-coupling.md)). It is loose, so X says little about the plans:

<!-- clumpy-plans -->
| Deck | stay 0.55, 1/100 | stay 0.55, 1/1000 | stay 0.6, 1/100 | stay 0.6, 1/1000 |
|---|---|---|---|---|
| N=50 | 18 to 270, 15.0x | 21 to 345, 16.5x | 21 to 573, 27.3x | 24 to 729, 30.4x |
| N=52 | 30 to 677, 22.6x | 33 to 1000, 30.4x | 33 to 1403, 42.6x | 36 to 2080, 57.8x |
| N=99 | 59 to 1873, 31.8x | 65 to 2992, 46.1x | 65 to 3937, 60.6x | 71 to 6310, 88.9x |
| N=100 | 59 to 1894, 32.2x | 65 to 3022, 46.5x | 65 to 3982, 61.3x | 71 to 6379, 89.9x |
| N=200 | 129 to 5700, 44.2x | 147 to 6975, 47.5x | 144 to 11877, 82.5x | 162 to 14631, 90.4x |
| N=500 | 404 to 16776, 41.6x | 446 to 24810, 55.7x | 416 to 34185, 82.2x | 491 to 50895, 103.7x |
| N=1000 | 953 to 38968, 40.9x | 998 to 56323, 56.5x | 953 to 76612, 80.4x | 1091 to 111637, 102.4x |
<!-- /clumpy-plans -->

## What backs the numbers

| Side | Certificate | Proof | Lean |
|---|---|---|---|
| U, matching Commander counts at 1/3 and 1/10 | [Order inside packets](proof-strategies/2026-12-27-packet-damping.md) | Lean | `damped_third`, `damped_tenth`, `commander_packets` |
| U, default 37-pass Commander plan at 1/3 | [Ordered prefix](proof-strategies/2026-12-27-packet-damping.md#keeping-the-order-in-just-one-destination) | Lean | `computeOrdered_eq`, `ordered_budget`, `ordered_third`, `commander_ordered` |
| U, seven or 25 ordered draws at any N with hands of 50 | [Recursive pools](proof-strategies/2026-12-27-recursive-pools.md) | paper proof + exact Python | no |
| U, earlier 40- and 46-pass scripts | [Five passes to start](proof-strategies/2026-12-27-packet-moments.md#what-the-kernel-evaluates) | Lean | `packet_third`, `packet_tenth` |
| U, earlier schedules with unequal middle batches | [Reversal and joint TV](proof-strategies/2026-12-26-ends-in-mean-square.md#one-fewer-middle-riffle) | Lean | `staggered_third`, `staggered_tenth`, `sharp_swaps_work` |
| U, 100 ordered draws from 500 | [Two observed piles](proof-strategies/2026-12-27-colored-draws.md#what-lean-checks) | paper proof + exact Python | Lean proves the pair projection, final order estimate and combination rule. The assignment estimates and connection to the physical script remain open. |
| U, catalogue routes at 200, 500, 503 and 1000 | [Hook bound](../results.md#why-two-deals-can-be-enough), `Rates.mixes` and `Rates.mixes_pair` with finite riffle errors in `Fits.plan` and `Fits.plan_by` | Lean | **yes** |
| U, routed plans | ideal chain: Plancherel trace, [2026-12-22](proof-strategies/2026-12-22-plancherel-routing-certificate.md) | paper + exact Python | no |
| U, split routes (N=500 at 1/1000, N=1000) | the same with a two-step trace, [2026-12-24](proof-strategies/2026-12-24-split-routes.md) | paper + Python with proved rounding | no |
| U, routed plans | finite riffles: two-sided residual, [2026-12-24](proof-strategies/2026-12-24-two-sided-residual.md) | paper + exact Python | no |
| U, N=52 | by degree, [resting cards](proof-strategies/2026-12-25-resting-cards.md) | paper + Python with proved rounding | no |
| U, tighter decimal TV estimates for the earlier 40- and 46-pass scripts | [Counting runs](proof-strategies/2026-12-27-packet-moments.md) | paper proof + exact Python | Lean certifies the same scripts at 1/3 and 1/10 by a separate recurrence. |
| U, N=99 and 100 | by degree, [two full piles](proof-strategies/2026-12-26-two-full-piles.md) | paper + Python with proved rounding | no |
| Both sides: N=52 [30, 84] / [30, 103] at 1/100 / 1/1000 | `by_degree_hundredth`, `by_degree_thousandth` in `Shufflemath/HumanTime/FiftyTwo.lean`, from `turning_degree` | Lean | **yes, one model, kernel-evaluated** |
| Both sides: N=99 [56, 248] / [59, 334], N=100 [59, 248] / [59, 334] at 1/100 / 1/1000 | `ninety_nine_hundredth` ... `hundred_thousandth` in `Shufflemath/HumanTime/UpperBound.lean`, from `twoPiles_tv_le` | Lean | **yes, one model, kernel-evaluated** |
| U, N=99 fallback, 476 s | `deterministic99Family148_cost_and_tv` | | **yes** |
| L, N >= 52 | surviving pairs, [2026-12-24](proof-strategies/2026-12-24-surviving-pairs.md), and support; number of cuts, [mixing](proof-strategies/2026-12-24-mixing-cuts.md) and [few cuts](proof-strategies/2026-12-24-few-cuts.md) | exact rationals | **yes**, for every legal script: `Shufflemath/HumanTime/Headline.lean` (`time_ge_500`, ...), for the catalogue bounds |
| L, full decks with more than two hands | [Possible card names at one place](proof-strategies/2026-12-27-cut-obstructions.md#how-many-hands-must-reach-each-place) | Lean | `Script.Plays.cover_cuts_by`, `known_cover` |
| L, fixed scripts and ordered draws | [Packet allocations](proof-strategies/2026-12-27-cut-obstructions.md#how-many-orders-can-the-cuts-supply) | Lean | `Script.Plays.allocation_cuts_by`, `known_allocation`, `time_ge_draw_100` |
| L, fixed Commander split and two swaps | [Position events](proof-strategies/2026-12-27-two-swap-floor.md) | paper proof + exact Python | Lean proves the score and joint range inequalities. The numerical exclusions are outside Lean. |
| L, variable riffle prices with fixed handling costs | [Two riffle speeds](../../examples/profiles/two_riffle_speeds.json) | Lean | `AtLeast.of_price_floor` transfers any constant lower bound with free carries. |
| L, fixed scripts with few cuts | [Forced counts and finite two-cut tests](proof-strategies/2026-12-27-cut-obstructions.md) | paper proof + exact Python | Lean proves the packet classification and the fifth cut for Commander. The endpoint tests remain on paper. |

The first table gives the Lean minimums. The stronger lower bounds in the
`--unproved` and imperfect-riffle tables include paper proofs. Both use the
planner's grammar (`Shufflemath/HumanTime/Script.lean`): riffles by coin words, cuts,
stacks. The slots form a row, and a cut or stack that reaches past another pile carries a
packet, at a price c that is free to choose. The paper proofs behind U have had no
review by a person. Two AI referees that had not seen the derivations went through the notes and the code on
2026-12-24 and found no false bound (see the log).

Lean plans, by counts (`Reaches`, no prices in it). One script serves every constant price, so the
time is 3 R + 4 C + c M at the reference prices, and `Between` states both directions for all c >= 0:

| Deck, TV | L | passes R | cuts = stacks C | carries M | U at c = 0 | U at c = 1 |
|---|---|---|---|---|---|---|
| N=52, 1/3 | 23 | 16 | 2 | 0 | 56 | 56 |
| N=52, 1/10 | 23 | 20 | 3 | 0 | 72 | 72 |
| N=52, 1/100 | 30 | 24 | 3 | 0 | 84 | 84 |
| N=52, 1/1000 | 30 | 29 | 4 | 0 | 103 | 103 |
| N=99 and 100, 1/3 | 53 | 37 | 5 | 2 | 131 | 133 |
| N=99 and 100, 1/10 | 53 | 42 | 5 | 2 | 146 | 148 |
| N=99, 1/100 | 56 | 76 | 5 | 2 | 248 | 250 |
| N=100, 1/100 | 59 | 76 | 5 | 2 | 248 | 250 |
| N=99 and 100, 1/1000 | 59 | 102 | 7 | 3 | 334 | 337 |
| N=200, 1/3 | 123 | 108 | 27 | 22 | 432 | 454 |
| N=200, 1/10 | 123 | 127 | 27 | 22 | 489 | 511 |
| N=200, 1/100 | 132 | 184 | 39 | 33 | 708 | 741 |
| N=200, 1/1000 | 135 | 261 | 39 | 33 | 939 | 972 |
| N=500, 1/3 | 404 | 290 | 189 | 178 | 1626 | 1804 |
| N=500, 1/10 | 404 | 386 | 189 | 178 | 1914 | 2092 |
| N=500, 1/100 | 413 | 517 | 279 | 267 | 2667 | 2934 |
| N=500, 1/1000 | 422 | 687 | 369 | 356 | 3537 | 3893 |
| N=1000, 1/3 | 953 | 1414 | 439 | 408 | 5998 | 6406 |
| N=1000, 1/10 | 953 | 1580 | 439 | 408 | 6496 | 6904 |
| N=1000, 1/100 | 953 | 2016 | 439 | 408 | 7804 | 8212 |
| N=1000, 1/1000 | 974 | 2709 | 579 | 544 | 10443 | 10987 |

The 503-card row has prices that depend on pile size, so its plans are timed action by action
(`FiveHundredThree.lean`, piles 8x46 + 3x45, cap 47, carries included):

| Deck, TV | L | routes | passes R | U |
|---|---|---|---|---|
| N=503, 1/3 | 618.88 | 2 | 361 | 3403.46 |
| N=503, 1/10 | 619 | 3 | 471 | 4621.60 |
| N=503, 1/100 | 630.99 | 3 | 635 | 5535.60 |
| N=503, 1/1000 | 653.54 | 4 | 821 | 7177.24 |

## Faster plans that Lean has not confirmed (`--unproved`)

Paper proofs and Python; do not rely on them. Perfect riffles, seconds. Written by `python3 dev/human_shuffle_planner/headline_table.py` (about six
minutes). Regenerate after any change to a bound; do not edit by hand, and do not
repeat these numbers elsewhere.

<!-- headline-table -->
| Instance | L | U | U/L | Status | Plan behind U | Bound behind L |
|---|---|---|---|---|---|---|
| N=6, 1/3 | 9 | 9 | 1.0x | OPTIMAL | 3 actions: riffle | exhaustive search |
| N=6, 1/10 | 15 | 15 | 1.0x | OPTIMAL | 5 actions: riffle | exhaustive search |
| N=6, 1/100 | 24 | 24 | 1.0x | OPTIMAL | 8 actions: riffle | exhaustive search |
| N=6, 1/1000 | 33 | 33 | 1.0x | OPTIMAL | 11 actions: riffle | exhaustive search |
| N=52, 1/3 | 27 | 56 | 2.1x | BOUNDED | Lean-proved plan for 52 cards within 1/3 | two cuts need 7 passes, more cuts need 5 |
| N=52, 1/10 | 27 | 69 | 2.6x | BOUNDED | two-sided: piles=1x50+1x2, routes=F, passes/phase=[10, 10] | two cuts need 7 passes, more cuts need 5 |
| N=52, 1/100 | 30 | 83 | 2.8x | BOUNDED | by degree: piles=1x50+1x2, routes=FF, passes/phase=[6, 11, 6] | surviving pairs: 3 cuts, 263 pass gaps |
| N=52, 1/1000 | 30 | 103 | 3.4x | BOUNDED | by degree: piles=1x50+1x2, routes=FFF, passes/phase=[6, 8, 8, 6] | surviving pairs: 3 cuts, 273 pass gaps |
| N=99, 1/3 | 53 | 133 | 2.5x | BOUNDED | Lean-proved plan for 99 cards within 1/3 | support knapsack + 5 cuts/stacks |
| N=99, 1/10 | 53 | 148 | 2.8x | BOUNDED | Lean-proved plan for 99 cards within 1/10 | support knapsack + 5 cuts/stacks |
| N=99, 1/100 | 59 | 166 | 2.8x | BOUNDED | by degree: piles=(50, 49), routes=FF, passes/phase=[14, 20, 14] | surviving pairs: 5 cuts, 591 pass gaps |
| N=99, 1/1000 | 59 | 208 | 3.5x | BOUNDED | by degree: piles=(50, 49), routes=FFF, passes/phase=[14, 16, 16, 13] | surviving pairs: 5 cuts, 615 pass gaps |
| N=100, 1/3 | 53 | 133 | 2.5x | BOUNDED | Lean-proved plan for 100 cards within 1/3 | support knapsack + 5 cuts/stacks |
| N=100, 1/10 | 53 | 148 | 2.8x | BOUNDED | Lean-proved plan for 100 cards within 1/10 | support knapsack + 5 cuts/stacks |
| N=100, 1/100 | 59 | 166 | 2.8x | BOUNDED | by degree: piles=(50, 50), routes=FF, passes/phase=[14, 20, 14] | surviving pairs: 5 cuts, 599 pass gaps |
| N=100, 1/1000 | 59 | 208 | 3.5x | BOUNDED | by degree: piles=(50, 50), routes=FFF, passes/phase=[14, 16, 16, 13] | surviving pairs: 5 cuts, 623 pass gaps |
| N=200, 1/3 | 123 | 447 | 3.6x | BOUNDED | two-sided: piles=4x50, routes=FF, passes/phase=[38, 36, 33] | support knapsack + 12 cuts/stacks |
| N=200, 1/10 | 123 | 480 | 3.9x | BOUNDED | two-sided: piles=4x50, routes=FF, passes/phase=[46, 36, 36] | support knapsack + 12 cuts/stacks |
| N=200, 1/100 | 132 | 702 | 5.3x | BOUNDED | two-sided: piles=4x50, routes=FFF, passes/phase=[44, 47, 45, 37] | surviving pairs: 12 cuts, 1364 pass gaps |
| N=200, 1/1000 | 138 | 813 | 5.9x | BOUNDED | two-sided: piles=4x50, routes=FFF, passes/phase=[48, 61, 56, 45] | surviving pairs: 12 cuts, 1422 pass gaps |
| N=500, 1/3 | 404 | 1770 | 4.4x | BOUNDED | two-sided: piles=10x50, routes=FF, passes/phase=[100, 94, 90] | support knapsack + 44 cuts/stacks |
| N=500, 1/10 | 404 | 1878 | 4.6x | BOUNDED | two-sided: piles=10x50, routes=FF, passes/phase=[110, 110, 100] | support knapsack + 44 cuts/stacks |
| N=500, 1/100 | 413 | 2643 | 6.4x | BOUNDED | two-sided: piles=10x50, routes=FFF, passes/phase=[110, 118, 110, 90] | surviving pairs: 44 cuts, 3854 pass gaps |
| N=500, 1/1000 | 425 | 2977 | 7.0x | BOUNDED | two-sided: piles=10x50, routes=5e5eF, passes/phase=[120, 102, 120, 110, 120, 100] | surviving pairs: 44 cuts, 4020 pass gaps |
| N=1000, 1/3 | 953 | 4405 | 4.6x | BOUNDED | two-sided: piles=20x50, routes=5e5e, passes/phase=[220, 200, 200, 187, 180] | support knapsack + 110 cuts/stacks |
| N=1000, 1/10 | 953 | 4858 | 5.1x | BOUNDED | two-sided: piles=20x50, routes=5e5e, passes/phase=[256, 240, 222, 200, 220] | support knapsack + 110 cuts/stacks |
| N=1000, 1/100 | 953 | 6760 | 7.1x | BOUNDED | two-sided: piles=20x50, routes=5e5e5e, passes/phase=[240, 220, 220, 220, 260, 200, 184] | support knapsack + 110 cuts/stacks |
| N=1000, 1/1000 | 974 | 7441 | 7.6x | BOUNDED | two-sided: piles=20x50, routes=4d4d4d, passes/phase=[260, 220, 329, 240, 260, 241, 220] | surviving pairs: 110 cuts, 8710 pass gaps |
| N=503, 1/3 (size-dep., cap 47) | 619.16 | 3199.17 | 5.2x | BOUNDED | two-sided: piles=8x46+3x45, routes=FF, passes/phase=[121, 108, 99] | support knapsack + 49 cuts/stacks |
| N=503, 1/10 (size-dep., cap 47) | 619.26 | 4451.72 | 7.2x | BOUNDED | two-sided: piles=8x46+3x45, routes=FFF, passes/phase=[115, 121, 110, 100] | support knapsack + 49 cuts/stacks |
| N=503, 1/100 (size-dep., cap 47) | 634.46 | 4953.32 | 7.8x | BOUNDED | two-sided: piles=8x46+3x45, routes=FFF, passes/phase=[132, 150, 143, 111] | surviving pairs: 49 cuts, 3833 pass gaps |
| N=503, 1/1000 (size-dep., cap 47) | 654.36 | 6345.17 | 9.7x | BOUNDED | two-sided: piles=8x46+3x45, routes=FFFF, passes/phase=[140, 143, 143, 143, 110] | surviving pairs: 49 cuts, 3999 pass gaps |
<!-- /headline-table -->

The profile is `reference_constant_time` unless the row says otherwise.

## Riffles that fail 1 time in 20

A failed riffle moves nothing, takes its time and is not noticed (`--riffle-fault 1/20`). Same script, same rules.

<!-- faulty-table -->
| Instance | L | U | U/L | Status | Plan behind U | Bound behind L |
|---|---|---|---|---|---|---|
| N=6, 1/3 | 9 | 9 | 1.0x | OPTIMAL | 3 actions: riffle | plain riffling, exact |
| N=6, 1/10 | 10 | 15 | 1.5x | BOUNDED | 5 riffles of the whole deck, exact TV | surviving pairs: 1 cuts, 8 pass gaps |
| N=6, 1/100 | 10 | 27 | 2.7x | BOUNDED | 9 riffles of the whole deck, exact TV | surviving pairs: 1 cuts, 10 pass gaps |
| N=6, 1/1000 | 10 | 36 | 3.6x | BOUNDED | 12 riffles of the whole deck, exact TV | surviving pairs: 1 cuts, 10 pass gaps |
| N=52, 1/3 | 23 | 60 | 2.6x | BOUNDED | two-sided: piles=1x50+1x2, routes=F, passes/phase=[8, 9] | support knapsack + 2 cuts/stacks |
| N=52, 1/10 | 23 | 74 | 3.2x | BOUNDED | by degree: piles=1x50+1x2, routes=FF, passes/phase=[6, 7, 7] | support knapsack + 2 cuts/stacks |
| N=52, 1/100 | 30 | 89 | 3.0x | BOUNDED | by degree: piles=1x50+1x2, routes=FF, passes/phase=[7, 11, 7] | surviving pairs: 3 cuts, 263 pass gaps |
| N=52, 1/1000 | 30 | 112 | 3.7x | BOUNDED | by degree: piles=1x50+1x2, routes=FFF, passes/phase=[6, 10, 9, 6] | surviving pairs: 3 cuts, 287 pass gaps |
| N=99, 1/3 | 53 | 178 | 3.4x | BOUNDED | two-sided: piles=1x50+1x49, routes=FF, passes/phase=[18, 18, 16] | support knapsack + 5 cuts/stacks |
| N=99, 1/10 | 53 | 190 | 3.6x | BOUNDED | two-sided: piles=1x50+1x49, routes=FF, passes/phase=[18, 20, 18] | support knapsack + 5 cuts/stacks |
| N=99, 1/100 | 59 | 232 | 3.9x | BOUNDED | two-sided: piles=1x50+1x49, routes=FF, passes/phase=[24, 24, 22] | surviving pairs: 5 cuts, 591 pass gaps |
| N=99, 1/1000 | 62 | 310 | 5.0x | BOUNDED | two-sided: piles=1x50+1x49, routes=FFF, passes/phase=[18, 29, 28, 18] | surviving pairs: 5 cuts, 645 pass gaps |
| N=100, 1/3 | 53 | 178 | 3.4x | BOUNDED | two-sided: piles=2x50, routes=FF, passes/phase=[18, 18, 16] | support knapsack + 5 cuts/stacks |
| N=100, 1/10 | 53 | 190 | 3.6x | BOUNDED | two-sided: piles=2x50, routes=FF, passes/phase=[18, 20, 18] | support knapsack + 5 cuts/stacks |
| N=100, 1/100 | 59 | 223 | 3.8x | BOUNDED | two-sided: piles=2x50, routes=FF, passes/phase=[22, 23, 22] | surviving pairs: 5 cuts, 599 pass gaps |
| N=100, 1/1000 | 62 | 292 | 4.7x | BOUNDED | two-sided: piles=2x50, routes=FFF, passes/phase=[20, 25, 24, 18] | surviving pairs: 5 cuts, 653 pass gaps |
| N=200, 1/3 | 123 | 477 | 3.9x | BOUNDED | two-sided: piles=4x50, routes=FF, passes/phase=[40, 40, 37] | support knapsack + 12 cuts/stacks |
| N=200, 1/10 | 123 | 516 | 4.2x | BOUNDED | two-sided: piles=4x50, routes=FF, passes/phase=[48, 42, 40] | support knapsack + 12 cuts/stacks |
| N=200, 1/100 | 132 | 744 | 5.6x | BOUNDED | two-sided: piles=4x50, routes=FFF, passes/phase=[48, 48, 50, 41] | surviving pairs: 12 cuts, 1364 pass gaps |
| N=200, 1/1000 | 141 | 858 | 6.1x | BOUNDED | two-sided: piles=4x50, routes=FFF, passes/phase=[53, 64, 64, 44] | surviving pairs: 12 cuts, 1474 pass gaps |
| N=500, 1/3 | 404 | 1845 | 4.6x | BOUNDED | two-sided: piles=10x50, routes=FF, passes/phase=[109, 100, 100] | support knapsack + 44 cuts/stacks |
| N=500, 1/10 | 404 | 1965 | 4.9x | BOUNDED | two-sided: piles=10x50, routes=FF, passes/phase=[120, 119, 110] | support knapsack + 44 cuts/stacks |
| N=500, 1/100 | 413 | 2754 | 6.7x | BOUNDED | two-sided: piles=10x50, routes=FFF, passes/phase=[120, 124, 120, 101] | surviving pairs: 44 cuts, 3854 pass gaps |
| N=500, 1/1000 | 425 | 3170 | 7.5x | BOUNDED | two-sided: piles=10x50, routes=F5eF, passes/phase=[150, 140, 120, 130, 130] | surviving pairs: 44 cuts, 4052 pass gaps |
| N=1000, 1/3 | 953 | 4681 | 4.9x | BOUNDED | two-sided: piles=20x50, routes=5e5e, passes/phase=[237, 220, 220, 201, 201] | support knapsack + 110 cuts/stacks |
| N=1000, 1/10 | 953 | 5164 | 5.4x | BOUNDED | two-sided: piles=20x50, routes=5e5e, passes/phase=[260, 259, 241, 240, 240] | support knapsack + 110 cuts/stacks |
| N=1000, 1/100 | 953 | 7177 | 7.5x | BOUNDED | two-sided: piles=20x50, routes=5e5e5e, passes/phase=[240, 240, 260, 240, 262, 221, 220] | support knapsack + 110 cuts/stacks |
| N=1000, 1/1000 | 974 | 7924 | 8.1x | BOUNDED | two-sided: piles=20x50, routes=5e5e5e, passes/phase=[260, 260, 280, 292, 340, 240, 260] | surviving pairs: 110 cuts, 8710 pass gaps |
| N=503, 1/3 (size-dep., cap 47) | 619.16 | 3355.17 | 5.4x | BOUNDED | two-sided: piles=8x46+3x45, routes=FF, passes/phase=[132, 114, 110] | support knapsack + 49 cuts/stacks |
| N=503, 1/10 (size-dep., cap 47) | 619.26 | 4652.42 | 7.5x | BOUNDED | two-sided: piles=8x46+3x45, routes=FFF, passes/phase=[122, 129, 121, 110] | support knapsack + 49 cuts/stacks |
| N=503, 1/100 (size-dep., cap 47) | 634.46 | 5181.72 | 8.2x | BOUNDED | two-sided: piles=8x46+3x45, routes=FFF, passes/phase=[143, 159, 154, 121] | surviving pairs: 49 cuts, 3833 pass gaps |
| N=503, 1/1000 (size-dep., cap 47) | 658.56 | 6634.87 | 10.1x | BOUNDED | two-sided: piles=8x46+3x45, routes=FFFF, passes/phase=[143, 154, 159, 154, 121] | surviving pairs: 49 cuts, 4030 pass gaps |
<!-- /faulty-table -->

L does not count carries, so it holds for every c. `counts_500` and its like are the
price-free lower bounds: passes and cuts that every legal script needs.

## Milestones

Defined in [`docs/GOAL.md`](../GOAL.md); X = U/L.

| Milestone | State |
|---|---|
| M1. X <= 3.5 at N=52, X <= 4 at N=99 and 100, at 1/3 and 1/10 | **Met 2026-12-26**. Lean checks 56/23 and 72/23 at N=52, 133/53 and 148/53 at N=99 and 100 as of 2026-12-27. This also reaches the optional factor-three target on both Commander sizes. See the table for the stricter thresholds. |
| M2. General theorem | **met as worded 2026-12-25, but weak between one hand and very large decks**. `every_deck`: every N >= 2, every hand of >= 2 cards, every eps < 1 - 1/N, all constant prices (zero included), one plan and an explicit factor (`factor`). The factor is only a guarantee: about 20 for one hand, but 3e6 at N=52 and 4e7 at N=100 (hand 50). Good factors: `one_hand_factor`, `many_hands_factor` (a little over 9 at most for small eps), for large enough decks. **Real sizes, two hands (2026-12-26)**: `two_hands_factor`, every N >= 16: 71 and 92 at N=52, 28 and 37 at N=100, below 100 for all of 52 to 1000 cards. **Real sizes, more hands (2026-12-26)**: `hands_factor` for any number of hands, by checks on numbers; `hand_of_fifty`: **every deck of 51 to 1000 cards** with a hand of 50, every eps from 1/1024 to 1/128, factor 94 up to 100 cards, 53 up to 250, 92 up to 400, 150 up to 600, 218 up to 800, 420 up to 1000 (full hands: 27 at N=200, 44 at 300, 66 at 400, 91 at 500, 118 at 600, 202 at 800, 392 at 1000). **One plan at all prices (2026-12-26)**: `HeadlineFactors.lean`, table in the log. **At 1000 cards**, `ThousandFactors.lean` gives 131 with the same general rate certificate and 16 with eight alternating deals. The general table for the intervening sizes is unchanged |
| M3. Lean confirms what is printed | **met 2026-12-26** for all these decks: the planner prints only plans and bounds of Lean's catalogue, and Lean checks the very steps, prices and numbers of each answer (`Steps.lean`, `Answer.lean`; tests with tampered answers in `test_lean_check.py`). Trusted: Lean, the definitions in `Script.lean` and `Steps.lean`, and the wording of the steps. Faster plans without this need `--unproved` and say so |
| M4. Imperfect riffles | **met as worded 2026-12-25, but U is weak**. Lean, both directions, every deck, hand, threshold and constant price: `every_faulty`, `every_clumpy`, `every_clumpy_faulty` (`EveryRiffle.lean`), by reduction to the ideal riffle. The plans and factors are astronomically large. Useful numbers: failing riffles, L and U in the planner; clumpy riffles, L for every deck (`clumpy_time_ge`), U for every deck since 2026-12-26 by a coupling (`clumpy_plans.py`), 15x to 57x L at stay 0.55 for 50 to 1000 cards. Open as an improvement: faster decay in the neighbour coupling, and its proof in Lean |
| M5. CLI and report | **done 2026-12-25**: `experiments/human_shuffle_plan.py --output instructions` prints the steps in words, the time by kind, the TV bound, L, U, X and what backs each; `headline_table.py` rewrites the tables here |
| M6. Readable | **met as worded 2026-12-26**: [README](../../README.md), [results](../results.md) (known mathematics with sources, and what goes further; no expert has reviewed the comparison), `Earlier/` for Lean that no result uses, [index](../README.md) of documents and scripts |
| M7. Commander routine | **Met**. [Exact cuts with 37 or 42 passes](../how-to-shuffle.md#a-faster-five-pass-start-for-commander) in Lean. |
| M8. Better than the habits | **Open**. Lean proves the habit comparisons, fewest whole-deck riffles and fewest cuts. For the two fixed Commander swaps the intervals are 13–37 passes at 1/3 and 20–42 at 1/10. The lower endpoints use a paper proof and exact Python. Lean certifies both upper endpoints. |
| M9. Big piles | **Met for short draws**. [Recursive pooling](../big-piles.md#seven-or-25-draws-from-any-size-pile), paper proof and exact Python at every size. |

## Next steps

**Task list (2026-12-25). Take the first open one**; if it is stuck, write down why and take the next.

| Task | Milestone | Finished when |
|---|---|---|
| P1. **Done 2026-12-26**: [the page for players](../how-to-shuffle.md), `whole_deck`, `half_deck_tenth`, `half_deck_third` (`Commander.lean`); plans for every deck in two hands (`AnswerTwoPiles.lean`), minimums for every deck and hand (`AnswerOnePile.lean`) | M7 | |
| P1b. **Met 2026-12-27**. [Rotate the resting packet](proof-strategies/2026-12-27-two-cuts.md#rotate-the-whole-resting-packet). For 60 cards, cap 50 and TV 1/10, the Lean planner gives 139/30. The shorter 118/30 uses `--unproved`. | M7 | X < 5 in Lean |
| P1c. The routine for halves with cuts that are off by a few cards | M7 | **Done, in Lean**: for 51 to 100 cards and 7, 11, 7 riffles, every cut off on its own by up to 2 cards is within 1/3 (`miscounted_third`), by 1 within 1/6 (`miscounted_sixth`); [the proof](proof-strategies/2026-12-26-ends-in-mean-square.md). In plain terms: `loose_third`, `loose_sixth` in `MainResults.lean` |
| P2. **Done 2026-12-26** (`Habits.lean`): no riffles, seven riffles, one swap (more than 1/3; exact Python says at least 0.84), and 11 riffles are the fewest at 99 and 100 cards. **The routine for halves is not the shortest of its kind**: at 100 cards the certificate by degree (paper proof + Python with proved rounding) gives 7, 11 (10 for one half) and 7 riffles with the same two swaps, 49 in all against 58, and within 0.00975 instead of 1/10 | M8 | |
| P2b. **Done 2026-12-26, another way**: 7, 11, 7 (50 riffles, 1/10) and 7, 9, 6 (44, 1/3) in Lean for every deck of 51 to 100 cards, by [ends in mean square](proof-strategies/2026-12-26-ends-in-mean-square.md) (`HalfDeck.lean`). **Not the shortest for 51 to 66 cards, in Lean** (`half_deck_not_shortest`: 6, 11, 7), so M8's "shortest of its kind" cannot be proved for the routine as it is; P2d now rules it out at 99 and 100 cards too. Open: the certificate by degree in Lean would show 1/100 for the same riffles, and at 1/100 the Lean plan still has 76 | M7, M8 | |
| P3. **First version done 2026-12-26**: [the page](../big-piles.md). One shuffle serves all games until the pile runs out, and fillers let the plans for 100, 200, 500 and 1000 cards serve every pile up to 1000 (`Draws.lean`, `BigPile.lean`). Weak: 30 minutes for 500 cards | M9 | |
| P3b. **Met 2026-12-27**. [Ordered draws with fixed counts](proof-strategies/2026-12-27-colored-draws.md). Paper proof and exact Python for 100 draws from 500 with 192 passes at 1/10 or 168 at 1/3. [Private random counts](proof-strategies/2026-12-27-pooled-draws.md) take 132 passes at 1/10. | M9 | a proved fixed plan for 100 draws from 500 with fewer than 200 riffles |
| P3c. **Met 2026-12-27**. [Without fillers](../big-piles.md#without-fillers). Paper proof and exact Python for every size 101 to 1000, hands of 50, at 1/3 and 1/10. The Lean catalogue still uses fillers. | M9 | filling adds at most a quarter |
| A. **Done 2026-12-25**: 52 cards with fewer riffles, [resting cards](proof-strategies/2026-12-25-resting-cards.md) | M1 | |
| A2. **Done 2026-12-25**: norms of degree 2 (`PAIR_NORMS`), 83 s and 103 s at N=52 | M1 | |
| E1. **Done 2026-12-25**, see the log: on decks of 4 to 6 cards the true optimum is 1.7 to 2.5 times L. L is about right on cuts; passes are what is missing | M1 | |
| E2. **Met 2026-12-27**. [Cuts and passes together](proof-strategies/2026-12-27-cut-obstructions.md). At 1/3 and 1/10 the lower bound rises at 52, 99 and 100. Paper proof and exact Python. Lean checks the count test. | M1 | the L column rises |
| C1. **Done 2026-12-25**: `--riffle-stay`, exact law for one pile of at most 7 cards (`clumpy.py`) | M4 | |
| C2. **Met 2026-12-27**. [Short cycles](proof-strategies/2026-12-26-clumpy-coupling.md#from-pair-distances-to-tv-using-short-cycles) save one pass at stay 0.55. The hard neighbour coupling itself is still open. | M4 | fewer than 91 passes for 50 cards at stay 0.55, 1/100 |
| F1. **Done 2026-12-25**: a statistic that shuffles of the pile leave alone sees only the b resting cards, and a perfect shuffle of the pile sends every clean statistic of more than b cards to 0 (`Settled.lean`) | M3 | |
| D. **Done 2026-12-25**: two routes and a fixed-eps lower bound, [note](proof-strategies/2026-12-25-two-routes-and-shares.md) | M2 | |
| D4. **Done 2026-12-25**: a plan and a factor for every deck without exception (`EveryDeckFactor.lean`) | M2 | |
| D2. **Done 2026-12-26 for two hands**: `two_hands_factor` (`TwoHandsFactor.lean`), every deck of 16 or more cards in two hands; at 1/128 and 1/1024 the factor is 71 and 92 for N=52, 28 and 37 for N=100, 13 and 19 for 1000 cards in hands of 500 | M2 | |
| D5. **Done 2026-12-26**: three and more hands (`EvenRate.lean`, `ManyHandsFactor.lean`, `HandOfFifty.lean`), factor 34 at N=200 from a general theorem | M2 | |
| D6. A useful factor for more hands than about the root of the hand | M2 | **done 2026-12-26**: every deck up to 500 cards, 91 at N=500 (`hand_of_fifty`, `full_hands`) |
| D7. More than 750 cards with a hand of 50 | M2 | **done 2026-12-26**: every deck up to 1000 cards, at most 420, 392 at N=1000 (`hand_of_fifty`) |
| A7. **Done 2026-12-26** at the thresholds 1/3 and 1/10. B2 improved the stricter thresholds. A shorter upper bound would follow from the certificate by degree for two full piles. | M1, M3 | |
| G1. **Done 2026-12-26**: every deck that fits in one hand (`AnswerOnePile.lean`) or two (`AnswerTwoPiles.lean`), any threshold down to about 1/1000 and any prices | M3, M5 | |
| D8. **Met by a different physical deal, 2026-12-27**. Use the rate and lower bounds of `hands_factor` with checked handling counts. `FullDeal.within` gives 131 at 1000. [Alternating row and column deals](../big-piles.md#a-grid-for-1000-cards) give 16. Both in Lean. Improving the dimension estimate for other sizes stays open. | M2 | a factor below 200 at N=1000 from `hands_factor` |
| D3. **Done 2026-12-25**: (3/2) log2 n riffles for one pile (`Descents.lean`) | M2 | |
| F2. **Done 2026-12-25**, but for one pass: N=52 by degree in Lean, 24 and 29 passes (`FiftyTwo.lean`) | M3 | |
| F3. **Done 2026-12-25** the second way: `--proved` prints the plans and lower bounds of Lean's catalogue at any profile. The planner's own 23 and 28 passes at N=52 stay out of reach of the present theorem: the best splits have TV bound 0.0119 and 0.00145 | M3 | |
| F4. **Closed 2026-12-26, not worth it**: with all terms of two or more errors set to 0, plans of the present number of routes need at most 5% fewer passes (N=200, 500 and 503), and none fewer at N=503, 1/100. The single errors decide | M3 | |
| A3. **Done 2026-12-26**: N=99 and 100 by degree, [two full piles](proof-strategies/2026-12-26-two-full-piles.md): 56 passes at 1/100 and 74 at 1/1000 | M1 | |
| A4. **Done 2026-12-26**: end phases averaged over the half piles, [two full piles](proof-strategies/2026-12-26-two-full-piles.md): 49 passes at 1/100 (X 2.9, inside M1) and 68 at 1/1000 (X 4.0) | M1 | |
| A5. **Met by a sharper bound, 2026-12-27**. [Packet symmetry](proof-strategies/2026-12-26-two-full-piles.md#packet-symmetry) gives 59 passes at 1/1000 and 48 at 1/100 for both 99 and 100. Exact triple shares at full size, failed riffles, more piles and the degree lemma in Lean remain open. | M1, M3 | U at 1/1000 falls |
| A6. **Done 2026-12-26**: proved rounding for N=52, the pair norms and split routes, see the log | M1 | |
| F5. **Met 2026-12-27**. [Hook lengths](../results.md#why-two-deals-can-be-enough) give a uniform dimension bound over the permitted shapes. Two deals suffice at N=503 for 1/3 and N=500 for 1/10. | M3 | Lean U falls at all four thresholds for both decks |
| F7. **Done 2026-12-26** at N=503: three routes, 5658.20 s at 1/100 (planner 4953.32). At N=500 (2949 against 2643) neither this nor cheap routes in turn helps: there the trace is already as good for one and two cards, and a pair of cheap routes saves about 200 s of cuts but needs a phase more, about 390 s | M3 | |
| B1. **Done 2026-12-26**, and more: with two full hands four cuts are needed for every eps up to 1/3 (`Script.Plays.four_cuts`), by two colours instead of single cards | M1 | |
| H1. **Done 2026-12-26**: README: what is proved, in plain words, before anything else | M6 | a newcomer finds the results in the first screen |
| H2. **Done 2026-12-26**: one page that says which results formalize known mathematics, with the source, and which go beyond it | M6 | `docs/results.md` |
| H3. **Done 2026-12-26** (`Earlier/`): Lean modules that no result uses are set apart from those that carry the results | M6 | the default library lists only the latter |
| H4. **Done 2026-12-26** (`docs/README.md`): the same for Python scripts and documents | M6 | an index says what is current and what is history |
| H5. **Already met by `cc9b8c76`**. The TauCeti migration replaced the active `FiniteDeck/` tree. The two long proofs remain in the frozen `Earlier/` archive. | M6 | The current library and headline results build without those files. |
| B2. **Met 2026-12-27**. The [short packet classification](proof-strategies/2026-12-27-cut-obstructions.md#what-lean-proves) and count test prove that 99 and 100 cards need five cuts with a limit of 50. | M3, M8 | `MainResults.fewest_cuts` and the eight catalogue rows |
| B3. **Met 2026-12-27**. [Packet coverage](proof-strategies/2026-12-27-cut-obstructions.md#how-many-hands-must-reach-each-place) at any hand size. | M3 | Lean raises L for 200, 500, 503 and 1000 cards at 1/3. |
| B4. **Met 2026-12-27**. [Ordered draws and whole decks](proof-strategies/2026-12-27-cut-obstructions.md#checking-the-allocation-bound-in-lean). | M3, M9 | Lean proves the allocation bound for fixed positions and 122 seconds for 100 draws from 500 at 1/3 and 1/10. |
| P3d. **Met 2026-12-27**. [Conditional ordering](proof-strategies/2026-12-27-colored-draws.md#what-lean-checks) and exact GSR finish for two outputs. | M9 | Lean checks the combination rule and both numerical implications for 100 draws. |
| P3e. **Met 2026-12-27**. [Pair projection](proof-strategies/2026-12-27-colored-draws.md#the-part-detected-by-two-cards) for arbitrary groupings of equal piles. | M9 | Lean proves the conditional expectation, second moment and retained fraction of 569/2565 for two outputs from ten piles of 50. |
| P2c. **Met 2026-12-27**. [Whole-deck minimums](../how-to-shuffle.md#if-you-can-riffle-or-mash-the-whole-deck-at-once) at both thresholds for every size 2 to 100. | M8 | Lean certifies every transition and excludes all shorter cut-free scripts. |
| P3f. **Met 2026-12-27**. [Recursive pools](../big-piles.md#seven-or-25-draws-from-any-size-pile) at every deck size with hands of 50. | M9 | Paper proof and exact Python for seven ordered draws at 1/10 and 25 at 1/3. |
| P2d. **Met 2026-12-27**. [One fewer middle riffle](proof-strategies/2026-12-26-ends-in-mean-square.md#one-fewer-middle-riffle) at both targets for 99 and 100. | M8 | Lean refutes minimality of the 44- and 50-pass scripts when the batches may differ. The true minimum remains open. |
| P2e. **Met 2026-12-27**. [Count paired orders by packet runs](proof-strategies/2026-12-27-packet-moments.md). | M8 | Exact Python and paper proof give 40 and 46 passes at 99 and 100 cards. |
| P2f. **Met 2026-12-27**. [Packet moment](proof-strategies/2026-12-27-packet-moments.md#what-lean-checks) from pairs of orders. | M3, M8 | Lean proves the formula for every cut and the Eulerian row sums. |
| P2g. **Met 2026-12-27**. [Descents along runs](proof-strategies/2026-12-27-packet-moments.md#count-the-pairs-by-runs). | M3, M8 | Lean separates forced descents from the internal descents of independently ranked runs. |
| P2h1. **Met 2026-12-27**. Count arrangements for a fixed word. | M3, M8 | `runs_eq` in Lean reduces the sum to one binomial coefficient and one Eulerian polynomial per run. |
| P2h2. **Met 2026-12-27**. [Sum over packet words](proof-strategies/2026-12-27-packet-moments.md#sum-over-all-words-in-lean). | M3, M8 | Lean recurrence by remaining sizes and first label. |
| P2h3. **Met 2026-12-27**. Recover the moment from one evaluation. | M3, M8 | `moment_table` uses the existing `pack_digit` twice. |
| P2h. **Met 2026-12-27**. [Five passes to start](proof-strategies/2026-12-27-packet-moments.md#what-the-kernel-evaluates) on both Commander halves. | M3, M8 | Lean checks 40 and 46 passes. Both plans are in the default catalogue. |
| P2i. **Met 2026-12-27**. [Lower bounds on passes with two fixed swaps](proof-strategies/2026-12-27-two-swap-floor.md). | M8 | Paper proof and exact Python. At least 12 at 1/3. At 1/10 at least 17 on 99 and 18 on 100. |
| P2j. **Met 2026-12-27**. [Three named cards together](proof-strategies/2026-12-27-two-swap-floor.md#three-named-cards-together) on 99 cards. | M8 | All three remaining 17-pass schedules fail at 1/10. |
| P2k. **Met 2026-12-27**. [Count original A cards in final A](proof-strategies/2026-12-27-two-swap-floor.md#how-many-cards-return-to-a). | M8 | At least nine passes in the middle and 19 overall at 1/10. |
| P2l. **Met 2026-12-27**. [Bound how much middle error survives the final riffles](proof-strategies/2026-12-27-packet-damping.md). | M8 | 38 and 42 passes. Both opt-in plans have X < 3. |
| P2m. **Met 2026-12-27**. Use only the middle error observed after the final riffles. | M3, M8 | Lean, `three_phases_after_last` includes the old estimate as a corollary. |
| P2n. **Met 2026-12-27**. Prove the dimension bound on one packet. | M3, M8 | Lean, `packet_dimension` for every size t ≥ 17. |
| P2o. **Met 2026-12-27**. [One-packet convolution](proof-strategies/2026-12-27-packet-damping.md#the-one-packet-estimate-in-lean). | M3, M8 | Lean, `packet_operator` and `packet_operator_avg` allow any action on a larger pile. |
| P2p. **Met 2026-12-27**. [Both packets centered](proof-strategies/2026-12-27-packet-damping.md#applying-it-to-two-packets). | M3, M8 | Lean, `packetPair_sq` derives the interaction bound from the three averages. |
| P2q. **Met 2026-12-27**. Recombine the four orthogonal components of one final pile. | M3, M8 | Lean, `packet_blocks_le` gives the constant and centered squared multipliers on decomposed inputs. |
| P2r. **Met 2026-12-27**. [Randomize one input packet](proof-strategies/2026-12-27-packet-damping.md#revealing-positions-in-lean). | M3, M8 | Lean, `mix_first` and `mix_last` give 1 + J for either packet at every cut, with kernel bounds for all three Commander cases. |
| P2s. **Met 2026-12-27**. [Mix both incoming packets](proof-strategies/2026-12-27-packet-damping.md#numerical-inputs-without-a-permutation-matrix). | M3, M8 | Lean, `mix_both` and kernel checks give W < 1.04 at seven passes on 49 and 50 cards. |
| P2t. **Met 2026-12-27**. Apply the four moments to the packet operator. | M3, M8 | Lean, `Factors.apply` and `factors_seven` give W = 1.04 and Z = 0.016 on both sizes for weights with zero sign averages. |
| P2u. **Met 2026-12-27**. [Control sign using the last riffles](proof-strategies/2026-12-27-packet-damping.md#two-swaps-in-the-final-pile). | M3, M8 | Lean, `parity_seven` bounds either squared sign projection by 0.009 using two separated swaps. |
| P2v. **Met 2026-12-27**. Remove the parity condition. | M3, M8 | Lean, `destination_seven` applies to every incoming weight. Python now uses the same sign estimate when it fits. |
| P2w. **Met 2026-12-27**. Combine two destination bounds. | M3, M8 | Lean, `MomentBound.tensor` allows correlated inputs and unequal rates. `two_destinations` gives 1.0816 and 0.01664. |
| P2x. **Met 2026-12-27**. Middle moments at seven and nine passes. | M3, M8 | Lean, `budget_seven` and `budget_nine` check the scalar budgets for 0.149 and 0.032. |
| P2y. **Met 2026-12-27**. Transport the middle error. | M3, M8 | Lean, `middle_transport` derives the test bound from the moments and a link between the packet kernel and the test. |
| P2z. **Met 2026-12-27**. Prove the physical exchange and faster scripts. | M3, M8 | Lean, `cross_exchange` for arbitrary legal sizes and `damped_third`, `damped_tenth` for 99 and 100. |
| P2z2. **Met 2026-12-27**. Promote the two faster scripts to the checked catalogue. | M3, M8 | Lean checks the default plans, prices and factors at 99 and 100. |
| P4. **Met 2026-12-27**. [Score positions together](proof-strategies/2026-12-27-two-swap-floor.md#combining-positions-into-one-score). | M8 | Paper proof and exact Python raise the 1/3 floor to 13 and exclude the 19-pass example at 1/10. |
| P4b. **Met 2026-12-27**. [Combine overlapping triple tests](proof-strategies/2026-12-27-two-swap-floor.md#four-overlapping-triples). | M8 | Paper proof and exact Python exclude all 42,504 allocations of 19 passes at 1/10 at both sizes. |
| P4c. **Met 2026-12-27**. [Formalize the two statistical tests](proof-strategies/2026-12-27-two-swap-floor.md#what-lean-checks). | M8 | Lean proves `pair_score` and `overlapping_tests` on arbitrary finite observation spaces. |
| P5. **Met 2026-12-27**. [Share a checked script](../big-piles.md#how-the-time-comparison-works). | M3, M7 | Lean checks batch order invariance, concrete pile assignments and elapsed time. |
| P6. **Met 2026-12-27**. [Keep both destination marginals](proof-strategies/2026-12-27-packet-damping.md#keeping-the-order-in-just-one-destination). | M8 | Paper proof and exact Python give 37 passes at 1/3. Lean proves the collision formula and tensor inequality. |
| P6a. **Met 2026-12-27**. Certify the ordered-prefix run recurrence. | M3, M8 | Lean checks the shared factor, counts at six and seven passes and the 37-pass script in `ordered_third`. |
| P6b. **Met 2026-12-27**. Promote the seven-and-six middle split. | M3, M8 | The checked catalogue gives 133/53 at 1/3, or 85 seconds for the two-player assignment. |
| P6c. **Met 2026-12-27**. Put the extra middle pass on the cheaper pile. | M3, M7 | `ordered_either` proves both orientations in Lean. On 99 cards the catalogue includes both. |
| P6d. **Met 2026-12-28**. Transfer time bounds to prices that vary by riffle size. | M2, M3 | `AtLeast.of_price_floor` reuses `time_ge_linear`. Lean checks 151/53 in the two-speed example. |
| P7. **Met 2026-12-28**. [Combine the return count with three positions](proof-strategies/2026-12-27-two-swap-floor.md#what-two-separate-marginals-can-prove). | M8 | Paper proof and exact Python show why these two marginals alone cannot exclude 13 or 20 passes. |
| P7a. **Met 2026-12-28**. Formalize the obstruction from shared mass. | M8 | Lean, `Table.rectangle_bound` and `Dist.match_observations` give both sides of the test for finite observations. |
| P8. **Met 2026-12-28**. [Test whole routines on held-out repetitions](proof-strategies/2026-12-27-packets.md#test-a-whole-routine-on-fresh-runs). | M4, M5 | Paper proof and exact Python. One-sided TV bound for independent runs, allowing dependent passes within a run. |
| P9. **Met 2026-12-28**. [Track a card and the return count jointly](proof-strategies/2026-12-27-two-swap-floor.md#choosing-a-card-after-counting-returns). | M8 | Exact Python and paper proof. Choosing one name after observing the count improves the 13-pass test but leaves the example below 1/3. |
| P9b. Combine count-dependent tests of several positions. | M8 | Use joint count and position laws with pair or triple information to exclude the remaining allocations at 13 or 20 passes, or give a sharp limitation of the combined test. |

Background on each front:


1. **U, riffles.** They are still more than half of U at N=500, at 11 to 12 passes per pile and phase. The second-order
   version of the cancellation is done (section 2 of the two-sided note). An estimate that also averages the third order
   and up saves only another 0.1 to 0.5% (N >= 500), so that road is finished. The first phase now has
   its own average, over the ideal phase after it. What is left is damping of interior errors.
   **Lead (2026-12-25, `proof-strategies/2026-12-25-degree-by-degree.md`):** on statistics of one and two cards, computed in full, N=100 needs
   about 40 to 46 passes at 1/100 and 52 at 1/1000, where the certificate asks for 60 and 80. Three and more cards are not bounded yet.
2. **L, mixing.** `Script.Plays.mixing` assumes every riffle pools perfectly. Bounding what
   a few passes can pool would tie the cut count to the pass count.
   Open lead, not a bound: let S count pairs with card i directly above i+1, minus pairs
   with i+1 directly above i. One pass halves E[S] exactly (swap the two coins of an
   adjacent pair from different packets; brute force on 212 decks agrees). Uniform has
   E[S] = 0 and TV <= eps allows about 2 N eps, so at 1/1000 every gap would need
   about 9 passes instead of about log2(N-1). That helps for N <= 200 only.
   Obstacle: a stack can push S down by 1, and a deck prepared by cuts and stacks starts
   with S < 0. The bound needs a limit on that cancellation, and none is proved.
   Low priority (looked at again 2026-12-24, by hand, no proof either way). After r passes
   S is about N 2^-r, near 1 when the present bound stops. One cut and one stack of two
   known cards then add -1 for 4 s, less than the extra passes would cost. Dropping the
   pairs that stacks touch does not help by simple counting: W stacks can spread weight W
   over all pairs, and each pair only holds 2^-r.
3. **Lean for U.** For N <= 100, one ideal round before an error is used in full. Still missing:
   full cancellation behind two ideal rounds, and the chi^2 sum over piles. The first needs
   equal slices, so of these decks it applies to N=100 only; by a rough estimate it saves
   one pass per pile in late phases, 6 s at 1/100. **N=200, 500, 503 and 1000 have direct plans**
   (`FourPiles.lean`, `FiveHundred.lean`, `FiveHundredThree.lean`, `Thousand.lean`), with two or three routes at 200, two to four at 500
   and 503, and at 1000 cheap routes that take turns, six at 1/100 and eight at 1/1000. The argument for turns is general
   (`Rates.mixes_pair` in `PilePlans.lean`): any two symmetric tables such that the first and the last pile of a card
   determine the one in between. What is left there: fewer riffles, at every deck.
4. **General theory (operator direction 2026-12-24).** The headline decks are examples. Wanted:
   statements for all prices, and for all N and eps where possible. **L is done**: `Script.Plays.time_ge_any`
   (`AnySize.lean`) is one formula in N, cap, eps and constant prices. U is done for decks that fit in one hand
   (`one_hand`, `OneHand.lean`): plain riffling is within any factor above (3/2) / (1 - 3 eps / 2) of any plan as N grows with eps
   fixed (before 2026-12-25 this said "about two", which did not follow: the lower bound then lost eps L^2 / 2). Two hands likewise (`two_hands_between`, `TwoHands.lean`), a factor of about six in passes, for every N >= 4^(k+3) at eps = 2^-k.
   Any fixed number p of hands: `many_hands_between` (`ManyHands.lean`), two routes and 3 p ((3 L + 4) / 2 + k + 4) riffles, and
   `many_hands_factor` (`Factor.lean`): X at most a little over (9/2) p / ((p - 1)(1 - 3 eps / 2)), but only for astronomically large
   decks. Wanted: a useful threshold on N, and a number of hands that grows with the deck.

## Log

- **2026-12-28, choose a tag after counting (M8, P9).**
  `prefix_position_counts` computes the joint integer kernel for
  arbitrary prefixes and pass counts. Composing it through the
  two swaps gives TV at least 0.300501 and 0.303410 on the
  13-pass examples. Both exceed the upper endpoints for what
  follows from the two separate marginals alone. One adaptive tag
  cannot exclude these examples. The family floors stay at 13 and 20.

- **2026-12-28, held-out whole runs (M4, M5, P8).**
  `--holdout-runs` tests either tagged positions or the number of
  original directed adjacencies. Integer binomial inversion gives a
  one-sided confidence bound. The tests enumerate through eight
  cards and check the binomial tail and coverage on small samples.
  The rotation example is synthetic. No human pass law is inferred.

- **2026-12-28, two marginal laws in Lean (M8, P7a).**
  `Shufflemath/Marginals.lean` constructs an alternative law on the
  original space. It matches the two marginals, respects forbidden
  cells and attains the shared mass guarantee. The numerical flow
  checks remain outside Lean.

- **2026-12-28, limits of separate observations (M8, P7).**
  A flow gives a deck law matching the exact return count and the
  positions of names 0, 49 and n−1. For specific allocations at both
  sizes such laws reach TV below 0.279 at 13 passes and 0.092 at
  20 passes. These are examples of matching laws, with no upper
  bound on the physical scripts. The numerical proof uses integers.

- **2026-12-28, pricing all legal riffles (M2, M3, P6d).**
  The planner checks a proposed minimum on every pile from two
  cards to the hand limit in Lean. With fixed handling charges
  it can reuse the constant-price lower certificates. At 99 cards
  and 1/3 Lean accepts 53 seconds for the two-speed profile and
  rejects 54. A nested price formula with a two-second minimum
  at 17 cards gives 42 seconds even though the printed plan
  riffles only 49 and 50. The exporter shares the evaluator's
  tokenizer so nested `min` and `max` calls retain their grouping.

- **2026-12-27, two prices for two pile sizes (M3, M7, P6c).**
  At four seconds per pass on 50 and three on 49, the planner
  chooses six on A and seven on B, taking 151 seconds instead of
  152 with reference handling costs. The two-pile counts and
  elapsed times at the headline profiles stay unchanged.

- **2026-12-27, 37 passes by default (M3, M8, P6b).** Lean checks
  `commander_ordered`, both catalogue entries, 133/53 at reference
  prices and 37/11 for constant prices with a carry at most one cut
  plus one stack. The printed answers passed 46 serial and 28 shared
  checks. Dropping B's middle count to five fails even with the
  corresponding time reduction. All other headline entries keep
  their previous bounds.

- **2026-12-27, ordered runs (M3, M8, P6a).** Lean proves the
  ordered-prefix count at every cut and evaluates it at 49 and
  50 cards. The middle error is at most 0.254. Adding 0.068 from
  the ends gives 0.322 for the physical script with 37 passes,
  five cuts, five stacks and two carries.

- **2026-12-27, order reaching each destination (M8, P6).** Paper proof
  and exact Python. Seven passes on A and six on B in the middle give
  37 passes at 1/3, 133 seconds and a factor of 133/53 on both decks.
  The checked default still uses 38 passes and 136 seconds. Both take
  85 seconds with two equally fast players and two-second round trips.
  Lean proves `ordered_moment` and `tensor_marginals`. The Python counts
  agree with direct enumeration through seven cards and with the forward
  riffle law at every cut through six cards.

- **2026-12-27, checked assignments (M3, M7, P5).** Lean.
  `Parallel.perm_chance` preserves the law between handling steps.
  All 28 headline answers passed with `Parallel.valid`, using two
  players up to 100 cards and five above that, at two seconds per
  delegated pile. Seven deliberately corrupted schedules failed.
  At 1/10 this gives 91 seconds at 99 and 100, 1,216 at 500 and
  3,336 at 1,000. The headline L and X remain single-player bounds.

- **2026-12-27, observation bounds (M8, P4c).** Lean.
  `pair_score` and `overlapping_tests` prove the two generic
  inequalities from the finite TV and expectation APIs. The results
  page now gives the exact constant-price factors 38/11 and 42/11.

- **2026-12-27, overlapping triples (M8, P4b).** Paper proof and
  exact Python. All 19-pass schedules fail at 1/10. The last two
  cases on each deck use a joint test on four names reconstructed
  from their triple marginals. Its integer bound exceeds 0.10015.
  The fixed-swap floor rises to 82 seconds. The 53-second Lean
  floor for arbitrary legal scripts stays unchanged.

- **2026-12-27, score all positions (M8, P4).** Paper proof and exact
  Python. A clipped quadratic excludes all remaining 12-pass allocations.
  The weakest score bound exceeds 0.3405 on 99 cards and 0.3454 on 100.
  Literal shuffles check the moments and the uniform score recurrence.

- **2026-12-27, default Commander routines (M3, M8, P2z2).** Lean.
  At both sizes the reference times fall from 142 to 136 seconds at
  1/3 and from 160 to 148 at 1/10. L stays at 53 seconds. Lean
  checked all 46 generated answers including the 28 headline cases.
  The reference check, aggregate build and full targeted gate passed.
  The minimum for the fixed pair of swaps remains open.

- **2026-12-27, physical scripts (M3, M8, P2z).** Lean.
  `cross_exchange` transports all four coordinates through the
  exact two-pile exchange, including unequal packet sizes.
  `damped_third` and `damped_tenth` now prove both full scripts,
  with five cuts, five stacks and two carries. P2z2 promotes them.

- **2026-12-27, middle comparison (M3, M8, P2y).** Lean.
  `MomentBound.substitute` uses right translations of uniform
  reference orders. The packet average is exactly the existing
  `folded` density by `ideal_mean`. The full and marginal
  energies in `middle_transport` now have the checked values.
  The physical exchange and its test are next.

- **2026-12-27, scalar budgets (M3, M8, P2x).** Lean.
  The same paired polynomial gives moments at both middle pass
  counts. With the full and folded moments rounded up, the squared
  residuals fit in (2 × 0.149)² and (2 × 0.032)². These are the
  arithmetic inputs to the comparison. P2y connects them to tests.

- **2026-12-27, two destinations (M3, M8, P2w).** Lean.
  A general squared norm estimate for a product of kernels uses the
  sum of the two marginal variances. Both final Commander piles can
  now be treated together for every real input on the four packets.
  Remaining work includes the numerical middle moments and the
  connection between this joint weight and the two exchanges.

- **2026-12-27, arbitrary weights (M3, M8, P2v).** Lean.
  `packetPair_restore` charges exactly the energy removed by the sign
  projection times the squared norm of the projected final density.
  `Factors.all` needs only the rational inequalities and curvature
  test. Both Commander pile sizes meet them. Python keeps the older
  L1 estimate as a fallback and tests signed counts on seven cards.
  The next step is P2w.

- **2026-12-27, parity from the final pile (M3, M8, P2u).** Lean.
  Two separated swaps give a mixed difference. For GSR this
  reduces to second differences of the likelihood by descent count.
  `parity_seven` gives a squared norm below the 0.016 budget.
  P2v will use this on arbitrary weights. The earlier L1 proof
  remains valid and independent.

- **2026-12-27, one destination (M3, M8, P2t).** Lean.
  `packet_weight_le` constructs the four components directly from a
  joint weight. `Factors.bounds` checks the constant and the three
  centered rates against the rational inputs. The two Commander
  estimates use `batchChiSq` for the full density, the two one-packet
  moments and the join bound. The remaining parity condition on
  the weights is the subject of P2u.

- **2026-12-27, both input packets (M3, M8, P2s).** Lean.
  `join_descents` ranks the two lists separately by the existing
  `pat` and `exists_order`. The comparison at the cut contributes at
  most one. Two Eulerian sums bound the likelihood uniformly, giving
  `mix_both` for any two nonempty packets and any number of passes.
  Next is P2t.

- **2026-12-27, one input packet (M3, M8, P2r).** Lean.
  `InputRanks.sum_observation` counts arbitrary statistics of the
  GSR word counts by successive ranks among unused slots. Squaring
  gives the exact one-packet moment. Prefix sums let the kernel
  check all three cases in one small module, `InputFifty`. The
  independent Python test uses the first-rank and subset counts.
  The headline plans haven't changed. Next is P2s.

One entry per landed change: what changed, evidence, next step.

- **2026-12-27, [limits of the position tests](proof-strategies/2026-12-27-two-swap-floor.md#where-the-position-tests-stop) (M8, P2k follow-up).**
  Paper proof and exact Python. At either size, 2/2, 5/5, 2/3 passes
  the return count and every individual position test in the
  18-pass checker at 1/10. This is an obstacle to raising the floor,
  even with exact real arithmetic. The full deck is undecided.
  The corresponding example at 1/3 is 2/2, 3/3, 1/1.

- **2026-12-27, combining the four components (M3, M8, P2q).** Lean.
  The mean, either packet alone, and both packets together give
  orthogonal terms before and after the final pile action. The bound
  uses the largest centered multiplier and charges the mean separately.
  Next is P2r, the exact one-packet calculation. Sign cancellation,
  the passage to two destinations and the physical script still need
  Lean before the shorter opt-in scripts can become the default.

- **2026-12-27, both packets centered (M3, M8, P2p).** Lean.
  Reusing the pile projections gives the exact interaction energy.
  The larger packet can always supply the dimension factor when
  both have zero average and zero sign projection. Next is P2q.

- **2026-12-27, convolution (M3, M8, P2o).** Lean.
  The centered, unsigned error in a packet of s ≥ 17 costs at most
  its second moment divided by s−1 in squared operator norm. Averaging
  over the other packet suffices for the two-packet interaction.
  This simplifies the paper proof without changing the four reported
  bounds. Next is P2p.

- **2026-12-27, dimension on one packet (M3, M8, P2n).** Lean.
  Every nonzero invariant space outside constants and sign has
  dimension at least t−1 for all t ≥ 17. This combines the estimate
  on copies of a single card with `dim_big`. Next is P2o.

- **2026-12-27, three phases (M3, M8, P2m).** Lean.
  The comparison can depend on the actual final kernel. This covers
  any two exchanges including ones that change pile sizes. Next is
  P2n, the first dimension estimate for the middle error.

- **2026-12-27, [order within packets](proof-strategies/2026-12-27-packet-damping.md) (M8, P2l).**
  Paper proof and exact Python. The last seven riffles reduce the
  middle error. Both decks now have 5, 7, 7 at 1/3 and 5, 9, 7 at
  1/10 in the opt-in planner. All four factors are below three.
  The Lean default is unchanged. Next is P2m.

- **2026-12-27, [return count](proof-strategies/2026-12-27-two-swap-floor.md#how-many-cards-return-to-a) (M8, P2k).**
  Paper proof and exact Python. At 1/10 the middle batches must each
  be at least four with sum at least nine. Combining this with position
  events excludes every allocation of 18 passes. The time floor for
  these swaps rises to 79 seconds. Next is P2l, the residual middle error.

- **2026-12-27, [three positions](proof-strategies/2026-12-27-two-swap-floor.md#three-named-cards-together) (M8, P2j).**
  Paper proof and exact Python. The stable rank recursion handles any
  fixed number of names in one pile. At 99 cards tracking three of them
  excludes the last three 17-pass allocations at 1/10. This raises
  the floor for these swaps to 76 seconds, leaving L = 53 for all
  scripts. Next is P2k, the count across the two swaps.

- **2026-12-27, [one- and two-card tests](proof-strategies/2026-12-27-two-swap-floor.md) (M8, P2i).**
  Paper proof and exact Python. Keeping exactly the Commander split,
  two swaps and final stack, six independent batch lengths need at
  least 12 passes at 1/3 and 17 or 18 at 1/10. At the reference
  prices these scripts cost at least 58, 73 or 76 seconds respectively.
  The all-script L remains 53. Next is P2j. Three of 26,334 allocations
  at 17 passes on 99 cards survive the selected position tests.

- **2026-12-27, [five passes on each half](proof-strategies/2026-12-27-packet-moments.md#what-the-kernel-evaluates) (M3, M8, P2h).**
  Lean. `compute_eq` proves the table evaluation, and the kernel
  checks first-phase moments below 1.564 and 1.608 for 49 and 50.
  `packet_third` and `packet_tenth` certify the 40- and 46-pass
  scripts. At both sizes the default U falls from 151 to 142 seconds
  at 1/3 and 169 to 160 at 1/10. L stays 53. At constant prices with
  carries no dearer than a cut and stack the factors fall to 40/11
  and 46/11. Next is P2i. Five cuts are minimal, but the fewest passes
  for two swaps remain unknown.

- **2026-12-27, PacketDigits (M3, M8, P2h3).**
  Lean. Every coefficient is at most the number of pairs of orders.
  Two digit extractions in `table_entry` recover both descent indices.
  Next is the numerical evaluation in P2h.

- **2026-12-27, [binary packet words](proof-strategies/2026-12-27-packet-moments.md#sum-over-all-words-in-lean) (M3, M8, P2h2).**
  Lean. `total_batch` and `batch_step` give a recurrence for the full
  generating function. Four integer evaluations agree with the Python
  grouping by numbers of runs, including both Commander sizes. Next
  is P2h3. The short scripts remain opt-in.

- **2026-12-27, [orders inside runs](proof-strategies/2026-12-27-packet-moments.md#count-the-pairs-by-runs) (M3, M8, P2h1).**
  Lean. `orders_euler` applies to any set of positions, including one
  with gaps. In `weight_eq`, each choice of positions for the first
  run leaves the same counts for the remaining word. This eliminates
  all subset enumeration for a fixed word. Next is P2h2.

- **2026-12-27, [runs of packet labels](proof-strategies/2026-12-27-packet-moments.md#count-the-pairs-by-runs) (M3, M8, P2g).**
  Lean. For any monotone packet labels, `by_word` separates the descents
  of the common word from the two sums over internal orders. The
  specialization `counts_by_word` gives the generating function of the
  paired counts. The fast evaluation still needs a counting argument.
  Next is P2h1.

- **2026-12-27, [packet moment](proof-strategies/2026-12-27-packet-moments.md#what-lean-checks) (M3, M8, P2f).**
  Lean. For any partition and any real weights, the second moment
  after averaging is a sum over pairs with matching packet labels.
  For a single cut after GSR riffles, `folded_moment` gives the exact
  weighted sum by two inverse descent numbers. The proof of `row_sum`
  recovers the marginal check of the Python implementation. Both the
  new module and the aggregator build. Next is P2g.

- **2026-12-27, [five-pass starts](proof-strategies/2026-12-27-packet-moments.md) (M8, P2e).**
  Paper proof and exact Python. Runs of packet labels give a bivariate
  Eulerian recurrence for the exact first-phase moment. At both Commander
  sizes use 5, 9, 6 per pile for 1/3 or 5, 11, 7 for 1/10 with exact cuts.
  The reference factors are 142/53 and 160/53. The latter still exceeds
  three. The default Lean catalogue retains 151/53 and 169/53. Tests
  check every cut through seven cards by direct counting and through
  six by independent forward riffles. Next is P2f.

- **2026-12-27, [shorter Commander scripts](proof-strategies/2026-12-26-ends-in-mean-square.md#one-fewer-middle-riffle) (M1, M3, M8, P2d).**
  Lean. Reversing the names cancels the even remainder in the first
  cross term. The exact product distance replaces the sum in the
  middle. With B taking one fewer middle pass, 99 and 100 cards need
  at most 151 s at 1/3 and 169 s at 1/10. L stays 53. The factors at
  all constant prices with carries no dearer than a cut and a stack
  fall to 43/11 and 49/11. The 1/10 script still has one more pass
  than a paper certificate. Lean accepted the 28 printed catalogue
  answers and 20 additional cases including 60 cards with hands of
  30. Next is P2e.

- **2026-12-27, [recursive pools](proof-strategies/2026-12-27-recursive-pools.md) (M9, P3f).**
  Paper proof and exact Python. A recursion for the observed second moment
  and a bound charging only the visited nodes give one rule at every N
  with hands of 50. A polynomial certificate gives TV at most 0.099153
  for seven draws or 0.328978 for 25. The planner can pool larger groups
  at the bottom. At 2,000 cards the resulting fixed scripts cost 2,353 s
  against L = 419 for seven at 1/10 and 2,556 s against 380 for 25 at 1/3.
  Literal tests check small named decks, the exact moment and the printed
  scripts. These are prefix results only. Next is P2d.

- **2026-12-27, fewest whole-deck riffles (M8, P2c).** Lean.
  `ValidLimits.fewest` reduces a table to its endpoints using
  `rifflePassTV_mono` and the exact law for cut-free scripts. At 1/3
  the last size for seven is 51, for eight it is 83. At 1/10 the last
  size for nine is 57, for ten it is 92. This covers 2 to 100 and
  confirms nine and eleven for Commander. The fewest passes with two
  swaps is still open. Next is P3f.

- **2026-12-27, [merging reserve piles](proof-strategies/2026-12-27-colored-draws.md#the-part-detected-by-two-cards) (M9, P3e).**
  Lean. The prediction for two marked cards holds against any test on
  the full recorded assignment. `PairProjection.merge` covers any choice
  of hidden piles. Exact Python checks every assignment on small decks,
  including several merged groups. The degree decomposition and the
  physical plan remain paper proofs with exact Python. Times unchanged.
  Next is P2c.

- **2026-12-27, [how the final order contributes](proof-strategies/2026-12-27-colored-draws.md#what-lean-checks) (M9, P3d).**
  Lean. `OrderErrors.of_mixture` handles incoming orders conditional on the
  selected names. `OrderErrors.of_two_riffles` uses `dens_sq` for each
  independent output batch. `DrawsWithin.of_order` combines the assignment
  and final errors for the ordered tuple, allowing the interaction term
  to be bounded in absolute mean. Two batches on 50 cards have half RMS at
  most 0.035632946 for 11 passes each or 0.145191067 for nine. The combined
  bounds of 0.091325 and 0.291104 still depend on three assignment estimates
  and the physical representation, on paper with exact Python. The fixed
  script times and factors are unchanged. Lean accepted all 28 printed
  catalogue answers and eight additional cases. The aggregate build,
  catalogue export and all 79 test files passed. Next is P3e.

- **2026-12-27, [allocations for ordered draws](proof-strategies/2026-12-27-cut-obstructions.md#checking-the-allocation-bound-in-lean) (M3, M9, B4).**
  Lean. Mark any fixed positions. Each reverse split pays for at most a central
  binomial coefficient of choices. A threshold on the falling factorials
  bounds the remaining orders without sorting. For 100 draws from 500 with
  hands of 50 this proves at least 17 cuts and 18 GSR passes at 1/3 or 1/10.
  The fixed plans still have paper proofs with exact Python, giving 1079/122
  and 1151/122. At 1/100 or 1/1000 the lower bound rises to 126 seconds.
  Full-deck lower bounds at 1/3 rise from 107 to 123 seconds at 200, 324 to 404
  at 500, 547.60 to 618.88 at 503 with prices by size, and 717 to 953 at 1000.
  U is unchanged. Lean checked all 16 revised catalogue answers and eight other
  cases including 500 cards with hands of 35. The aggregator, catalogue export,
  exact reference controls and all 79 test files passed. Next is P3d.

- **2026-12-27, [how many hands must reach each place](proof-strategies/2026-12-27-cut-obstructions.md#how-many-hands-must-reach-each-place) (M3, B3).**
  Lean. `Packets.with_outcomes` gives both cut proofs the same family of outcomes.
  For H = ⌈n/m⌉ and D = ⌈(1−ε)n/m⌉ ≥ 2, `Script.Plays.cover_cuts_by` proves a floor of
  2H + D − 3 cuts. The first D − 2 joins cannot give any packet enough possible names.
  Each later join can help at most m cards. At 1/3 the time lower bounds in seconds rise
  from 91 to 107 for 200 cards, 300 to 324 for 500, 524.9 to 547.60 for 503 with the
  size-dependent profile, and 713 to 717 for 1000. The plans are unchanged.
  At 200 cards the all-prices factor falls from 49/4 to 49/8. Lean checked the four revised
  answers and five off-catalogue cases. The full gate passed, including the catalogue
  export and all 79 test files. Next is B4, the allocation bound for ordered draws.

- **2026-12-27, [the fifth cut](proof-strategies/2026-12-27-cut-obstructions.md#what-lean-proves) (M3, M8, B2).**
  Lean. `Packets.terminal` converts a fixed script to one packet path across a family of outcomes.
  `Wide.five` and `Script.Plays.five_cuts_by` exclude four cuts at TV up to 0.381 for 99 and 100 cards with a limit of 50.
  The usual two swaps attain the minimum number of cuts at TV 1/3 and 1/10. L rises from 49 to 53 s
  at both targets. X falls to 154/53 and 172/53. At 1/100, L rises from 55 to 56 and 59 s respectively.
  At 1/1000 both go from 55 to 59 s. All actions and upper times are unchanged. Lean checked the eight
  printed answers and four boundary cases. H5 was already met in the TauCeti migration. Next is B3.

- **2026-12-27, [two deals for 500 and 503 cards](../big-piles.md#two-deals-for-500-or-503-cards) (M3, F5).**
  Lean. `Fair.degree_space` isolates the statistics orthogonal to smaller degrees.
  `Renames.exists_shape` uses TauCeti's Specht decomposition to constrain both sides of a
  contributing shape. `Fair.eigen_hook` uses its hook formula and a bound on every row.
  This avoids the conjecture about the minimizing shape. All four `Rates` certificates
  now check one hook product bound and one full trace inequality for the high degrees.
  At 503 cards, degrees 280 and up use 503! / 100^503. For both decks a three-card
  `Shrinks` bound helps. The two-deal ideal TV bounds are 0.2484 at 503 and 0.08124 at 500.
  Including the riffles, U at 503 and 1/3 falls from 4320.60 to **3403.46 s** (X from 8.23 to 6.48).
  At 500 and 1/10 it falls from 2628 to **2092 s** (X from 6.99 to 5.56).
  L is unchanged. `pile_numbers.py` regenerates the single-route tables, `pair_numbers.py`
  the alternating one. The full gate passed, including the catalogue export and all 79 test files.
  The exact minimum dimension remains open. Next is H5.

- **2026-12-27, [packet symmetry for Commander](proof-strategies/2026-12-26-two-full-piles.md) (M1, M3, A5).**
  The two-card calculation now uses the same top-to-top deal as the printed steps.
  Conditioning comparisons on subset membership gives a sharper bound on two-row shapes.
  Split the four packets into 16 patterns according to which internal orders matter.
  A middle swap uses the largest weighted trace over those patterns. At both 99 and
  100, 7/7, 8/8, 8/8, 7/6 saves nine riffles at 1/1000. At 1/100 the simpler
  7, 10, 7 on both piles saves one. The same 68 passes as before reach 1/10,000.
  Paper proof and Python with bounded rounding error. Exact checks of the triple
  share on 6 to 8 cards. These changes apply to `--unproved` only. Next is F5,
  using true dimensions in Lean.
- **2026-12-27, [dealing into a grid](../big-piles.md#a-grid-for-1000-cards) (M2, D8).**
  Lean. `Fits.reaches_of_powers` separates the rate of a table from the physical script.
  At 1000 cards the same `Rated` row that gave 392 now gives 131. One full deal takes 380
  cuts, 380 stacks and 379 carries. The number of routes and the dimension bound are
  unchanged. With the separate alternating routes of `Thousand`, giving every pile
  15 initial passes leads to a simpler plan at 1/1024. Its 2720 passes, 579 cuts,
  579 stacks and 544 carries give factor 16 for every threshold from 1/1024 to 1/128
  and constant prices with a carry at most a cut and stack. See `ThousandFactors.lean`.
  For five players, the lower bound rounded to whole job time units shows that assigning
  one column to each player is optimal with fixed handling and the example round trips.
  Paper proof and exact Python for the scheduling claim. The default planner and tables
  are unchanged. Next is A5, three-card patterns at 1/1000.
- **2026-12-27, [short cycles](proof-strategies/2026-12-26-clumpy-coupling.md#from-pair-distances-to-tv-using-short-cycles) (M4, C2).**
  A uniform permutation splits into cycles. Factoring those into short cycles lets
  the proof choose cheaper exchanges. At 50 cards and 1/100 this saves one pass
  both at stay 0.55 (90) and at 0.6 (191). Paper proof and floating point with a
  rounding margin. The slow decay of the original pair bounds is still open.
  Added `--clumpy-only` to the table generator. Next is D8, smaller factors above 800.
- **2026-12-27, [what the cuts can do](proof-strategies/2026-12-27-cut-obstructions.md) (M1, E2 and M9).**
  At both headline thresholds L rises from 23 to 27 seconds at 52 by testing the two
  ends of the overlapping hands, and from 49 to 53 at 99 and 100 by ruling out four cuts.
  The two-swap routine uses the minimum number of cuts. Counting allocations gives at least
  44 cuts at 500, 110 at 1000 and 17 for 100 draws from 500, raising that draw floor to
  122 seconds. Paper proofs and exact Python. Lean checks the general count test and
  `commander_quota`. The Lean catalogue is unchanged. Next is C2, a tighter clumpy bound.
- **2026-12-27, [no fillers](proof-strategies/2026-12-27-repeated-routes.md) (M9, P3c).**
  Paper proof and exact Python. A dimension bound using mean leg lengths and the existing marked-card
  traces gives one rule for all 900 sizes with hand limit 50. The largest TV bounds for the two
  thresholds are 0.293785 and 0.099655. `check_even_piles.py` verifies and replays all 1800 scripts.
  At 1/10 the search gives U/L = 361/78 for 150 cards, 958/195 for 300 and 1582/282 for 400.
  Reusing the bound for the 192-pass draw plan sharpens its TV guarantee to 0.091325.
  The Lean catalogue and the general planner's headline rows are unchanged. Next is E2,
  a larger lower bound at 52 to 100 cards.
- **2026-12-27, [fixed counts for two output piles](proof-strategies/2026-12-27-colored-draws.md) (M9, P3b).**
  Paper proof and exact Python. Merge unused destinations in the pair projection, separate the source
  counts from the named assignments, and average projected GSR errors over colorings. For 100 draws
  from 500 at 1/10, the [routine](../big-piles.md#if-you-need-100-cards-from-500) takes 192 passes
  with TV ≤ 0.091326, down from 240. L = 90 s, U = 1151 s, X ≤ 12.79. At 1/3, 168 passes,
  L = 90 s, U = 1079 s, X ≤ 11.99. Five players take 744 s and 726 s at two seconds per round trip.
  These figures cover only the ordered prefix. Next is P3c, smaller gaps between available deck sizes.
- **2026-12-27, [shared probability API](../README.md#using-the-mathematics-without-running-a-search) (M6).**
  `probability.py` supplies the same exact integer GSR masses to the overlap, clipped-mass,
  failure-mixture and chi-square calculations. Physical assembly lives in `actions.py`.
  The former arithmetic imports in `routing.py` still work. The tests compare the likelihood
  ratios with the separate literature calculation and check both total mass and multiplicity.
- **2026-12-27, [parallel assignments](../big-piles.md#share-the-riffles) (M9).** Paper proof and
  exact Python. A dealer and four helpers take at most 267 s for the private-count 100-from-500 plan
  at 1/10, including two seconds per delegated pile. The assignment bound is for that script and
  serial handling policy. Headline L and U continue to refer to a single player.
- **2026-12-27, [clipped history masses](proof-strategies/2026-12-27-interactions.md) (M1, E2).**
  Paper proof and exact Python. Account for unusually likely permutations and combine successive passes
  on an unchanged pile using the longest guaranteed batch. At 100 cards, cap 7 and 1/10 the lower bound
  rises from 480 to 489 s. The cap-50 headline does not improve, so E2 remains open.
- **2026-12-27, [complete packet replay](proof-strategies/2026-12-27-packets.md) (M4).**
  Paper proof and exact Python. Complete source words give a transition matrix, a lower bound from
  tagged positions and a conditional error allowance. The synthetic example has stay fraction 1/2 and
  TV at least 5/6 for every number of passes. Actual sleeve measurements remain open.
- **2026-12-27, several output piles (M9, P3b).** [Instructions](../big-piles.md#if-you-need-100-cards-from-500).
  Paper proof and exact Python. With private counts, two dependent outputs and a common reserve give
  TV ≤ 0.087839 in at most 546 synthetic seconds, counting the lookup. With fixed counts, prune unused
  riffles and merge unused columns of the last route. At 1/10 this takes 1295 s versus 1878 for the full deck.
- **2026-12-27, arbitrary overhang (M7, P1b).** Lean proves `overlap_tv_le` and `Script.Plays.two_cut_bound`.
  At 60 cards and cap 50 the planner improves U/L from 142/26 to 92/30 at 1/3, and from 163/26 to **139/30** at 1/10.
  The upper theorem allows unequal batches. Search uses two equal initial batches and up to four equal later ones.
  At 100 cards and TV 1/10, cap 90 gives 119/30. Caps 60 and 75 still favor halves at 172/39 and 172/33.
  Next improvement for this family would be to damp the initial errors and recover 7, 9, 9, 8.

- **2026-12-27, overlap and support (M7, P1b).** Lean now checks the coin bound in the planner (`known_support`)
  and the existing three-cut test at ε < 1/n. At 99 or 100 with cap 100 and TV 1/10 this gives 22 to 33 s, X = 1.5
  (`times_whole_deck_support`). At 60 with cap 50 the Lean minimum rises from 17 to 26 s at 1/3 and 23 to 26 s at 1/10.
  The plans still take 142 and 163 s. Lean proves the general missing-card event bound (`Script.Plays.tv_ge_of_missing`),
  reusing the hypergeometric sampling law in `Sampling.lean`. The [sharp two-cut theorem](proof-strategies/2026-12-27-two-cuts.md)
  additionally needs the layout argument on paper. It raises the optional lower bound from 26 to 30 s at both thresholds.
  The existing `--unproved` plans give 86/30 and 118/30. For the latter, formalizing that upper bound alone would bring the
  default factor below 5 even at L = 26. This is still open.
- **2026-12-27, short draws (M9, P3b).** [Paper proof and exact Python](proof-strategies/2026-12-27-pooled-draws.md).
  Compare the joint ordered draw with sampling without replacement. At TV 1/10, cap 50, seven draws from 500 cost 561 s
  against L = 66 (X = 8.5), from 1000 cost 1149 s against L = 136 (X ≤ 8.45). These lower bounds are for the draw task.
  The [instructions](../big-piles.md#if-you-only-need-a-few-cards) end at the promised draw. Next, handle two final piles
  with dependent counts and bound the finite riffles there.
- **2026-12-27, shared mathematics (M6).** `Dist.tv_map_le` and `Dist.tv_map_eq_of_ratio` in `Observation.lean` give
  contraction and equality for an observation, applied to inverse descents. TauCeti supplies both the Eulerian summation
  step and the exact second central moment in `Descents.lean`. Python shares the Eulerian row and product chi-square calculation.
  Fixed upward rounding in the randomized routing report when a scaled square lies just above a perfect square.
  The exact squared feasibility check was unaffected.
- **2026-12-26, 7, 11, 7 is probably not the shortest either** (M8, paper proof + Python, not reviewed). The certificate by degree puts 7, 10, 7 (48 riffles instead of 50) within 0.0210 at
  100 cards. So M8's "shortest of its kind" is false for this routine too, if that certificate is right. For 7, 9, 7 and shorter the certificate says nothing (its part for high degrees
  explodes).
- **2026-12-26, TauCeti carries the riffle facts** (M6). Lean 4.38.0-rc2, Mathlib `3b556f81`, TauCeti `3ce8edf4`. Below `HumanTime/` there are now four files, `Laws`, `Eulerian`,
  `RiffleLaw` and `Blocks` (735 lines), instead of 60 with 18,700 lines; `Shufflemath/` went from 48,600 to 30,900 lines with every result kept. Sorting words, the Bayer-Diaconis count and the
  Eulerian numbers are TauCeti's. The two-pile chain is new and short (`OneNumber.lean`): only the number of cards of the first pile that are still in it matters. The old files stay in
  `Earlier/`, which got small repairs for the new version and alone may use `native_decide`; `Shufflemath/` is built with Lean's default, which refuses it.
- **2026-12-26, an independent review** (M6, M8). `Definitions.lean` and `MainResults.lean` state the claims of the README and the players' pages with Mathlib only. The minimums now hold for the
  printed lists of steps at constant prices (`AtLeast.steps`). Corrected: seven riffles of 52 cards leave 0.3341, just over 1/3, not within it. Open: the general theorems (`every_deck`,
  `hand_of_fifty`) and prices by size are still about scripts; the planner's `nothing_faster` could use `AtLeast.steps`.
- **2026-12-26, the latest TauCeti has riffle shuffles** (M6; commit `3ce8edf4`, 2026-12-26, not the one pinned here). `TauCeti/Probability/RiffleShuffle`: `riffleShuffle q n` as the law
  of the standardization of a uniform word, "an a-shuffle and a b-shuffle are an ab-shuffle", the Bayer-Diaconis formula; also Eulerian numbers, Worpitzky and Johnson schemes. `HumanTime/`
  uses about 100 names of the 20,600 lines below it, and about half of those lines prove these known facts. The upgrade also needs Lean 4.38.0-rc2 and a newer Mathlib. Being tried in a copy.
- **2026-12-26, the shorter routine for halves, in Lean** (P2b; M1, M7). 99 and 100 cards: U 175 to 154 s at 1/3 and 196 to 172 s at 1/10 with L = 49, so X 3.1 and 3.5; at 51 to
  98 cards 4 to 8 riffles fewer than the planner had. The first and last phase are bounded in mean square, only the middle one by its distance
  ([proof](proof-strategies/2026-12-26-ends-in-mean-square.md)). `HalfDeck.lean`, with `ThreePhases`, `SwapNumbers`, `SlicesAhead`, `OneSwap`, `PileNorms`, `SmallerPile`; the planner finds
  such plans itself (`two_halves.ends_plan`, `two_swaps_work`). At every price 100 cards are within 50/11 at 1/10 and 4 at 1/3. Next: P1c, swaps off by a few cards.
- **2026-12-26, the library split in two, and pages for readers** (M6, H1 to H4). `lake build` now builds only what the results use: 71 earlier modules, trimmed
  to the declarations that `HumanTime` needs, and `HumanTime`. The whole earlier library is in `Earlier/`, unchanged but for its imports; `lake build Earlier` and the gate
  build it. Both libraries use the same names, so a file can import one or the other, not both. New: `Reaches.within_counts` and the factors at all prices for
  1/3 and 1/10 (`HeadlineFactors.lean`; 4 at N=52 and 58/11 at N=100, 1/10), and the planner accepts a free carry, which it wrongly refused.
  Evidence: Lean, full gate. Next: H5, or G1 (51 to 98 cards).

- **2026-12-26, thresholds 1/3 and 1/10** (operator; M1 done, B1 and A7 closed). All seven headline decks have Lean plans and minimums there; `catalogue_good` now
  covers 28 answers. (1) *Four cuts*: colour the deck with two colours. As long as two full hands have had at most three cuts, some run of `cap` cards still shows
  how many cards of one colour lie before some point, and a uniform deck shows any given number there less than 2/3 of the time (`ColourEvents.lean`). So the TV
  distance is above 1/3, where the argument by single cards only gave 1/N. L at N=100, 1/100: 51 -> 55. (2) *One carry less per exchange* (`exchange`, `TwoPiles.lean`): cut the
  second pile first. U at N=99 and 100 falls by 1 s. (3) From 200 cards on, L counts orders and the entropy of the split. Evidence: Lean, full gate. Next: M6.

- **2026-12-26, what stands between Lean and 4x at 99 and 100 cards** (A7; no interval moves). With L = 55 the target is U <= 220 s. (1) *Phase by phase*, even with
  every single error seen through the exchanges next to it, about 70 passes at 1/100 (233 s, 4.2x) and 94 at 1/1000 (314 s, 5.7x); 90 passes (5.5x) with the second-order
  terms at 0. The first phase gains little: an error before an exchange keeps "first and last card from different halves", three times the junction
  term behind one. (2) *By degree*, 49 and 68 passes (169 and 235 s) on paper. At 1/1000 that is 4.3x at L = 55, so Lean also needs L = 59, the fifth
  cut, known only from a search through 90 billion scripts. Evidence: floating point, `dev/human_shuffle_planner/phase_by_phase_floor.py`.
- **2026-12-26, 52 cards without carrying, in Lean** (M1, A7 first half). The deck lies still: riffle its first 50 cards, then its last 50, then its first 50.
  Between phases one cut and one stack move the border by two cards, so no packet passes another. A riffle read from the other end is a riffle
  (`riffle_turn`), so the plan is one phase repeated with the whole deck turned round in between (`turning_eq`, `TurningPile.lean`), and the certificate by
  degree applies (`turning_degree`). U: 86 -> **84** s at 1/100 and 106 -> **103** s at 1/1000, X = 2.8 and **3.43**, at every price of carrying. The old norms
  gave 0.0010009 at 1/1000, just too much. `push_sq_le` now takes the part that one card at a time explains out of the mean square before it divides by
  the dimension (`push_flat`, `OneCard.lean`): 0.000993. Evidence: Lean. The pile with a resting packet (`RestingPile.lean`) had no use left and is gone.
- **2026-12-26, Lean checks what is printed** (M3 done, operator's rule). A script names slots, the planner counts piles along a row; `Steps` (`Steps.lean`) is
  the printed language, and `say_expect` proves that the steps have the law of the script they came from. For each answer `lean_check.py` writes the steps, prices, time,
  threshold and lower bound into a Lean file; `Entry.Good.works` and `Entry.Good.fastest` (`Answer.lean`) prove it by evaluation, 7 s to a minute. Python bugs in
  translation or pricing now make the check fail and nothing is printed. Unproved plans need `--unproved`. M1 has new targets, met only by unproved plans. Decks that fit in one hand need no catalogue
  (`one_pile_works`, `at_least_of_gaps` (now `at_least` with `known_gaps`)): 13 riffles and at least 18 s for 50 cards at 1/100. Next: A7 or the rest of G1.
- **2026-12-26, a hand of 50 up to 1000 cards, in Lean** (M2, D7 done). Statistics of nearly all cards are now bounded in ranges, by the trace on J cards, J at least as many as they use, and the dimensions they need among those J (`Topped` in
  `EvenRate.lean`, from `Fair.eigen_top`). Two ranges are enough. `hand_of_fifty` covers 51 to **1000** cards (was 850): at most **420** above 800 cards (287 up to 850, was 352), **392** at N=1000. The dimensions are one table for 1000 cards in
  21 piles, in a file of its own (`HandTable.lean`, about 6 minutes, 15 GB). Evidence: Lean; numbers from `hands_numbers.py`. Headline L, U and X do not move; the plans for the headline decks stay far tighter. Next: D8, C2.

- **2026-12-26, a hand of 50 up to 850 cards, by blocks of two sizes, in Lean** (M2, part of D7). `transpose_reaches` now takes any symmetric table `W` of positive blocks that leaves a card above and below them (`HasRoom`); what a pile
  keeps is its tail, so the special block of its own is gone. `Rated` is for tables in which each pile sends q + 1 cards to b partners and q to the others (`mixTable`). `hand_of_fifty` covers 51 to **850** cards (was 750): **53** up to 250
  (was 57), **92** up to 400 (117), **150** up to 600 (204 up to 500, 313 above), **208** up to 750 (313), 218 up to 800, 352 up to 850 (was nothing). Evidence: Lean; numbers from `hands_numbers.py`, which finds the best x by
  Newton's method now. Headline L, U and X do not move. Next: D7 up to 1000 cards by ranges of J.

- **2026-12-26, later phases undo errors of clumpy riffles** (M4, part of C2). Two cards that meet again in a riffled pile forget their order there, so an early phase is charged only for pairs that never do. U falls at every deck
  above one hand: N=52, stay 0.55: 968 -> **680 s** at 1/100, 1585 -> **1003 s** at 1/1000; N=99 and 100 by 7 to 10%; 5% or less from 200 cards on, where most pairs do not meet. Evidence: paper proof + Python in doubles with a margin,
  four small plans against exact laws; no review. Next: C2, the one bad case of the coupling.

- **2026-12-26, traces over fewer cards do not carry D7** (M2, no factor moves). See the row of D7 for the numbers. Below 750 cards they would give 301 for 313 and 190 for 204, not worth new Lean. Evidence: floating-point
  search on every ninth deck from 101 to 1000. Next: C2 with later phases damping the first, or D7 with mixed blocks.

- **2026-12-26, plans for clumpy riffles of any deck** (M4). The planner had them up to 7 cards only. Two decks that differ by one exchange are riffled backwards together; the distance is then a recursion on pairs of
  places. First bounds for a full hand: 91 passes at stay 0.55 and 192 at 0.6 for 1/100 (16 for perfect riffles). Loose: 22 passes where 11 do for 5 cards at 0.6. Evidence: paper proof + Python in doubles with a margin
  for rounding, checked against exact laws up to 6 cards and one plan with two piles (`tests/test_clumpy_riffles.py`); no review. Next: C2, D7.
- **2026-12-26, signed neighbours do not raise L at N=52** (E2, step (b); lead dropped). Set two neighbours aside as single cards, riffle the rest, put them back exchanged, with one pass of all cards before and one after. This
  one exchange costs the count 1/4, so at 6 passes 0.516 is left, and the argument needs 0.561 at 1/100: not even a seventh pass is forced. At 1/1000 it stops at 8 passes at best. A finer count would have to leave out cards and places by script.

- **2026-12-26, a hand of 50 up to 750 cards, in Lean** (M2, part of D7). A plan may use more piles than hands: a deck just short of full hands is dealt more evenly in one or two piles more. `hand_of_fifty`
  now covers 51 to **750** cards: 57 up to 250, 117 up to 400, **204** up to 500 (was 271), **313** up to 750 (was nothing). Evidence: Lean; numbers from `hands_numbers.py`. Headline L, U and X do not move. Next: D7, E2.

- **2026-12-26, a joint is worth at most one surviving gap, for one evenly riffled pile of any size** (E2, step (a); no bound moves). The bias of two places depends only on their distance and has a one-line
  recursion; two invariants give |bias| <= 2^-passes. Evidence: paper proof + exact Python (`tests/test_signed_neighbours.py`), no review. Next: step (b), scripts that hold cards out; else D7.

- **2026-12-26, signed neighbours, a lead for E2** (M1; no bound moves). Counting neighbours with a sign, gaps made by a riffle count exactly 0. Three ways to bound the rest fail, with counterexamples;
  one survives in floating point: in one evenly riffled pile a joint is worth at most one surviving gap. Evidence and the three open steps: `proof-strategies/2026-12-26-signed-neighbours.md`. Next: its step (a), else D7.

- **2026-12-26, a more even route, in Lean** (M2, D6 done). `transpose` needed two cards per pile besides p blocks of q. Now the pile's own block, which stays where it is, gives two of its cards to the top and the
  bottom (`across`, `above`), so p q <= N / p is enough, and full hands are dealt evenly. `hand_of_fifty`: **57** up to 250 cards (was 71), **117** up to 400 (was 142), **271** up to 500 (was 328, at N=499 now);
  at N=500 **91** (was 245), below the 200 that D6 asked for. Evidence: Lean; numbers from `hands_numbers.py`. Next: D7, E2.

- **2026-12-26, every deck of 51 to 500 cards with a hand of 50, in Lean** (M2, D6 in part). `hand_of_fifty` went up to 250 cards. New in `Rated` (`EvenRate.lean`): few cards by the recursion of `clean_shrinks` itself
  (`leaves`), which is far smaller for two cards; mid-size statistics by the trace on part of the deck, bounded by one value of its generating function (`PartTrace`) and checked only at the ends of a range
  (`Covered`, `ends_le`); nearly all cards by the block table, one for all decks (`dims`, `Grows.mono`). A deck takes the kernel at most about half a second. Largest factors: 94 up to 100 cards (two hands), **71** up to 250 (was 141),
  **142** up to 400, **328** up to 500 (at N=420). 251 to 299 cards, where the old check failed or was useless, have at most 86. D6 asked for less than 200 at N=500: this gives 245, so it stays open. Evidence: Lean;
  the numbers from `hands_numbers.py`, checked by the kernel (`tests/test_hands_numbers.py` keeps both in step). Next: D6, E2.

- **2026-12-26, the headline plans at all prices, in Lean** (M2). `Reaches.within` (`AllPrices.lean`) turns the counts of any plan and a least number of cuts into a factor that holds at every constant price at which a carried
  packet costs at most a cut and a stack, zero prices included. `two_hands_factor` and `hands_factor` now go through it. `HeadlineFactors.lean` applies it to the plans of the catalogue:

  | N (hand 50) | 1/100 | 1/1000 |
  |---|---|---|
  | 52 | 5.5 | 6.7 |
  | 99, 100 | 7.5 | 10 |
  | 200 | 7.5 | 10.6 |
  | 500 | 13 | 17 |
  | 1000 | 12 | 16 |

  Riffles are compared by the number of orders only, so at given prices X is smaller (table of M1). N=503 has a time at its own prices but no counts in Lean, so it is missing. Evidence: Lean. Next: D6, E2.

- **2026-12-26, three and more hands at real sizes, in Lean** (M2, D5). `Rated.powers_le` gives the rate of p piles with an even table, all constants kept: few cards by `clean_shrinks` (each statistic of k cards keeps
  at most ((g + k - 1) / (m - k + 1))^ceil(k/2)) and at most p^k of them (`few_rank`), many cards by sharing the trace of all eigenvalues among copies. Its hypotheses are a check on numbers that takes the kernel
  under a second. `hands_factor` turns it into one script against all legal ones, with cuts counted by entropy. `hand_of_fifty`: N = 51 to 250, hand 50, eps from 1/1024 to 1/128, every constant price with a carried
  packet at most a cut and a stack: factor **94** up to 200 cards, **141** above; at N=200, 250 and 300 it is **34, 54 and 70**. The old general theorem needed astronomically large decks here. `transpose_reaches`
  takes any number of routes now. Evidence: Lean; numbers from `hands_numbers.py`, checked by the kernel. Specific plans stay far tighter (5.4x to 6.1x at N=200). Next: D6, E2.

- **2026-12-26, two hands from 16 cards on, in Lean** (M2, D2). `halves_powers` holds for N >= 16 instead of 64, and the number of exchanges in `two_hands_factor` now falls with N. N=52 with a hand of 50: **71** at 1/128 and
  **92** at 1/1024 (`every_deck`: 3e6). N=100 stays at 28 and 37; 1000 cards in two hands: 13 and 19. From 52 to 1000 cards never above 94 at 1/1024; for smaller decks up to 261
  (`tests/test_two_hands_factor.py`). Evidence: Lean, the ranges by Python from the formula. Next: D5, E2.

- **2026-12-26, a factor of real size for every deck in two hands, in Lean** (M2, D2). `two_hands_factor`: for every N >= 64, every hand with cap < N <= 2 cap, every eps with
  1/N + eps < 1 and all constant prices at which a carried packet costs at most a cut and a stack, one script is within `twoFactor N cap k` of the fastest. At N=100: **28** at 1/128 and **37**
  at 1/1024, where `every_deck` has 4e7. Over all such decks up to 1000 cards at most 83 at 1/1024 (`tests/test_two_hands_factor.py`). All pieces were there (`halves_mixes`, `few_left`, `passes_general`): new is that the
  number of exchanges, (2 k + 4) / 5 + 2, depends on eps alone. Also: task A5 is worth less than its row said, since four-card patterns weigh more than three-card ones at 1/1000. Evidence: Lean. Next: D5, E2.

- **2026-12-26, proved rounding everywhere** (M1, A6). The last certificates that only padded their doubles now have an error bound: N=52 (`Resting.rounding`; the old pad of 1e-9 was
  smaller than the proof gives, now about 1e-8), pair norms (`PAIR_ROUNDING` 1e-11 -> 3e-11, same reason), logarithms and split routes (`plancherel.py`, with a check that rules out harm from underflow).
  No plan and no time changes. Evidence: paper. Next: A5, E2.

- **2026-12-26, correction and repair: rounding at N=99 and 100** (M1). The two entries below put 190/253 s and then 169/235 s into the table, and called M1 met at 1/100, on floating point without an error bound.
  By the rules of the goal that was a lead, not a result. Now every number in `two_full_piles.py` is an upper bound (note, section Rounding) and the plans of 49 and 68 passes stand: TV at most 9.75e-3 and 7.61e-4.
  Other rows rested on padded doubles without a proof (repaired in A6, above). Next: A6, A5, E2.

- **2026-12-26, end phases at N=99 and 100** (M1, A4). U: 190 -> **169** s at 1/100 and 253 -> **235** s at 1/1000. X is 2.9 and 4.0; 1/100 meets the M1 target of 3.
  The end phases only enter through averages over the half piles, which divides their size by the dimension on each half. The trace on the whole deck is now a sum over the irreducibles of S_25 and
  near its ideal value. Evidence: paper proof + Python, no review; traces against explicit matrices, nine small plans against the law of all orders (`two_full_piles.py --check`).
  Lean's own plans are unchanged. Next: A5, E2.

- **2026-12-26, end phases by slices alone: a failure** (A4, no bound moved). Averaging the first and last phase over the slices without keeping the degree inside the pile gives a valid bound that is
  30 times worse at J = 4. The note has the reason and the recipe for the product of both. Evidence: floating point; five small plans against the law of all orders. Next: A4 (product), E2.

- **2026-12-26, N=99 and 100 by degree** (M1, A3). U: N=99 214 -> **190** s at 1/100 and 289 -> **253** s at 1/1000; N=100 202 -> **190** and 271 -> **253**. X is 3.2 and 4.3.
  Most passes belong in the middle phases: 8,12,8 and 8,10,11,8 per pile. Degrees 1 and 2 are exact, 3 to 22 come from traces with random frozen cards, all higher
  ones together from the trace on the whole deck over the least dimension. Evidence: paper proof + Python in floating point, no review;
  nine small plans against the law of all orders (`two_full_piles.py --check`). Lean's own plans are unchanged. Next: A4, E2.

- **2026-12-26, norms of riffles on every degree** (A3, no bound moved). A statistic of k cards is damped at least like 2^(-r ceil(k/2)): the term of order 2^(-rj)
  of the riffle law is a polynomial of degree j in the number of descents, so it sees at most 2j cards. Any pile size. Evidence: paper proof, exact check on 5 and 7 cards
  (`tests/test_degree_norms.py`). With it the plans 8,12,8 and 8,11,11,8 for two piles of 50 pass for statistics of up to 15 cards (floating point). Next: A3, all sizes.

- **2026-12-26, F4 closed and a lead for 100 cards reopened** (no bound moved). F4: removing every term with two errors saves at most 5% of the passes, so the norm
  of `riffle_fifty` is not worth formalizing there. A3: weights of either sign on random frozen cards make the bound by degree usable for the middle degrees. With most
  passes in the middle phase, 8,12,8 gives 6.4e-3 with 56 passes (planner: 60), for statistics of up to 8 cards; the rest is open. Evidence: floating point (now `two_full_piles.py`). Next: A3, E2.

- **2026-12-26, three routes for 503 cards** (M3, F7). Lean U 6497.34 -> **5658.20** s at 1/100 (three routes instead of four) and 7773.44 -> **7321.94** s at 1/1000.
  A statistic of one or two cards shrinks by its largest eigenvalue, but the bound used the sum of all of them. `draw_le` (`FewCards.lean`) now adds up the
  uneven part of a pile's row instead of taking p times its worst entry, and gives one recursion step for each card (`clean_shrinks`). Squared eigenvalues:
  one card 7.534e-3 -> 2.525e-3, two cards 1.124e-3 -> 7.042e-4. The distance after three routes falls from 1.002e-2 to 5.036e-3; the true value is about
  2.2e-3 by floating point (statistics of one and two cards in full, the rest as bounded), which would save about 150 s more. The old power form `clean_eigen`
  is now a corollary. Any deck can use this through `Shrinks` (`PilePlans.lean`); at N=200 and 500 the trace is already better. Evidence: Lean. Next: F4, E2.

- **2026-12-26, a sharper sum over statistics: Lean U falls at N=200, 500 and 503** (M3). With carries at price 1, at 1/100 ; 1/1000: N=200 813 -> **741** ;
  1073 -> **972** (three routes instead of four). N=500 3117 -> **2949** ; 4094 -> **3908**. N=503 6614.34 -> **6497.34** ; 8451.08 -> **7773.44** (four routes
  instead of five). The distance of the ideal chain is a sum over statistics of k cards. The old sum used the trace on all statistics of k cards, most of
  which are really about fewer cards; the new one uses only the clean ones (`CleanTraceLe`, `Fair.trace_low`), whose trace is no larger than the
  bound for one eigenvalue. After two routes it now gives 0.04 at N=200 and 0.11 at N=500 (it was above 1), so errors two routes from an end are damped.
  One structure `Rates` now serves one route and two in turn. Evidence: Lean. Tried: cheap routes in turn at N=500 do not pay (F7).
  Next: F7, F4, E2.

- **2026-12-26, cheap routes for 1000 cards, in Lean** (M3, F6). U with carries at price 1: 21067 -> **8212** s at 1/100 and 22813 -> **10987** s at 1/1000 for
  proved plans (the default planner still has 6760 and 7441 s, paper proof + Python). One route deals inside four groups of five neighbouring piles (80 cuts), the
  next one across the groups (60 cuts); the old route took 380. Two routes in turn are not symmetric, so the old eigenvalue argument did not apply. Now: an
  operator that treats all cards alike has a symmetric one of the same size at every statistic (`exists_root`, `Levels.lean`), powers are bounded degree by
  degree (`squares_pow_le`), and the trace of the pair is a coefficient of a polynomial that factors over the groups (`pair_trace`, `side_le_coeff`,
  `BlockSum.lean`), because the first and the last pile of a card determine the one in between. `Rates.mixes_pair` states this for any two such tables.
  The slices are longer too, so the error behind a route is a quarter of the old one: 14 riffles a pile and phase instead of 16.
  Distance of the ideal chain: 1.8e-3 after six routes, 4.8e-5 after eight. Evidence: Lean; numbers from `pair_numbers.py`. Next: F7, F4, E2.

- **2026-12-25, why the Lean plan for 1000 cards is 3 times slower** (M3, no bound moved). Seven routes are forced by statistics of about 950 cards: the trace
  is 10^204 and the dimensions in Lean (`BlockTable.lean`) give 10^-38 per route there, about one bit per card where the truth is about four. With true
  dimensions 5 or 6 routes would do; then statistics of one and two cards decide (TV about 6e-3 after five routes). That saves about 15 to 25%, not a factor
  of 3. A finer sum over degrees alone gains nothing. The rest is the price of a full route: F6. Evidence: floating point, `true_dimensions.py`. Next: F6, E2.

- **2026-12-25, the planner prints plans that Lean has proved** (M3). `catalogue` (`Catalogue.lean`) lists the plans for N = 52, 99, 100, 200, 500,
  503 and 1000 at 1/100 and 1/1000, each with what every plan needs, free of prices; `catalogue_good` is about the whole list. Lean writes the list to
  `catalogue.tsv`; `plan(..., proved=True)` and `--proved` price it for any profile, and the default planner now takes a plan from it when it is the
  fastest. Lower bounds in Lean are at constant prices, and for 503 cards at `size_dependent_example`. The old 34- and 47-pass plans for 52 cards are
  removed. Evidence: Lean; the times equal those of the Lean theorems, and the scripts are replayed on slots (`tests/test_proved_plans.py`).
  Without `--proved` the planner still prints faster plans that are not in Lean. Next: F4, E2.

- **2026-12-25, imperfect riffles for every deck, both directions, in Lean** (M4). `every_riffle` (`EveryRiffle.lean`): let every riffle follow one
  law Q that is at least theta times the ideal riffle. Then there is a plan and an explicit factor (`factorBy`) against every legal script riffled by Q,
  for N >= 2, cap >= 2, eps < 1 - 1/N and all constant prices. theta = 1 - delta if riffles fail, (2 min(rho, 1 - rho))^cards if they are clumpy, the product
  for both. Why (`AnyRiffle.lean`): if R ideal passes come within 1/4, each block of R passes shrinks the spread of any statistic by
  1 - theta^R / 2 (`turns_near`). One hand is only riffled; a larger deck is swept two cards at a time, where theta is largest. `EveryDeck.lean` now runs
  under any law, and the ideal case is an instance. **No useful number for clumpy riffles comes out of this**: the factor is astronomical.
  Evidence: Lean; theta and the rate also checked exactly on up to 6 cards (`tests/test_any_riffle.py`). Next: F3, F4, E2.

- **2026-12-25, every deck, every hand, every threshold, in Lean** (M2, D4). `every_deck` (`EveryDeckFactor.lean`): for N >= 2, cap >= 2,
  eps < 1 - 1/N there is one script within eps of uniform that takes at most `factor N cap k` times as long as any legal script that is, for all
  constant prices at once, zero included. No size condition and no condition that cuts are dear. Plan: a row of piles of half a hand; stack two
  neighbours, riffle, cut back, and sweep along the row; no carries (`EveryDeck.lean`). Why it works (`Sweep.lean`): every order is a product of
  m(m+1)/2 moves inside windows, and such a move changes a statistic by no more than the sweep loses of it, so its mean square shrinks by
  1 - 1/(m^3 (m+1)^2). Minimum: (N-1)/cap cuts and log2(N!)/cap passes, about. **The factor is far too large to be of use** (3e6 at N=52), and the
  plan is not one to play; no headline number moves. Evidence: Lean; the rate also checked exactly on five small decks
  (`tests/test_every_deck.py`). Next: F3, F4, E2.

- **2026-12-25, 52 cards in 24 and 29 passes, in Lean** (F2). U in Lean falls from 114 to 84 s at 1/100 and from 157 to 103 s at 1/1000, carries
  free (86 and 106 s at c = 1; the planner has 83 and 103). Passes 6, 11, 7 and 6, 8, 8, 7. `runs_near` is fed by the law of one place and of the two
  places at rest. These are carried through every pass as digits of one large number (`cardStep`, `pairStep` in `RestLaw.lean`), rounded down to
  2^-50, with the total error proved (`Good.pass`); the law of one riffle on two places is a product over coins (`two_row`). All but the numbers is for
  any pile size. Numbers: `dev/human_shuffle_planner/by_degree_numbers.py`. Building the four `FiftyTwoLaw*` files takes about 5 minutes and up to
  16 GB, so they are chained to run one at a time. Evidence: Lean, both directions. Next: F3, F4.

- **2026-12-25, the distance by degree for a pile and two resting cards, in Lean** (F2). `runs_near` (`ByDegree.lean`), for any pile size, any
  phase densities and any move between phases: half of sqrt(S + X^2) bounds the TV, S from the law of the place that one place draws from, X from
  a recursion over phases (`flatBound`). It needs no irreducibles: a statistic is split into functions of one card and a flat rest
  (`split_one`), a perfect phase turns the flat rest into a function of the two resting cards (`rest_pair`), and errors shrink it (`push_sq_le`).
  Simpler than the paper certificate and nearly as good: in floating point it allows 24 passes (6, 10, 8) at 1/100 and 30 (6, 9, 8, 7) at 1/1000
  for N=52, against 34 and 47 in Lean now and 23 and 28 in the planner. Evidence: Lean for the theorem; the plans are floating point only.
  No headline number moves. Next: the law of one place and of the two resting places in kernel arithmetic, then the plans.

- **2026-12-25, the operator norm of a shuffle, in Lean without representation theory** (towards F2). `push_sq_le` (`ShuffleNorm.lean`): a
  shuffle leaves at most a share nu of the mean square of a statistic, with nu the largest of the one-card kernel's squares, the same with
  signs, and chi^2 / D. `dim_big` (`BigSpaces.lean`) gives D: a space closed under renaming has, or its product with the sign has, a
  statistic that does not tell 8 of 50 cards apart (50 > 7 * 7), and those cards give many copies. In exact Python D = 1175 for 50 cards,
  the value the planner takes from Rasala, and nu^2 is 1.5e-4 at 8 passes against the planner's 1.3e-4, equal within 5% from 9 passes on; at
  45 to 49 cards D is 429, about 2.4 times too small. This was the step that both the N=52 certificate and the two-sided one lacked in
  Lean. Evidence: Lean for the two theorems, exact Python for these numbers. No headline number moves.
- **2026-12-25, the same for riffles, with numbers** (towards F2). `riffle_norm` (`RiffleNorm.lean`): its conditions are only numbers, since
  signs of riffled orders cancel up to 2^(-r (s-2)/2) (`sign_sum_le`) and the one-card kernel is a matrix power. `riffle_fifty`
  (`FiftyNorm.lean`, 64 s to build): 6 to 12 riffles of 50 cards leave at most 8.5e-3, 7.6e-4, 1.5e-4, 3.5e-5, 8.7e-6, 2.2e-6, 5.4e-7 of the
  mean square. Only r = 6 is far from the planner (2.1e-3, which needs the norms of degree 2). Evidence: Lean. No headline number moves.
  Next, for N=52: split the distance into statistics of one card, of two, and more (`settle_clean` removes the perfect phases from the last), and
  check the one-card product and the two-card vectors in the kernel. With these constants the certificate allows
  24 passes (6, 11, 7) = 86 s at 1/100 and 29 passes (6, 9, 8, 6) = 106 s at 1/1000, where Lean has 114 s and 157 s now (floating point only).

- **2026-12-25, the planner prints all that M5 asks for.** New: steps in plain words, the time by kind of handling, X, and what backs each
  bound. This table named a CLI that did not exist, and plans with split routes (N=500 at 1/1000, N=1000) called themselves exact Python
  although their two-step trace is in padded doubles; both are corrected. Evidence: tests. No number moves. Next: F2, E2.

- **2026-12-25, the first half of the certificate by degree, in Lean** (task F1). `settled_eq`, `settled_orth`, `settle_clean` in
  `Settled.lean`: item 2 of the [resting cards note](proof-strategies/2026-12-25-resting-cards.md) without representation theory. Such a
  statistic splits by which cards rest, and each part sees b cards. Evidence: Lean. No number moves. Not covered: that degree 2 has rank
  one, and the norm nu of item 4, which still rests on dimensions of irreducibles. Next: F2.

- **2026-12-25, a factor X that does not grow with the number of hands, in Lean** (tasks D and D3). For large enough decks that need p
  hands, eps = 2^-k and constant prices, a plan is within any X > (9/2) p / ((p - 1)(1 - 3 eps / 2)) of the fastest script, and within any
  X > (3/2) / (1 - 3 eps / 2) for one hand (`Factor.lean`). Three ideas: a round shrinks statistics of k cards by q^(-ceil(k/2)), so two routes replace
  p^2 + 2 (`clean_eigen`, `even_fourth`); a pile of n needs (3/2) log2 n riffles, not 2 log2 n, since descents of places that are
  not neighbours are uncorrelated (`rifflePassTV_le_cube`); and an event of mass eps holds only its share of the surviving pairs, so the lower bound loses
  (3/2) eps L, not eps L^2 / 2 (`gaps_ge_share`). **Correction**: the old lower bound was void for large N at fixed eps, so the
  old claims of a factor of about two and six "as N grows with eps fixed" did not follow. Evidence: Lean, full gate.
  [Note](proof-strategies/2026-12-25-two-routes-and-shares.md). No headline number moves. Next: F2.

- **2026-12-25, tasks A2, E1 and C1.** *A2:* the two irreducibles of degree 2 of a 50-card pile get their own norms, computed by `pair_norms.c` and checked against
  characters on five cards. U at N=52, 1/100 ; 1/1000: 86 -> 83 ; 106 -> 103 (X = 2.8 and 3.4). No other row moves. *C1:* plans for clumpy riffles by the exact law, for one
  pile of at most 7 cards; the L of such decks now also knows the exact time of plain riffling. *E1:* `small_deck_gaps.py`, all scripts at the reference prices, prices of carrying included:

  | N | cap | TV | L | true optimum | best script |
  |---|---|---|---|---|---|
  | 4 | 3 | 1/10 | 18 | 31 | 3 cuts, 6 passes, 1 carry |
  | 4 | 3 | 1/100 | 18 | 45 | 4 cuts, 9 passes, 2 carries |
  | 5 | 4 | 1/10 | 18 | 31 | 3 cuts, 6 passes, 1 carry |
  | 5 | 4 | 1/20 | 18 | 35 | 4 cuts, 6 passes, 1 carry |
  | 6 | 4 | 1/4 | 13 | 31 | 3 cuts, 6 passes, 1 carry |
  | 6 | 5 | 1/10 | 18 | 31 | 3 cuts, 6 passes, 1 carry |

  L has 3 cuts and 2 passes at 18 s. So it is loose by about a factor of two there, mostly in the passes. Next: E2.
- **2026-12-25, a limit for task E2: passes alone cannot carry a much larger L.** `free_rearrangements.py`: one hand, any fixed rearrangement free between passes. The least TV found
  (beam search, floating point) falls by a factor of about 7 a pass, where plain riffling gives 2. For 6 cards 1/1000 takes 5 passes instead of 11, for 5 cards also 5. In first
  order the reason is simple: one card's error after r passes is 2^-r times (place - middle), and moving a fraction t of the deck from one end to the other
  multiplies its overlap with the next error by 1 - 6 t (1 - t), which is 0 at t = 0.21. So a bound that lets every riffle remove its best, with
  rearrangements free, stays near what we have. A larger L has to charge the cuts between the passes. The same effect could shorten plans, but a cut, a stack and a carry
  cost as much as 1.7 passes of one pile, and the certificates we have do not see the gain in degree 3 and up. Next: F1, D.
- **2026-12-25, [review](reviews/2026-12-25-progress-review.md) of the four entries below.** No interval moves. The degree-2 link called missing is Young's rule, checked on
  five cards; with it 23 and 28 passes certify at N=52 (numpy, not in the planner yet). Two statements about clumpy riffles corrected. Tasks B, C, E, F split. Next: task A2.
- **2026-12-25, task C: the exact law of clumpy riffles is computed; the U bound is blocked.** Exact
  Fractions, n = 5, 6, 7, stay in {1/3, 1/2, 3/5, 7/10, 9/10}: the per-pass decay rate is *not*
  `1/stay` (GSR's 2 = `1/stay` is special), `TV(m)/stay^m` grows for every stay != 1/2, so the
  candidate bound `TV <= C(N) * stay^m` is false; the rate is nearly n-independent and at
  stay = 9/10 TV never reaches 1/100 in 40 passes. The GSR birthday bound needs a pointwise mass
  lower bound from a descent closed form, which a Markov word law does not have; pair survival
  (`stay^m`) does not imply a TV bound (the union bound it would give is already violated by the
  data); and comparison to GSR fails because the one-pass laws are ~1 apart. No Lean U-side clumpy
  theorem exists. A bound needs a proven spectral gap or strong uniform time for a Markov-word
  riffle walk on `S_N`. Evidence: exact rationals, `/tmp/clumpy-tv.py`; note
  [clumpy upper](proof-strategies/2026-12-25-clumpy-upper.md). Next: task D.

- **2026-12-25, task D examined; both improvement paths are open research leads; no theorem moves.** `many_hands_between`
  proves `p (p² + 3) (2 L + k + p + 4)` riffles, a factor of about 2 (p² + 3) over the pass lower bound. (1) **Better factor**:
  the count is `p (R + 2) b` with `R = p² + 1` routes and `b = 2 L + k + p + 4` riffles per pile; `R` is forced by the trace
  hypothesis `hd` at the current `q`, and `b` by the per-pile birthday bound, so neither drops without a structural change to
  the route or a tighter per-pile bound. (2) **For all N**: the deck-size floor `enough p k` carries `spread p ^ (p² + 1)`,
  and `spread p = (4p) ^ (p²) (p² + 2)!`; the `p²` trace exponent in `total_le` is a p-rows-times-p-columns product
  (`∏_i (4 p q) ^ p`), loose by about `(p q) ^ p` per row but not by the note's target `(p − 1)² / 2`, which is an
  eigenvalue-level statement about the true trace, not a row-product tightening. The trace-exponent lead is already recorded
  in the 2026-12-24 log. Task E (larger L) is likewise open: the S-statistic route needs a limit on how far a stack can push
  S down, and none is proved (see "L, mixing" above). Next: task F, the first remaining task with a concrete (if large)
  path — one planner plan into Lean.

- **2026-12-25, task F scoped: the planner's two-sided certificate is a larger object than the Lean upper-bound machinery.** The N=52
  resting-cards plan is already in Lean (`UpperBound.lean`, since replaced by `FiftyTwo.lean`: `fifty_two_hundredth : Between 52 (1/100) 30 114 2`, and 157 at 1/1000),
  built from `Covers`/`rifflePassTV`/`slicedTV`/`secondOrder`/`planTV` with exact `decide +kernel` chain bounds (`far52`). But the
  planner's U=86/106 comes from the two-sided residual certificate in `two_sided.py` — `operator_error`, `phase_errors`,
  `cancellations`, junction/descent/dealt variance terms — which is *not* the Lean `Covers`/`planTV` system. So task F is a
  from-scratch formalization of that residual machinery, and closing the rigorous 114 to the planner's 86 needs tighter
  ideal-chain TV bounds (spectral). Both are research, not a quick win. Evidence: reading `UpperBound.lean`, `RestingPile.lean`,
  `two_sided.py`. No interval moves. Next: task F (largest remaining lever on X at N=52), then E.

- **2026-12-25, two blockers written down; no interval moves.** (1) **Task B.** The planner's 59 s at N=99 and 100 counts five cuts; Lean's
  `four_cuts_by` only shows that three cuts leave TV >= 1/n (Stage_4 colours by the first cut), so it gives 55 s, and 51 s at N=100 for
  eps = 1/N where its hypothesis eps < 1/N fails. The exclusion of four cuts is known only from `few_cuts.{cpp,py}`: 89.9 billion four-cut
  scripts at N=99 and 95.4 billion at N=100, exact rationals, 12.8M and 6.3M surviving scripts, TV >= 2/99 and 1/50 — and the few-cuts note
  itself calls it "a computer proof outside Lean, not independently reviewed". No structural argument is known: the entropy count stops at
  three cuts, the surviving-pairs tariff with four cuts gives Lean's 55 s, and the paper's four-cut casework misses scripts that riffle a
  pile between the second and third cut. Formalizing the search would need block-abstraction soundness, a 12.8M-script case analysis,
  linear-form ranges and hypergeometric tails in Lean. (2) **The "one more pass" refinement of task A** (23 and 28 passes, 83 s and 103 s)
  needs nu on degree 2 to bound the regular representation's degree-2 sectors; the pair-kernel norm 4.6551e-2 is computable in pure Python
  (the even kernel is stochastic, so |centred even^r|^2_HS = |even^r|^2_HS - 1), but nothing links it to those sectors — see the end of the
  [resting cards](proof-strategies/2026-12-25-resting-cards.md) note. Both stay leads, not bounds. Next: task C.

- **2026-12-25, 52 cards with fewer riffles (task A).** `resting.py`: a certificate by degree for one full pile and one or two resting cards. Perfect mixing leaves nothing in
  degree 3 and up and one vector in each part of degree 2, so the phases only have to be good together. U at N=52, 1/100 ; 1/1000: 104 -> 86 ; 139 -> 106.
  With riffles failing 1 in 20: 113 -> 89 ; 148 -> 112. Other rows unchanged. Paper proof + padded doubles; full law enumerated on seven small plans. X is now 2.9 and 3.5: for X <= 2
  at 1/1000 L must rise too (task E). Next: tasks B and E.
- **2026-12-25, the goal was rewritten (operator direction).** From gap 0 at every size to a proven factor X, with milestones M1 to M5 and a task list
  above. No interval moves. New lead for N=52: 23 passes instead of 30 at 1/100 and 28 instead of 40 at 1/1000, floating point only (`resting_cards_l2.py`). Tried and
  failed: the path-by-path bound for two piles of 50, see the end of that note. Next: task A.
- **2026-12-25, where the riffles go: a measurement, no new bound.** `few_card_distance.py` splits the L2 distance of a two-pile plan by degree
  and computes degrees 1 and 2 (floating point; on 3 cards the shares add up to the exact total, on 4 only the sign is left). See next step 1.
  No interval moves. Next: the certificate for degrees 3 and up sketched in the note, first for N=100.
- **2026-12-24, errors of different piles add in squares, in Lean.** `Squares.lean`: if the law of pile v has mean square deviation x_v
  from uniform (relative to uniform), a phase is within 1/2 sqrt(prod (1 + x_v) - 1) of making all piles uniform, where the plan theorems
  so far added the errors up. For any number and sizes of piles and any laws; the proof goes pile by pile with the law of total variance, so no
  product space is needed. Behind an ideal phase and a route it holds for the laws averaged over the slices. This is section 3 of the 12-24
  note. Root mean squares of a pile are exact sums over descents, checked by the kernel; `mixed` avoids the root. `plan_near` now asks only about the phases
  a plan uses. Lean U, carries free (1/100 ; 1/1000): N=200 816 -> 780 ; 1077 -> 1029. N=500 3030 -> 2850 ; 3963 -> 3738. N=1000 19407 -> 18414 ;
  21174 -> 20160. N=503 7099.14 -> 6614.34 ; 9047.58 -> 8451.08. Two piles keep the sum (one pass to gain at 1/100, two at 1/1000).
  The headline table does not change: U there is the planner's. Evidence: full build and gate, standard axioms only. Next, in the order of what they save at
  N=500: fewer or cheaper routes for the Lean plans (split pairs), the second order averaged over the slices, the L2 operator bound.
- **2026-12-24, all sets of errors at once in Lean.** `Damping.lean` split a plan once into early and late phases, and let each error
  count once more in full. `plan_near` now follows from one recursion (`drift`): an error counts for its size, times what the ideal rounds
  before it leave, times how far the rest of the plan, its own errors included, can still tell decks apart (`sight`). That is the sum over all
  sets of errors of section 1 of the 12-24 note. The split is gone from every plan theorem. Lean U, carries free:
  N=52 117 -> 114 and 172 -> 157; N=99, 100 at 1/1000 349 -> 334; N=200 at 1/1000 1110 -> 1077; N=500 3033 -> 3030 and 4026 -> 3963; N=1000
  at 1/100 19416 -> 19407; N=503 7171.64 -> 7099.14 and 9481.98 -> 9047.58. The headline table does not change (U there is the planner's).
  Evidence: full build and gate.
- **2026-12-24, the plan proofs were refereed; one bug in the final check fixed.** Two AI referees re-derived the notes behind U (ideal chain;
  finite riffles) without knowing how they came about, and attacked the code with their own exact laws: about 1.2 million bounds of ideal chains, 8,150 complete
  protocols on 5 to 9 cards, and 919 planned scripts on 4 to 8 cards. No bound was violated and no lemma in use is false. They did find:
  * **A bug** (`two_sided.py`): the last exact check of a plan took a split pair of routes for one route, so it scored the later phases next to the
    wrong table. The printed TV was too small in six rows (N=500 at 1/1000, N=1000 at both, ideal and with faults), e.g. 8.475e-4
    for 9.962e-4. The search itself used the right tables, and all six plans do reach eps, by exact recomputation. Search and check now share one
    function, and a test recomputes the TV from the returned script. Correctly scored, other split pairs win: U falls from 2989 to 2977 s (N=500,
    1/1000) and 6763 to 6760 s (N=1000, 1/100), and with faults from 7183 to 7177 s and 7927 to 7924 s at N=1000.
  * The 12-22 note gave T_j = sum C(j,k) h_k for all j; it holds for j <= N/2, where the code uses it. Corrected.
  * The margin for rounding was measured, not proved, and missing on one branch. Now 1e-6 on both, a thousand times the old one and over 10^6 times
    the error measured with 60 digits; no row changes. Not interval arithmetic yet.
  * Crashes, not false bounds: tables with negative cells at caps 4 to 6, and unusual pile sizes.
  Not covered: exact laws beyond 9 cards (72 for two piles), and a review by a person. Next: interval arithmetic for the traces, or the split-pair
  certificate in Lean.

- **2026-12-24, the pass count for any riffle, clumps included, in Lean** (`Keeping.lean`). A riffle is a law on words. All that the bound
  uses is the probability rho that a pass keeps two neighbours together (`WordLaw.Keeps`): 1/2 for GSR, (1 + f) / 2 with failures, `stay` for
  clumpy riffles (`keeps_clumpy`), the average for a mixture. If every pass keeps at least rho, each in its own way, and
  rho^-L <= N - 1, every legal script has (gaps riffled) + L cuts >= (N - 1) (L - rho / (1 - rho) (1 + (N - 1) eps))
  (`Script.Plays.gaps_ge_of_keeps`; priced: `time_ge_of_keeps`, `clumpy_time_ge`). With fair coins the model is exactly the ideal one
  (`tvBy_coin`). So clumps stretch the leading term by 1 / log2(1 / rho), just as failures do. `Faulty.lean` is now a corollary
  and lost 270 lines. Planner: `stay` in `bounds.py`, L only, table above. No ideal interval moves.
  Evidence: full gate, standard axioms only, brute force on 5 and 6 cards (`tests/test_clumpy_riffles.py`).
  Next: U for clumpy riffles. The word is not a product law then, so neither descents nor separating pairs give the exact law of
  one pile; and packets cut off centre, where the chance to stay together depends on the pair.

- **2026-12-24, two full hands need four cuts, in Lean** (`Script.Plays.four_cuts_by`, `FourCuts.lean`). For every cap >= 4,
  N >= 2 cap - 1 and eps < 1/N, any prices, and any way of mixing the piles in hand. So riffles that fail need four cuts, too
  (`faulty_four_cuts`), and `bounds.min_cuts` now uses the rule there and from cap = 4 on (before: cap >= 10, perfect riffles).
  Lean L rises from 51 to 55 s at N=99 (both thresholds) and N=100 (1/1000). N=100 at 1/100 stays at 51, as eps = 1/N there.
  L with faults of 1/20 rises from 51 to 55 s at N=99 (1/100), and from 54 to 58 s at N=99 and 100 (1/1000).
  Writing it in Lean showed a gap in the paper proof: it left out riffles between the second and third cut. The rule itself was right (the
  computer search covers those scripts), and the new proof is shorter: colour the cards by the first cut, and see which colouring survives
  ([few cuts](proof-strategies/2026-12-24-few-cuts.md)). The ideal table is unchanged, since it uses five cuts there by computer.
  Evidence: full gate, standard axioms only. Next: clumpy riffles; better constants in `many_hands_between`.

- **2026-12-24, any fixed number of hands, both directions, in Lean** (`many_hands_between`, `ManyHands.lean`). For every p >= 2,
  eps = 2^-k, every large enough N <= p cap and constant prices: p^2 + 2 routes, p (p^2 + 3) (2 L + k + p + 4) riffles with L = floor(log2(N - 1)),
  and (p - 1) (1 + 2 p (p^2 + 2)) cuts and as many stacks, however large the deck. Below it, the pass bound that holds for every script.
  With piles as large as the hand the riffles are a factor of about 2 (p^2 + 3) apart as N grows.
  * Rate (`AnyHands.lean`, `even_eigen`): with q cards from each pile to each other one, every eigenvalue a != 0 of a round has a^2 <= C(p) / q.
    Few cards: likelihood ratios are 1 + O(1/q). More cards: the total trace is at most (4 p q)^(p^2), and copies outnumber it.
    Nearly all cards: a clean statistic leaves at least one full pile free (`many_cards`, now for any piles).
  * Script (`Transpose.lean`): a pile is a card, p blocks and a tail; the route transposes the matrix of blocks by pairwise exchanges of
    four cuts and four stacks. Legal for every p, q and tail, with no table to check.
  * **Not for real decks.** C(p) is crude: at eps = 2^-7 it needs N of about 10^40 for p = 2, 10^188 for p = 3 and 10^620 for p = 4.
    `two_hands_between` stays the better theorem for p = 2 (N >= 4^(k+3)). No interval moves.
  Evidence: full gate, standard axioms only. Next: a smaller C(p) (the true trace exponent is (p - 1)^2 / 2, not p^2); the fourth cut
  in Lean; clumpy riffles.

- **2026-12-24, the cut counts hold for any way of mixing a pile.** `Handled` (`States.lean`) is the law of a script when each pile in hand
  is mixed in any way at all, a different one at each step if you like, as long as it keeps its cards. For all of them: at least
  three cuts if the deck does not fit in one hand and eps < 1/N (`three_cuts_by`), and
  cap S >= N log2(N/cap) + N - cap - (1 + N eps) log2(1 + N eps) stacks (`mixing_by`). So these two are facts about hands and piles, not
  about riffles; clumps, failures or perfect mixing of a pile change nothing. Riffles that fail are one case (`handled_faulty`).
  L with faults of 1/20 rises from 102 to 131 and 108 to 137 at N=200, 294 to 408 and 306 to 421 at N=500, 649 to 933 and 673 to 961
  at N=1000 (1/100 and 1/1000), and at N=100 from 43 to 51 at 1/100. The rule for four cuts uses GSR and is still missing there.
  The ideal table is unchanged. Next: a fixed number of hands in Lean; clumpy riffles.

- **2026-12-24, riffles that fail.** A pass does nothing with probability f, unnoticed, at full price. Its law is the mean of the ideal
  laws over the passes that work (`Script.thin`; f = 0 gives the ideal script back, `faultyTV_zero`). Only one number changes: two
  neighbours outlive a pass with probability q = (1 + f)/2, not 1/2. In Lean, for all N, cap, eps, f and constant prices:
  m riffles of one pile come within N (N - 1)/2 q^m of uniform (`faulty_riffles_tv`); every legal script has
  (cap - 1) passes + L cuts >= (N - 1)(L - (1 + f)/(1 - f) (1 + (N - 1) eps)) if q^-L <= N - 1 (`faulty_gaps_ge`); and both
  together for one hand (`faulty_hand`), where faults stretch the leading term of either bound by 1/(1 - log2(1 + f)).
  Planner: the two-sided certificate with averaged pile laws; the chance of too few working passes is charged apart, as f^r s! is huge.
  Faults of 1/20 cost the plans about 4 to 10%. Evidence: exact enumeration for one pile of 2 and 4, all
  decks of piles 4 + 3 for the phase errors.
  U is a paper proof, no outside review. Replaces `robust.py`, which had no use outside its tests. The ideal table is
  unchanged. Next: the count of cuts with faults; clumpy riffles.

- **2026-12-24, errors before an ideal phase average out too.** If the next phase is ideal, only the pile that each card is dealt to
  matters. With two destination piles the first-order error telescopes to the first and last card (section 2 of the two-sided note).
  This is what the first phase lacked, and it also serves piles of unequal size, where the full cancellation does not apply.
  U at 1/100 and 1/1000: N=52 113 -> 104 and 151 -> 139; N=99 220 -> 214 and 298 -> 289; N=100 214 -> 202 and 280 -> 271; N=200 702 and
  816 -> 813; N=500 2646 -> 2643 and 3016 -> 2989; N=1000 6832 -> 6763 and 7519 -> 7441; N=503 4964.32 -> 4953.32 and
  6361.67 -> 6345.17. Evidence: paper proof and exact rationals; both variances equal enumeration of all orders on small
  slicings, and the bounds hold on all decks of piles 4 + 4, 5 + 2 and 4 + 3. No outside review, not in Lean.
  Next: a fixed number of hands in Lean.

- **2026-12-24, two hands for every N, in Lean** (`two_hands_between`). No longer only N divisible by 4: piles of floor(N/2) and
  ceil(N/2) cards exchange floor(N/4), for every N with 4^(k+3) <= N <= 2 cap, eps = 2^-k. The counts stay 6(2L + k + 3) passes,
  5 cuts, 5 stacks, 3 carries, and the lower side is unchanged. The price is the size condition, which was 8 * 4^k for N = 4q.
  `two_hands_reaches` with any number R + 2 of exchanges now needs 256^(R+1) 9N <= (2d)^4 N^(3(R+1)) and N >= 64. New and general:
  `full_trace` and `one_trace` give the traces of a round on all cards and on one card for any piles and any
  route that undoes itself. With uneven piles one-card statistics survive, with an eigenvalue of at most 4.3/N.
  No interval moves. Evidence: full gate, standard axioms only. Next: a fixed number of hands.

- **2026-12-24, second-order riffle errors average out, U falls by 1 to 5%.** Behind an ideal phase only the contents of the slices matter,
  not the order inside them. The certificate used that for the part of the error of first order in 2^-r; now also for the
  second (`descent_square_variance`, section 2 of the two-sided note). At 1/100 and 1/1000: N=52 113 and 154 -> 151;
  N=99 226 -> 220 and 301 -> 298; N=100 226 -> 214 and 295 -> 280; N=200 723 -> 702 and 828 -> 816; N=500 2727 -> 2646 and
  3170 -> 3016; N=1000 7201 -> 6832 and 7834 -> 7519; N=503 5025.72 -> 4964.32 and 6428.57 -> 6361.67. Evidence: paper proof and
  exact rationals; the variance equals enumeration of all orders on seven small slicings, and the error bound holds on all 8!
  decks for two piles of 4. No outside review, not in Lean. Next: two hands for every N in Lean, or the first phase.

- **2026-12-24, two hands, both directions, in Lean** (`two_hands_between`, `TwoHands.lean`; rate in `Halves.lean`). For
  N = 4q cards in two piles of 2q <= cap, eps = 2^-k and N >= 8 * 4^k, two exchanges of q cards are enough however large N
  is: 6(2L + k + 3) passes, 5 cuts, 5 stacks, 3 carries, L = floor(log2(N-1)). `two_hands_reaches` prices any number of
  exchanges R + 2 for smaller eps: 64^(R+1) N <= (2d)^4 N^(3(R+1)) puts the ideal chain within d. No legal script takes less than
  (N-1)/(cap-1) * (L - 1/2 - eps(L^2+3L+8)/2) passes' time, if a cut and a stack cost at least (L+1)/(cap-1) passes
  (`Script.Plays.time_ge_passes`), so with cap = 2q the pass counts are a factor of about 6 apart as N grows with eps fixed.
  Why it works: the eigenvalues' squares of one round sum to at most sqrt(N), one-card statistics are
  forgotten at once, statistics of more than 2q cards vanish, and every other eigenvalue has at least about C(N,2)/3 copies.
  Loose for small decks (N=100, eps=1/100: about 210 passes against 76 for the certified plan), so no interval moves.
  Not covered: N not divisible by 4, piles of unequal size. Evidence: full gate, standard axioms only.
  Next: a fixed number of hands, or N not divisible by 4.

- **2026-12-24, every deck that fits in one hand, both directions, in Lean** (`one_hand`, `OneHand.lean`). For 3 <= N <= cap,
  eps = 2^-k, L = floor(log2(N-1)) and constant prices at which a cut and a stack cost at least (L+1)/(N-1) passes: 2L + 1 + k
  passes reach eps, and no legal script, with cuts or without, takes less time than L - 1/2 - eps(L^2+3L+8)/2 passes.
  At N=50 and eps = 1/128 that is 18 against 4.3 passes; the ratio tends to 2 as N grows with eps fixed. The upper side is
  the birthday bound TV <= N(N-1)/2^(m+1) after m passes (`riffles_tv`, `Riffles.lean`). Small decks have better
  numbers one by one, so no interval moves. Evidence: full gate, standard axioms only. Next: two hands, any N.

- **2026-12-24, a fastest plan exists, in Lean** (`Exists.lean`). `exists_plan`: for every N, every eps > 0 and every hand
  of at least two cards, two slots are enough to get within eps of uniform. (Riffle the top two cards, move the top card
  to the bottom, repeat.) `exists_fastest`: for any profile whose cuts, stacks and passes all cost at least some delta > 0, any
  fixed table of at least two slots and any starting slot, the least time is attained. So the question in `docs/GOAL.md` has an
  answer for every such deck and profile, and a search over all scripts by length ends: none longer than (time of a known
  plan) / delta can win. That search is hopeless in practice beyond the smallest decks, so no interval moves. With free
  cuts or passes, attainment is not claimed. Evidence: full gate, standard axioms only. Next: a fast plan for every N.

- **2026-12-24, one lower bound for every deck, in Lean** (`AnySize.lean`). For every legal script, n >= 3, 0 < eps with
  1/n + eps < 1, and L = floor(log2(n-1)):
  (cap-1) passes + (L+1) cuts >= (n-1)(L - 1/2 - eps(L^2+3L+8)/2)  (`gaps_ge`, there with gaps for (cap-1) passes), and
  cap cuts >= n log2(n/cap) + n - cap - (1+n eps) log2(1+n eps)  (`cuts_ge_log`).
  `time_ge_any` prices both, for any constant prices at which a cut and a stack cost at least the (L+1)/(cap-1) passes a cut
  can save. At the reference prices and 1/1000 it gives 373 s at N=500 and 873 s at N=1000, where the computed bounds
  give 421 and 961 s, so the headline table does not change. It is weak below 100 cards (14 s at N=52 against 30 s).
  Evidence: full gate, standard axioms only. Next: a plan for every N.

- **2026-12-24, three cuts beyond one hand, in Lean.** `Script.Plays.three_cuts` (`FewCuts.lean`): for every N > cap and
  eps < 1/N, every legal script has at least three cuts, whatever the prices. With at most two, some card never reaches some place
  (`Stage` follows which one). Lean L at N=52 rises from 22 to 30 s at both thresholds, the planner's value, so Lean's own U/L there is
  3.9x and 5.7x at c = 0. The planner's table does not change. Evidence: full gate, standard axioms only. Next: the fourth cut for
  two full hands, which would lift Lean's N=99 and 100.

- **2026-12-24, surviving pairs are in Lean.** `Survive.lean`: the pairs of a pile survive a riffle by independent fair coins
  (`coin_survive`). `Marks.lean`: marks carried along any legal script, and `Script.Plays.survivors`, for every N, cap, eps, number of cuts
  and prices. Lean L rises at 1/100 and 1/1000: N=99, 100 from 45 to 51 s (1/100); N=200 from 119 to 128 and 128 to 134; N=500 from
  396 to 405 and 400 to 421; N=1000 from 937 to 961 (1/1000); N=503 from 609.2 to 624.9 and 612.5 to 649.5. The older potential argument is
  deleted, and `counts_*` state each bound without prices. The planner's table does not change. Evidence: full gate, standard
  axioms only. Next: the cut rules (three cuts beyond one hand) in Lean.

- **2026-12-24, surviving pairs: L rises in 10 of the 12 headline rows from N=52 to 1000, and in both N=503 rows.** Every pass separates
  neighbours by independent fair coins, whatever the plan did before, so the number of pairs that survive r passes is at most
  binomial. That removes the loss of 1 + N eps in the old count of passes. N=500: 396 to 408 and 400 to 421 s; N=503: 609.5 to 627.7 and
  612.8 to 651.0 s; N=99, 100: 59 s. N=1000 at 1/100 stays, as the support bound is as good there, and N=52 at 1/1000 by rounding. It never fell below the old
  bound in about 500 comparisons, and replaces it. Evidence: paper proof
  (`proof-strategies/2026-12-24-surviving-pairs.md`), compared with exact laws of plain riffling (2 to 100 cards) and of random
  plans (4 to 6 cards), full gate.

- **2026-12-24, L for one hand.** A plan without cuts is plain riffling, whose fewest passes are known exactly, so for N <= cap
  only plans with a cut need the general bound. L rises by 1 to 4 s for every such deck, at N=50 from 18 to 19 and 22 s
  (U is 39 and 48 s). No headline row changes. Evidence: paper proof, never above the known optima for 4 to 7
  cards, full gate. Measured, not proved: with one cut and p passes in all (4 to 7 cards, up to 8 to 4 passes, exact laws),
  TV stays above that of p + 1 plain passes. The best use of a cut is one pass, swap the halves, then the other
  passes. So a cut gains something, and may pay when cut + stack is cheaper than a pass. Next: prove that a cut and
  a stack are worth at most one pass, for any number of cuts. That would close N <= 50 at the reference prices.

- **2026-12-24, two full hands need five cuts.** `few_cuts` runs through all 185 billion scripts with four cuts for 99 and 100
  cards and a hand of 50, for any riffling: TV >= 2/N for each. L at N=99 goes from 49 to 53 and 52 to 56 s, at N=100
  from 45 to 53 and 55 to 56 s. At 1/100 the planner's plans use five cuts, the fewest possible. Three cuts
  are excluded from 79 cards up. Evidence: computer proof with exact rationals
  (`proof-strategies/2026-12-24-few-cuts.md`), bound compared with exact laws on 5 and 6 cards, full gate. Not in Lean.
  Next: a lower bound for the number of passes that knows how many cuts there are; riffles are now most of the gap.

- **2026-12-24, lower bounds for one to two hands rise by 2 to 36%.** With eps < 1/N, a deck larger than one hand needs
  three cuts and one of two full hands needs four, else some card cannot reach some place or a block has a fixed
  number of cards in a final pile (`proof-strategies/2026-12-24-few-cuts.md`). L goes from 22 to 27 and 30 s at N=52,
  45 to 49 s and 51 to 52 s at N=99, 51 to 55 s at N=100 (1/1000). N=100 at 1/100 stays at 45 s, as eps = 1/N
  there. Evidence: paper proof, exhaustive search on 3 to 7 cards (sharp: exactly 1/N with two cuts), full gate.
  Not in Lean, where these rows keep the old L. Also learnt: ascents minus descents cannot prove the
  one-hand conjecture, since one rotation cancels it. Next: exclude four cuts at two full hands.

- **2026-12-24, N=5, 6 and 7 closed: gap 0.** `small_decks.c` searches every legal script below the incumbent. Renaming
  the cards changes neither TV nor any future, so laws are searched up to renaming; that cut N=5 at 1/100 from
  97 million nodes to 37 thousand. Reference prices: N=5 is 21 s and 33 s (1/100, 1/1000), **N=6 is 24 s and
  33 s**, N=7 is 24 s at 1/100. In each case plain whole-deck riffling is optimal, and one pass fewer
  leaves about twice the TV (N=6: 0.0156 and 0.0019). L for N=6 rises from 9 to 24 and 33. Evidence: exact integer
  masses; agreement with the Python oracle on six price tables where cuts pay; two hash seeds for N=6;
  full gate. Exclusions are exact up to a 54-bit hash collision. Not in Lean.
  **Conjecture:** at constant prices with a cut plus a stack dearer than a pass, plain riffling is optimal for
  every N that fits in one hand. Reason to expect it: a rearrangement between riffle blocks multiplies the
  leading error by a constant, no better than one pass for a few cuts. A proof would close all N <= 50 at once,
  where the gap is now about 2.2x to 2.5x at 1/100. Next: that proof.

- **2026-12-24, two negative results; no bound moves.** (1) Expanding the error of a middle phase over the piles
  it touches does not work in L2 alone: a route that is ideal except at one pile has norm near 1
  (end of section 3b, `proof-strategies/2026-12-24-two-sided-residual.md`). (2) Sharpening the neighbour bound
  on L is worth little at large N. With cuts charged, even its best conceivable form (final chance 1/n per
  gap, no loss from eps) needs 172 passes at N=1000 against 171 from support, and 80 against 76 at N=500.
  It could matter at 1/100 for small decks: 13 passes against 11 at N=100 (6 s of 45), 29 against 25 at N=200
  (12 s of 119). That needs a bound on the *number* of surviving neighbour pairs, whose positions are
  dependent. (3) The dimension bound behind `operator_error` is now checked by computation for piles of 9 to
  50 cards, so no headline row rests on the citation. Next: the small-deck lower bound of (2), or the split
  pairs in Lean.

- **2026-12-24, riffle errors measured by operator norm.** An error between ideal stretches counts with its
  operator norm on L2, that of a single pile (3/2^r for 50 cards), instead of its L1 norm (section 3b of
  `proof-strategies/2026-12-24-two-sided-residual.md`). 13 of the 14 headline rows from N=52 on
  improve, by 1 to 10%: N=99 at 1/1000 from 334 to 301 s, N=503 from 5254 to 5026 s and from 6913 to
  6429 s, N=1000 from 7405 to 7201 s and from 8272 to 7834 s. L unchanged. Evidence: paper proof, the
  operator on S_3 to S_5, each error term on all 8! decks, full gate. Not in Lean, not
  independently reviewed. An error in the middle still wastes both routes beside it; see the entry above.

- **2026-12-24, riffle errors also cancel across split deals.** The first-order error of a phase is
  antisymmetric under exchanging two pile places. A route either does not see the exchange, and then
  kills the error, or hands it on to the next route (`_kill_depth`, general rule in section 2 of
  `proof-strategies/2026-12-24-two-sided-residual.md`). Across `5e5` it dies after three ideal phases, so
  phases need fewer passes. N=1000: 7687 to 7405 s at 1/100 (7.9x), 8893 to 8272 s at 1/1000
  (8.8x). N=500 at 1/1000: 3326 to 3275 s (8.2x). Others and L unchanged. Evidence: paper proof,
  enumeration of all 8-card decks in both directions, full gate. Not in Lean, not independently
  reviewed. Next: the cross step at N=1000 deals slices of 12 and 13, which blocks the rule for
  the phases beside it; a bound for nearly equal slices would cover them.

- **2026-12-24, sizes between the headline ones.** A sweep over other N found two holes. (1) Decks that fit in
  one hand were cut into piles from N=7 on, because the exact one-pile count was enumerated and stopped
  at N=6. It now uses the closed Bayer-Diaconis sum for every N: N=13 falls from 220 to 30 s at 1/100
  (2.5x), N=30 is 33 s (2.2x) and N=50 is 39 s (2.2x), with exact TV. (2) A remainder of one or two
  cards beside full piles now rests: N=101 falls from 473 to 374 s at 1/100. Headline rows
  unchanged, L unchanged. Evidence: closed sum against the literal law for N=3, 5, 7; brute force on 7! decks;
  full gate. Next: larger remainders still cost a whole extra pile (N=104: 476 s against 226 s at N=100).

- **2026-12-24, a full deal in two cheap steps; N=1000 falls by about a fifth.** Deal inside groups of
  piles, riffle, deal across the groups. On a grid the first and last pile of a card determine the middle
  one, so the trace of the pair has a closed sum, bounded in every degree (`split_trace_upper`,
  `proof-strategies/2026-12-24-split-routes.md`). N=1000: 9475 to 7687 s at 1/100 (8.2x) and 11689 to
  8893 s at 1/1000 (9.5x), three split pairs and no full route. N=500 at 1/1000: 3405 to 3326 s.
  Others unchanged; L unchanged. This answers point (c) of the next entry. Evidence: paper proof, brute force
  over all paths on small grids, exact value at J=N, full gate. A first version underflowed and was
  below the exact T_N; that check is now a test. Not in Lean, not independently reviewed. Next:
  fewer passes per phase, now 72 to 76% of U at N=1000; then the split pairs in Lean.

- **2026-12-24, negative result: two full routes are not enough, and a second swap route does not
  help.** No bound moved, no code changed. (a) All words with two swap routes among the full
  ones, for N=200, 500, 503 and 1000 at both thresholds: none beats the plan in the table.
  (b) Could two full routes plus swaps replace three? Not with this certificate. N=500: the best
  word tried (4F4F) has chain bound 9.2e-3, which leaves no room for riffle errors at 1/100; most of
  its chi^2 is degree 4 (10^-3.9), where `block_h` is exact. N=503: the bound for degrees 3 to 6 is
  loose (chi^2 3.7e-2), but exact values would only bring it level with N=500. N=1000: the bound on
  middle degrees reaches chi^2 10^85 near degree 490, so sharper low degrees do not help. (c) A full route
  split in two (inside blocks of piles, then across blocks) would cost about 700 s and an extra
  phase of riffles, against 1900 s for a full route at N=1000. The certificate counts swap
  routes in degrees 1 and 2 only, so it cannot see the gain. Next: a trace bound for the product of the two
  halves, which is the open question worth most at N=1000.

- **2026-12-24, routes were overpriced twice; every headline U from N=52 on falls.** `route_seconds`
  charged a move for each packet that changes pile. Dealing for one pile after the other empties the
  row, so the last pile finds its packets side by side: (p-1)^2 carries for a full table, not
  p(p-1) (`carries`). It also priced each cut of a pile as a cut of the whole pile, where the
  packets come off one by one from what is left; that only matters for size-dependent prices.
  N=503: 5835.22 to 5254.42 s at 1/100 and 7687.77 to 6913.37 s at 1/1000 (U/L 8.6x and 11.3x). N=500
  at 1/1000: 3437 to 3405 s. N=1000: 11761 to 11689 s. N=52 at 1/100: 121 to 119 s, the Lean plan's time, so the old
  item 4 is done. Same passes, L unchanged. Evidence: `TestRoutePrice` replays routes as single
  cuts and stacks in the interpreter, full gate. Next: the Lean routes stack in another order and
  still carry p(p-1) - 1 packets; the order above would bring M from 89 to 81 per route at N=500.

- **2026-12-24, 503 cards in Lean, both directions; piles of any sizes, prices of any form.** Cap 47,
  size-dependent prices, carries included: the fastest legal script takes 609.2 to 7171.64 s at
  1/100 and 612.5 to 9481.98 s at 1/1000. The planner's U (5835.22 and 7687.77 s at the time, paper proof) is
  lower, so the headline table does not move. `PilePlans.lean` replaces `EvenPiles.lean`: sizes, cap and
  table are parameters, and `Fits.plan` gives the total of any quantity that depends on pile sizes
  only. `Sizes.lean` checks a script under whole-number prices per action (`Action.Weights`); counting
  is the case where all prices are 1. 200, 500 and 1000 cards are instances. Evidence: full
  gate. Next: fewer routes or damping (items 1 and 3).

- **2026-12-24, 1000 cards in Lean, both directions.** At the reference prices, and for every price c >= 0
  of a carry, the fastest legal script takes at least 933 s and at most 19416 + 2653 c at 1/100, and
  937 and 21174 + 2653 c at 1/1000. The planner's U (9532 and 11761 s, paper proof) is lower, so the
  table does not move. New: `dim_ge` peels off the largest free set first and works inside J cards;
  `BlockTable.lean` has the kernel compute the resulting dimensions column by column. One scheme now
  bounds the high degrees for 200, 500 and 1000 cards, and the older ones (`eigen_high`,
  `clean_coloured`) are gone. Checking is faster: `Script.Runs.packed` keeps pile sizes in one number,
  `junctionVar_eq` sums only over places where slices meet. `FiveHundred.lean` takes 80 s,
  `Thousand.lean` 330 s. Evidence: full gate. Correction: the table above said 930 passes for N=500 at
  1/1000; the theorem says 850, and the time was right. Next: N=503 in Lean.
- **2026-12-24, a packet that stays in its pile costs no move.** The planner charged one for it, though
  its own `cut`, `move` and `stack` do that route without. `route_seconds` in `actions.py` is now
  the only place that prices a route. U falls by one move per pile and route: N=500 at 1/1000
  3477 to 3437, N=1000 at 1/1000 11841 to 11761, N=52 at 1/100 123 to 121. Same plans, L unchanged.
  Evidence: headline table regenerated, full gate. Next: N=1000 in Lean (item 3).
- **2026-12-24, carrying a packet has a price, and it is a variable** (operator decision). In the
  Lean model the slots form a row; a cut or stack past another pile costs `Profile.move`. Plans are
  stated by counts (`Reaches cap n eps (R, C, S, M)`), and `Reaches.time` gives the time for all
  constant prices at once. `Between n eps L U M` says: U + c M is enough and L is necessary, for
  every c >= 0. `Script.Plays.needs` and `time_constant_ge` do the same for lower bounds. The Python
  interpreter charges a move for stacking piles that are not neighbours; its exact solver never did
  that for free. `FourPiles.lean` is now an instance of `EvenPiles.lean`. Evidence: full gate. L and
  the table do not move. Next: item 4 above, then N=1000.
- **2026-12-24, 500 cards in Lean, both directions.** The fastest legal script takes 396 to 3033 s at
  1/100 and 400 to 4026 s at 1/1000 (U/L 7.7x and 10.1x; reference prices, piles of at most 50, free
  moves). These are the first Lean plans above 200 cards. The table's own U (2814 and 3477 s, paper proof) is
  lower, so the headline gaps do not move. What was missing: one block of copies gives too few
  dimensions for statistics of nearly all cards. `Blocks.lean` peels off block after block, and the
  dimensions multiply (`copies_space`, `dim_ge`, `Fair.eigen_top`). `EvenPiles.lean` holds all that
  does not depend on numbers, for p piles of 50 and a symmetric table; `Sizes.lean` checks legality
  and time from one route, however many phases there are. Evidence: full gate; both theorems use
  only the standard axioms. Next: N=1000, see "Next steps". (Corrected the same day: this entry's
  commit said the same theorems cover N=1000 with 5 routes. They do not. That estimate
  counted only statistics of up to 300 cards.)
- **2026-12-24, the gate now builds the whole library.** `dev/verify_next_phase.sh` built a fixed list of
  modules without `Shufflemath/HumanTime/`, so earlier gate passes say nothing about those
  proofs; they were only built one by one. It now builds the aggregator `Shufflemath`, which
  passes.

- **2026-12-24, riffle errors cancel behind a route between any number of piles, in Lean; 200
  cards at 816 s and 1110 s.** `ManySlices.lean`: behind an ideal phase and a route, a pile is
  made of slices of uniform order, and the first-order riffle error counts only by its deviation at
  the junctions (`sliced_phase`). `sum_var` gives the variance of any weighted sum of signs of
  pairs in closed form. For slices of 12 and 13 cards the deviation is below 1/4, so 13 passes
  do what 16 did. `FourPiles.hundredth`: 119 to 816 s (was 948); `FourPiles.thousandth`: 128 to
  1110 s (was 1248), moves free. The headline table is unchanged. Next: a sharper `mixes`.

- **2026-12-24, the mixing rate of a four-pile route in Lean; 200 cards at 948 s and 1248 s.**
  `FourPiles.hundredth`: 119 to 948 s; `FourPiles.thousandth`: 128 to 1248 s (moves free; before
  2060 s and 2680 s). `FourPiles.mixes`: the ideal chain is within 2.3e-3 of uniform after 3
  routes and 4.4e-5 after 4, with no representation theory. New: the trace of a round is a sum
  over pile assignments (`Colours.lean`), an ideal phase is an average over a group of
  permutations (`Rounds.lean`), and the sum is a coefficient of a product of polynomials, read off
  one large number (`Words.lean`, `Tables.lean`). The route's stacking order changed so that it
  undoes itself. Removed: `Halving.lean` and `TwoHundred.lean`, the slower nested plans, no longer
  used (last in commit 2358bc9). The planner's 756 s and 876 s are still better and still rest
  on the paper proof, so **no entry of the headline table moved**. Next: cancellation of riffle
  errors behind a route for p slices.

- **2026-12-24, from traces to distance in Lean.** `Modes.lean`: for a symmetric operator that
  treats all cards alike, `Fair.modes_le` and `Fair.far_le` bound the distance from uniform after
  n steps by the traces of its square on the statistics of J cards. No bound moved: the traces
  of the 200-card route are not in Lean yet. Next: those traces.

- **2026-12-24, dimension count in Lean.** `clean_span` (`Clean.lean`): a space of statistics
  closed under renaming cards is spanned by clean ones. `copies_dim` (`Copies.lean`): the copies
  of one clean statistic span about `J.choose k` dimensions, also with some cards fixed. This
  is what the paper proof took from the representations of S_N. A symmetric table then makes
  the rest a sum over eigenspaces; estimate for 200 cards: 2.3e-3 after 3 routes, 4.4e-5 after 4.
  No bound moved. Next: the sum over eigenspaces, then the traces T_J.

- **2026-12-24, a way to prove `Mixes` without representation theory.**
  `proof-strategies/2026-12-24-elementary-mixing.md`: ideal chain of the 200-card route within
  5.1e-4 of uniform after 3 routes (floating point; the certificate in use says 2.3e-4), from
  the near-orthogonality of clean statistics. Its first two steps are in Lean
  (`Shufflemath/HumanTime/Clean.lean`: `clean_corr`, `rank_bound`). The argument is **too weak for
  N=500 and N=1000** at the highest degrees. No bound moved. Next: steps 3 and 5 of the note.

- **2026-12-24, 200 cards in Lean, both directions.** `two_hundred_hundredth`: 119 to 2060 s;
  `two_hundred_thousandth`: 128 to 2680 s (moves free, `Shufflemath/HumanTime/TwoHundred.lean`).
  `halving_shuffles` (`Halving.lean`) says that a way to shuffle both halves gives, with
  exchanges, a way to shuffle the whole, at any depth. The planner's 756 s and 876 s stay the
  U of the headline table and still rest on the paper proof, so **no entry of the table moved**.
  `PackedChain.lean` keeps the law of the exchange chain in one large number, so that an
  exchange is m + 1 products: the check of 200 cards went from 300 s to a few seconds and
  `UpperBound.lean` from 136 s to 17 s. Tried and dropped for N=200: four piles with swaps in
  pairs, bounded by L2 norms of two-pile chains (2316 s), and regrouped pair swaps with
  undamped errors (2162 s); both rough estimates in floating point. Next: `Mixes` for the
  four-pile route.

- **2026-12-24, scripts with any number of piles in Lean.** Cuts and stacks only move
  positions, so a route is run once on the positions, by computation, and then acts on every
  deck by one permutation (`Shufflemath/HumanTime/Layout.lean`). `Deals.tv_le` turns a script
  into a plan for `plan_near`. `FourPiles.lean` has the planner's 200-card plan at 1/100 as
  an instance: legal, 708 s with free moves. **This is not an upper bound yet**: the mixing
  rate `Mixes` of the ideal chain is a hypothesis of `Deals.tv_le` and is not proved. The
  headline table is unchanged. Next: `Mixes` for four piles of 50.

- **2026-12-24, the first-order cancellation behind one ideal round, in Lean.** Such a round
  leaves a pile in slices of uniform order. Neighbours inside a slice are as likely either
  way round, so the first-order riffle error counts only at the junction, by its standard
  deviation (`slices_near`, `slices_var`, `Shufflemath/HumanTime/Slices.lean`; the variance
  comes from one identity on three cards). `plan_near` uses it for every phase after the
  split. Lean U: N=52 126 to 117 and 178 to 172, N=99 290 to 248 and 400 to 349, N=100 293
  to 248 and 400 to 349. Moves are free in the Lean model; at 1 s each those plans take
  6-12 s more. The headline table is unchanged. Next: cancellation behind two rounds.
- **2026-12-24, review of the two-sided residual: no plan affected.** A second separate
  Claude agent found no violated bound on about 400 small plans with exact deck laws.
  Fixed: `cancellations` accepted swap tables with equal cells whose piles have different
  sources, where nothing cancels (no planner layout has one), and reports now round printed
  TV bounds up. Two steps the note used silently are written out. The headline table is
  unchanged. Both reviews are Claude checking Claude; an outside review is still wanted.

- **2026-12-24, review of the ideal chain bound: one error, fixed.** A separate Claude agent,
  asked to break the Plancherel bound, confirmed its derivation and found a wrong use of
  `class_traces`: it assumed the four pairs of row and column class are equally common.
  False for p = 2 mod 4: two piles of 5 after three routes got 0.01212 against a true
  0.0122, and 6 and 10 piles of 45 were not certified. It now takes the real counts, and a
  negative sum of squares raises. The headline table is unchanged. Not re-derived by the
  reviewer: degrees >= 3 at headline sizes. `PAD` (1e-6) is a margin, not a proved error bound.

- **2026-12-24, damping from both sides in Lean.** `plan_near`
  (`Shufflemath/HumanTime/Damping.lean`) is section 1 of the two-sided residual for any
  finite state space: a phase error counts only as far as the ideal rounds after it or
  before it let it. Both script families are instances. Lean U: N=52 141 to 126 and 229 to
  178, N=99 472 to 400, N=100 299 to 293 and 472 to 400. The headline table is unchanged.
  Next: the first-order cancellation (section 2). `plan_near` also applies to more than
  two piles once their ideal chain has a Lean bound.
- **2026-12-24, two-pile plans in Lean.** `twoPiles_tv_le` and `resting_tv_le` bound the
  distance of a whole script, for any deck, split and number of routes, by the exact
  exchange chain plus the exact distance of each block of riffles. Six headline rows now
  have both directions in Lean. A resting pile that is exchanged whole needs no riffles:
  uniform piles absorb its order (`right_absorbed`, `absorbed_right`). This replaced the
  counting proof for 52 cards. The headline table is unchanged. Next: the two-sided
  residual in Lean.

- **2026-12-24, swap routes.** Three full routes and one cheap swap inside groups of piles
  replace four full routes; at N=1000 and 1/100 three routes suffice alone. U: N=1000
  12391 to 9592 and 13441 to 11841, N=500 at 1/1000 3688 to 3477. Evidence:
  [2026-12-24-swap-routes.md](proof-strategies/2026-12-24-swap-routes.md), brute force on
  swap words, class traces and multiplicities in `tests/test_plancherel_routing_bound.py`.
  Paper proof, no independent review. Next: fewer riffles; they are now 57% of U at N=500.
- **2026-12-24, mixing needs cuts.** Spreading the cards over N/M piles takes at least
  (N/M) log2(N/M) + N/M - 1 cuts and as many stacks, up to a small TV term: 43 at N=500
  instead of 9, and 106 at N=1000 instead of 19. L at 1/1000: N=500 285 to 400, N=1000 607
  to 937, N=200 102 to 128. Evidence: `Script.Plays.mixing` in Lean, for every legal
  script; every L with N >= 52 in the table is a theorem in `Headline.lean`; the potential
  followed on 40 random scripts (`tests/test_mixing_cuts.py`). Next: U.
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
