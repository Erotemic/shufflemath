# What is proved, what was known, what goes further

Every theorem named here is checked by Lean. The file is given with each name; `HumanTime/` means `Shufflemath/HumanTime/`.
`tests/test_results_page.py` checks that each name still exists.

**Start with [`Shufflemath/MainResults.lean`](../Shufflemath/MainResults.lean).** It states the claims of the README and of the players' pages with nothing but Mathlib and
[`Shufflemath/Definitions.lean`](../Shufflemath/Definitions.lean). The tables below name the theorems behind it, which speak of scripts on slots (`HumanTime/Script.lean`);
`row_is_script` (`HumanTime/StepsAsScript.lean`) shows that every list of steps is such a script, so the minimums hold for lists of steps too.

**About the word "new".** Section 1 is known mathematics that we formalized. For section 2 we found no earlier statement in the sources listed in
[literature.md](literature.md) or in a few web searches, but that is not proof that there is none, and no expert has reviewed the comparison.
We also found no earlier formalization of riffle shuffles in Lean, Isabelle or Coq; same warning.

## 1. Known mathematics, formalized here

| Result | Lean | Source |
|---|---|---|
| Exact distance from uniform after `t` riffles of `n` cards, computed from descents instead of `n!` orders | `rifflePassTV_eq_tv` (`Shufflemath/RiffleLaw.lean`) | Bayer and Diaconis 1992 |
| `t` riffles are one `2^t`-shuffle | `riffles_eq` (`Shufflemath/RiffleLaw.lean`) | Bayer and Diaconis 1992; Aldous and Diaconis 1986 for the inverse shuffle |
| About `(3/2) log₂ n` riffles are enough for one pile, here with an explicit bound for every `n` | `rifflePassTV_le_cube` (`HumanTime/Descents.lean`) | the rate: Aldous 1983, Bayer and Diaconis 1992 |
| How many cards of the first pile are still in it after swaps between two mixed piles is an urn chain, and that one number decides the distance | `urns_near` (`HumanTime/OneNumber.lean`); the full law and spectrum in `Earlier/BernoulliLaplaceGeneral.lean`, `Earlier/BernoulliLaplaceFiber.lean` | Diaconis and Shahshahani 1987; Nestoridi and White 2019 |
| Descent counts row by row, by putting one more card into an order; so riffles leave a smaller deck at least as close to uniform as a larger one | `eulerianNumber_eq`, `rifflePassTV_mono` (`Shufflemath/Eulerian.lean`) | the recurrence: Euler; the consequence is elementary |
| Several piles and colours: the stationary law of the table of counts | `histogram_stationary_mass` (`Earlier/FiniteDeck/HistogramCounts.lean`) | Diaconis and Simper 2022; Simper 2024 |

The count of words that sort to a given order (Bayer and Diaconis), the sorting itself, the Eulerian numbers and their moments come from the Lean library
[TauCeti](https://github.com/TauCetiProject/TauCeti).  `sum_descents` in `Shufflemath/RiffleLaw.lean` works over any semiring.
`descents_square_eq` in `HumanTime/Descents.lean` gives the exact variance (n + 1)/12 for n ≥ 2.
The kernel can also compute the distance directly.

TauCeti also supplies the decomposition of a representation into Specht dimensions
and the hook-length formula. The application to pile shuffles is in
[`HookBound.lean`](../Shufflemath/HumanTime/HookBound.lean).

Two reusable tools for observations are `Dist.tv_map_le` and `Dist.tv_map_eq_of_ratio` in
`Shufflemath/Observation.lean`. For example `riffles_tv_inverseDescents` shows that the number of adjacent
labels in reverse order alone detects the full TV of a riffled deck. The uniform sampling law
`avg_draw` and its zero-count case `avg_avoid` are in `HumanTime/Sampling.lean`.
`Script.Plays.tv_ge_of_missing` in `HumanTime/FewCuts.lean` turns any set of cards missing a set
of places into a lower bound.

The full table for the earlier work is in the
[attribution crosswalk](related_work/2026-11-28-attribution-and-formalization-crosswalk.md).

## 2. What goes further

The closest work we know is Nestoridi and White, *Shuffling large decks of cards and the Bernoulli-Laplace urn model*: split a deck that is too large to hold into piles, shuffle
each, recombine, repeat. That is also our strategy. They take each pile as perfectly shuffled and study how many rounds are needed, mostly for large decks. We add three things:

- **the riffles inside each pile are counted too**, with their errors, for decks of a given size;
- **time**, with a price for every riffle, cut, stack and carry;
- **a minimum over every allowed procedure**, not only over procedures of one kind.

### Minimums: no allowed shuffle is faster

| Result | Lean |
|---|---|
| A minimum time for every deck, hand and threshold and all constant prices at which a cut is not very cheap compared with a riffle | `Script.Plays.time_ge_any` (`HumanTime/AnySize.lean`) |
| A minimum at constant prices with free carries holds at any prices that are at least as high on legal operations. Only riffle sizes from two cards to the hand limit need checking. | `AtLeast.of_price_floor` (`HumanTime/PriceFloor.lean`) |
| With at most two cuts, either TV exceeds 1/3 or it is at least the probability that a uniform sample the size of the overhang hits the original overhang (at least five cards, deck larger than the hand) | `Script.Plays.two_cut_bound` (`HumanTime/FourCuts.lean`) |
| Two full hands need four cuts, for every threshold up to 1/3 | `Script.Plays.four_cuts` (`HumanTime/FourCuts.lean`) |
| [Spreading cards across hands](planning/proof-strategies/2026-12-27-cut-obstructions.md#how-many-hands-must-reach-each-place) takes at least 2H + D − 3 cuts, where H = ⌈n/m⌉, D = ⌈(1−ε)n/m⌉ ≥ 2 and m is the hand limit. | `Script.Plays.cover_cuts_by` (`HumanTime/PacketCover.lean`) |
| [Five cuts are necessary](planning/proof-strategies/2026-12-27-cut-obstructions.md#what-survives-four-cuts) for 99 or 100 cards with a limit of 50 at TV ≤ 0.381, even with arbitrary mixing in hand. Ideal riffles attain this cut minimum for every target from 1/10 through 0.381. | `Script.Plays.five_cuts_by` (`HumanTime/FiveCuts.lean`), `fewest_cuts` (`Shufflemath/MainResults.lean`) |
| Clumpy riffles: a minimum that grows with the clumps | `Script.Plays.clumpy_time_ge` (`HumanTime/Keeping.lean`) |

The ideas behind them: a riffle of `s` cards uses at most `s` random bits and there are `n!` orders to reach; and to spread cards evenly, a deck must be cut often enough
(an entropy argument).

### Shuffles that work, and how far they can be from the best

| Result | Lean |
|---|---|
| Rotate the entire resting packet after each batch on the large pile. Two ideal batches recover the two-pile chain. Later finite batches pay the smaller two-slice error bound | `overlap_tv_le` (`HumanTime/Overlap.lean`), `overlap_work` (`HumanTime/AnswerOverlap.lean`) |
| A fastest shuffle exists, for a given number of places for piles and if every action takes some time | `exists_fastest` (`HumanTime/Exists.lean`) |
| Every deck, hand of two or more and threshold below `1 - 1/n`: one shuffle, and a factor to the fastest at all constant prices | `every_deck` (`HumanTime/EveryDeckFactor.lean`) |
| The same for riffles that fail, and for clumpy ones | `every_faulty`, `every_clumpy` (`HumanTime/EveryRiffle.lean`) |
| 51 to 1000 cards, hand of 50, thresholds 1/1024 to 1/128: factor at most 94, 53, 92, 150, 218 or 420 depending on the size | `hand_of_fifty` (`HumanTime/HandOfFifty.lean`) |
| At 1000 cards the [grid](big-piles.md#a-grid-for-1000-cards) gives factor 16 on that entire interval. Using the general rate table with a different physical deal gives 131 | `grid_within` and `plan_reaches` with `within` in `HumanTime/ThousandFactors.lean` |
| Any deck of 16 cards or more that fits in two hands but not in one | `two_hands_factor` (`HumanTime/TwoHandsFactor.lean`) |
| Any fixed number `p` of hands, large decks: every factor above about `4.5 p / (p - 1)` | `many_hands_factor` (`HumanTime/Factor.lean`) |

### A routine to remember, and the usual habits

[how-to-shuffle.md](how-to-shuffle.md) is the page for players.

| Result | Lean |
|---|---|
| [Fewest whole-deck riffles](how-to-shuffle.md#if-you-can-riffle-or-mash-the-whole-deck-at-once) at 1/3 and 1/10 for each size 2 to 100 | `ValidLimits.fewest`, `fewest_third`, `fewest_tenth` (`HumanTime/WholeDeckMinimum.lean`) |
| Whole deck in one hand, up to 100 cards: 9 riffles are within 1/3, 11 within 1/10 | `whole_deck` (`HumanTime/Commander.lean`) |
| Half the deck at a time, 51 to 100 cards: 7, 11 and 7 riffles of each half with two swaps are within 1/10; 7, 9 and 6 within 1/3 ([proof in words](planning/proof-strategies/2026-12-26-ends-in-mean-square.md)) | `half_deck_tenth`, `half_deck_third` (`HumanTime/HalfDeck.lean`) |
| [Reversal and exact middle distance](planning/proof-strategies/2026-12-26-ends-in-mean-square.md#one-fewer-middle-riffle) for two swaps | `ahead_sq_rev` (`HumanTime/ReversedEnds.lean`), `jointTV_eq`, `joint_phase_near` (`HumanTime/JointRiffles.lean`) |
| [Second moment after a cut](planning/proof-strategies/2026-12-27-packet-moments.md#what-lean-checks) from pairs of orders, for any pile size and cut | `mean_square`, `row_sum`, `folded_moment` (`HumanTime/PacketMoment.lean`) |
| Separate forced descents at packet boundaries from those inside the runs of a common label word | `split_descents`, `by_word`, `counts_by_word` (`HumanTime/PacketRuns.lean`) |
| Evaluate a fixed packet word by one binomial coefficient and one Eulerian polynomial per run | `orders_euler`, `first_run`, `weight_eq`, `runs_eq` (`HumanTime/RunCounts.lean`) |
| [Sum over all words by their first run](planning/proof-strategies/2026-12-27-packet-moments.md#sum-over-all-words-in-lean) with two packets | `batch_zero`, `batch_step`, `total_batch` (`HumanTime/PacketRecurrence.lean`) |
| Recover the exact moment from one integer evaluation | `table_entry`, `moment_table` (`HumanTime/PacketDigits.lean`) |
| Evaluate the recurrence with shared smaller cases and check both numerical bounds in the kernel | `layers_eq`, `compute_eq` (`HumanTime/PacketTable.lean`), `forty_nine`, `fifty` (`HumanTime/PacketFifty.lean`) |
| Five passes at the start followed by two swaps and seven final passes at 99 and 100 cards. This gives 37 passes at 1/3 and 42 at 1/10 | `ordered_either`, `ordered_third`, `damped_tenth` (`HumanTime/DampedSwaps.lean`), `commander_ordered`, `commander_packets`, `half_deck_factor` (`Shufflemath/MainResults.lean`) |
| Independent riffle jobs can be shared in any order between handling steps. The planner checks pile assignments and elapsed time for the printed schedule. | `perm_chance` in namespace `Parallel` and the executable check `Parallel.valid` (`HumanTime/Parallel.lean`) |
| With seven initial riffles on each pile at 99 and 100 cards, unequal middle batches give 43 passes at 1/3 and 49 at 1/10 | `staggered_third`, `staggered_tenth` (`HumanTime/SharpSwaps.lean`), `commander_shorter` (`Shufflemath/MainResults.lean`) |
| Smaller decks: 6, 11 and 7 are within 1/10 for 51 to 66 cards, 6, 9 and 6 within 1/3 for 51 to 72, so the routine above is not the shortest of its kind there | `short_tenth`, `short_third` (`HumanTime/ShorterHalves.lean`); `half_deck_not_shortest` (`Shufflemath/MainResults.lean`) |
| The same routine, 7, 11 and 7, with each of the five cuts off on its own: by at most 2 cards within 1/3, by at most 1 within 1/6 | `miscounted_third`, `miscounted_sixth` (`HumanTime/Miscounted.lean`); in plain terms `loose_third`, `loose_sixth` (`Shufflemath/MainResults.lean`) |
| The same for any two piles of up to 50 cards, with the numbers that must hold | `two_swaps_near` (`HumanTime/TwoSwaps.lean`) |
| Any deck in two hands, any riffles: legal and as close as the kernel computes | `two_piles_work`, `two_swaps_work`, `sharp_swaps_work` (`HumanTime/AnswerTwoPiles.lean`) |
| At 99 and 100 cards, whoever only riffles (with `Script.Plays.only_riffles`) needs 11 for 1/10; seven leave more than 0.74 | `hundred_riffles`, `seven_riffles` (`HumanTime/Habits.lean`) |
| Without riffles there is no randomness | `Script.Plays.no_riffles` (`HumanTime/Habits.lean`) |
| With hands for half the deck, one swap leaves more than 1/3 however often the halves are riffled | `one_swap` (`HumanTime/Habits.lean`) |

[big-piles.md](big-piles.md) is the page for big piles.

| Result | Lean |
|---|---|
| After a shuffle within `ε`, whatever is asked about the draws of all games until the pile runs out is within `ε` of fair | `Script.Plays.fair_games` (`HumanTime/Draws.lean`) |
| The ordered draws at any fixed set of positions must cover at least a fraction `1-ε` of all possible ordered samples | `DrawsWithin.support` (`HumanTime/OrderedDraws.lean`) |
| [Cut bounds from packet allocations](planning/proof-strategies/2026-12-27-cut-obstructions.md#how-many-orders-can-the-cuts-supply), even with arbitrary in-hand mixing | `Script.Plays.allocation_cuts_by`, `Script.Plays.allocation_cuts` (`HumanTime/DrawCuts.lean`) |
| 100 draws from 500, hands of 50, one final deck. At least 122 s at 1/3 or 1/10, and 126 s at 1/100 or 1/1000 | `time_ge_draw_100`, `time_ge_draw_100_hundredth` (`HumanTime/DrawTimes.lean`) |
| [Which pairs remain visible after merging piles](planning/proof-strategies/2026-12-27-colored-draws.md#the-part-detected-by-two-cards). Keeping two piles of 50 and pooling eight retains 569/2565 of the variance of the same-pile indicator | `predict_test`, `predict_second`, `merge`, `retained_100_of_500` (`HumanTime/PairProjection.lean`) |
| Combine the errors of assigning cards to observed sets and ordering them, allowing any mixture of incoming orders | `OrderErrors.of_mixture`, `DrawsWithin.of_order` (`HumanTime/DrawOrder.lean`) |
| Final ordering error for two independent piles of 50 cards, each riffled 9 or 11 times | `OrderErrors.of_two_riffles` (`HumanTime/DrawOrder.lean`), `finish_50_9`, `finish_50_11` (`HumanTime/DrawOrderExamples.lean`) |
| [Given four error bounds](planning/proof-strategies/2026-12-27-colored-draws.md#what-lean-checks), the combined TV is at most 0.091325 or 0.291104 | `orderBound_8_9_11`, `orderBound_7_8_9` (`HumanTime/DrawOrderExamples.lean`) |
| Fillers that are skipped do no harm, so a plan for 500 cards serves every smaller pile | `Script.Plays.fair_filled`, `share_filled` (`HumanTime/Draws.lean`) |
| Any pile of up to 1000 cards, hands of 50: a plan with every draw within 1/3, and one within 1/10 | `big_pile_third`, `big_pile_tenth` (`HumanTime/BigPile.lean`) |

The [observation bounds](planning/proof-strategies/2026-12-27-two-swap-floor.md#what-lean-checks)
in `HumanTime/ObservationBounds.lean` turn several correlated observations
into lower bounds on TV. Lean proves the clipped quadratic inequality
from lower pair masses (`pair_score`) and the joint range test for any
number of tables (`overlapping_tests`).

When only two separate observation laws are known, [their limits](planning/proof-strategies/2026-12-27-two-swap-floor.md#what-two-separate-marginals-can-prove)
can also be certified. `Table.rectangle_bound` and `Dist.match_observations`
in `Shufflemath/Marginals.lean` bracket the smallest TV compatible
with both. The examples combining the return count and three named
positions use a paper proof and integer computations.

Full-deck TV controls every draw. The allocation and ordering theorems
also apply when only the draw has a guarantee. For the 100-draw routines,
the first three input estimates and their connection to the physical steps
still rely on the paper proof and exact Python.

The [five-pass start](planning/proof-strategies/2026-12-27-packet-moments.md)
uses the paired counts. Lean checks both Commander scripts including
the numerical bounds. Five cuts are necessary. The minimum number of
riffles for those cuts is open.

**Lean.** [Damping within the four packets](planning/proof-strategies/2026-12-27-packet-damping.md)
reduces the totals to 37 and 42 passes. At both targets the time ratio
against the all-script Lean floor is below three at both sizes.
Both scripts are in the default catalogue. Lean checks the
comparison after the last riffles (`three_phases_after_last`) and
the dimension and convolution bounds for packets of at least 17
cards (`packet_dimension`, `packet_operator`, `packet_operator_avg`).
When the error averages to zero on each packet, `packetPair_sq`
bounds its effect by the interaction remaining after subtracting
both averages of the final density. The theorem `packet_blocks_le`
combines the mean, each packet and their interaction for one pile.
Lean also computes the exact second moment after randomizing either
input packet (`mix_first`, `mix_last`) by [revealing positions](planning/proof-strategies/2026-12-27-packet-damping.md#revealing-positions-in-lean).
When both packets are mixed, `mix_both` bounds the second moment
by considering the two outcomes of the comparison at the cut.
With zero sign average on every row and column, `packet_weight_le`
needs only the joint weight. The certificate `factors_seven` gives
squared multipliers 1.04 and 0.016 for either Commander pile.
Two separated swaps in a sum reduce the sign projection to second
differences. Lean bounds its squared norm by 0.009 (`parity_seven`).
Since this fits under 0.016, `destination_seven` gives the same
two multipliers for arbitrary joint weights.
`MomentBound.tensor` combines two such estimates even when
the incoming errors are correlated. The specialization
`two_destinations` gives 1.0816 and 0.01664.
The test bound `middle_transport` uses the full and packet-set
moments. For any legal exchange size `cross_exchange` proves that
the physical exchange swaps exactly the two middle packet coordinates.

[Keeping one ordered packet](planning/proof-strategies/2026-12-27-packet-damping.md#keeping-the-order-in-just-one-destination)
lets either pile skip one middle pass at 1/3. For 99 cards the planner
prices both assignments and picks the cheaper one. Lean proves the ordered draw
collision formula (`ordered_moment` in `HumanTime/OrderedPacketMoment.lean`)
and `MomentBound.tensor_marginals` in `HumanTime/MomentTensor.lean`.
The [shared run count](planning/proof-strategies/2026-12-27-packet-damping.md#the-37-pass-certificate-in-lean)
uses the same evaluator for both observations. `computeOrdered_eq`
counts the ordered draws. `Observations.residual_le` combines four
moments for independent sources with different pass counts.
`after_exchange` transfers the result to the physical script.
At 37 passes Lean bounds the two contributions by 0.254 and 0.068,
for a total of 0.322.

**Paper proof and exact Python.** [Position tests for two fixed swaps](planning/proof-strategies/2026-12-27-two-swap-floor.md)
exclude all allocations below 13 passes at 1/3 and below 20 at 1/10
for 99 and 100 cards. The six batch lengths vary independently.
This comparison keeps the exact packet sizes and stacking order.

**Paper proof and exact Python.** [Recursive pooling](planning/proof-strategies/2026-12-27-recursive-pools.md)
works at every deck size with hands of 50. The first seven draws are
within 0.099153 and the first 25 within 0.328978. The second moment
follows a recursion over the two packets. Only shuffles reached by
tracing the drawn positions backwards need to enter the finite error.

### Why two deals can be enough

A clean statistic of degree k is orthogonal to all statistics of fewer cards.
Consider a nonzero eigenspace of such statistics that depends only on the piles.
Renaming cards preserves it. By `Renames.exists_shape`, a Specht dimension
contributes to this space with first row at most N − k and first column at
most p, the number of piles. The row sum gives a statistic invariant under
permutations of the row. A longer row would leave the statistic depending
on fewer than k cards. The column sum gives an alternating statistic.
Two cards in the same pile could be exchanged without changing its value,
so at a deck where it is nonzero the column must fit in distinct piles.

For a row of length m the product of its hook lengths is at most
p(p+1)…(p+m−1). If that product bound is at most bᶜ at the largest allowed
length c, it is at most bᵐ for every shorter row. Thus the whole dimension
is at least N! / bᴺ for positive b. `Fair.eigen_hook` divides the trace bound
by this dimension to bound each squared eigenvalue. The certificate checks
two integer or rational inequalities for the entire high-degree range.
It needs no assumption about which diagram minimizes the dimension.

At 503 cards and 11 piles, take c = 223 and b = 100 for degrees 280 and up.
After combining this with the estimates for lower degrees, the ideal two-deal
TV bound is 0.2484. For 500 cards, the equal five-card packets give a stronger
three-card estimate and a two-deal bound of 0.08124. The
[physical routines](big-piles.md#two-deals-for-500-or-503-cards) include the
additional error from finite GSR riffles.

### The decks people ask about

`times` (`Shufflemath/MainResults.lean`) is the table in the README, and `times_whole_deck_support` (`Shufflemath/MainResults.lean`) the 22 and 33 seconds for whoever can riffle the whole deck.

`catalogue_good` (`HumanTime/Catalogue.lean`) proves the plans the planner prints for 52, 99, 100, 200, 500, 503 and 1000 cards; the minimums are in `HumanTime/Headline.lean`. The times
are in the [README](../README.md) and, for all thresholds, in the [ledger](planning/human-time-planner-ledger.md).

With your own constant prices, as long as a carry costs no more than a cut and a stack (it may be free), the plan takes at most this many times as long as the fastest one
(`HumanTime/HeadlineFactors.lean`):

| Deck | within 1/3 | | within 1/10 | |
|---|---|---|---|---|
| 52 | 3.2 | `fifty_two_third` | 4 | `fifty_two_tenth` |
| 99 | 37/11 | `ninety_nine_third` | 42/11 | `ninety_nine_tenth` |
| 100 | 37/11 | `hundred_third` | 42/11 | `hundred_tenth` |
| 200 | 4.32 | `two_hundred_third` | 5.08 | `two_hundred_tenth` |
| 500 | 8.35 | `five_hundred_third` | 8.35 | `five_hundred_tenth` |
| 1000 | 8.27 | `thousand_third` | 9.24 | `thousand_tenth` |

These are worst cases over all prices. For prices like the reference ones the planner proves smaller factors.

## 3. What is not proved

- **That any of these shuffles is the fastest.** Only for a few very small decks do we know the exact optimum, and that comes from a computer search, not from Lean.
- **The faster plans under `--unproved`.** They rest on proofs on paper and Python.
- **That people riffle like the model.** See [measurement.md](measurement.md) for how one could test it.

## Sources

Full entries are in [references.bib](../references.bib): `bayer1992dovetail`, `aldous1983rapid`, `aldous1986stopping`, `diaconis1987bernoulli`, `nestoridi2019large`,
`diaconis2022doubleEnumeration`, `simper2024contingency`. On clumpy riffles see also `jonasson2015clumpy` and the unrefereed manuscript `jiang2026adhesive`.
