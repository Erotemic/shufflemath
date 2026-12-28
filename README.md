# shufflemath

**What is the fastest way for a person to shuffle a deck properly, and how sure can we be?**

You have a deck, hands that can riffle only so many cards at once, and a speed for each thing you do: riffle, cut, stack, carry.
`shufflemath` gives you a step-by-step shuffle, proves how close to random it leaves the deck, and proves how much time any other
way could save at most. The proofs are checked by [Lean 4](https://lean-lang.org).

**Playing Commander?** For 99 or 100 cards, riffle the whole deck 11 times if you can.
Otherwise [use two halves](docs/how-to-shuffle.md#if-you-can-only-do-half-the-deck).
Put 50 in A and the rest in B. Riffle each pile **5 times, swap,
9 times, swap, 7 times**, then stack A on B. At each swap make A
from the top 25 of each pile and B from the rest, with A’s packet
on top in both. Count exactly. Lean checks both routines at 1/10.
For 1/3, change just the middle batch to **7 on A and 6 on B**.
The [proof](docs/planning/proof-strategies/2026-12-27-packet-damping.md)
accounts for how the last seven riffles reduce the error left in each incoming packet.
With two players, each take one pile and meet for both swaps.
At the example prices and two seconds per handoff round trip, the
1/10 routine takes **91 seconds together** or 148 seconds alone.
There is a [table for smaller decks](docs/how-to-shuffle.md).
For [**big piles**](docs/big-piles.md), shuffle once and play until the pile runs out.
For [1,000 cards](docs/big-piles.md#a-grid-for-1000-cards), use four rows of five piles.
Alternate deals along rows and down columns so each pile sends just four or five packets per deal.

**Can you skip a cut?** With 99 or 100 cards and a limit of 50, keep the initial
split and both cuts in each swap. Lean proves that [five cuts are the minimum](docs/planning/proof-strategies/2026-12-27-cut-obstructions.md#what-survives-four-cuts)
for any fixed routine at either target, 1/3 or 1/10. Faster routines with
the same number of cuts may exist.

**Can you handle 50 out of 60?** [Rotate the ten resting cards](docs/how-to-shuffle.md#a-shortcut-for-60-cards-when-you-can-handle-50)
between batches of 11, 11, 9 and 9 riffles. Lean checks a full-deck distance at most 1/10. The plan takes
139 seconds at the example prices, versus 160 for halves. Time both sizes before choosing.

**An awkward deck size?** The [rule without fillers](docs/big-piles.md#without-fillers)
covers the full deck for every size from 101 through 1000 with hands of 50.
Use nearly equal piles and two to four packet deals. This rule has a paper proof
and exact Python checks outside Lean.

**All 500 cards, 50 at a time?** For full-deck TV at most 1/10, make ten piles.
Riffle the first six 15 times each and the other four 14 times each.
[Share in packets of five](docs/big-piles.md#the-one-shuffle), riffle each pile 12 times,
share again and finish with 12 more riffles per pile. Lean checks the whole routine.

**Only using part of a large deck?** These plans cover the first draws in order at TV 1/10.
They have paper proofs and Python checks outside Lean. The reserve may remain predictable.

| Draws from 500 | Fixed counts | Fresh private random counts |
|---|---|---|
| [7](docs/big-piles.md#if-you-only-need-a-few-cards) | 156 riffles, 561 s | 121 riffles, at most 463 s |
| [100](docs/big-piles.md#if-you-need-100-cards-from-500) | 192 riffles, 1151 s | 132 riffles, at most 546 s |

For [**any pile size**](docs/big-piles.md#seven-or-25-draws-from-any-size-pile),
a fixed routine with hands of 50 covers the first seven draws within 1/10
and 25 within 1/3. A faster version for 2,000 cards takes 39 minutes 13
seconds for seven draws at the example prices. Paper proof and exact Python.

For 100 draws with fixed counts, riffle ten piles of 50 **8 times each**,
redistribute in packets of five, riffle each new pile **9 times**, then take
five from each for A and five for B. Riffle A and B **11 times each**.
The second option needs a trusted dealer and a new random table each game.
With [five people](docs/big-piles.md#share-the-riffles) and two seconds per
round trip, the 100-draw plans take 744 seconds with fixed counts or at most
267 seconds with private counts at the synthetic prices.

## What is proved in Lean

The table assumes independent Gilbert–Shannon–Reeds (GSR) riffles of at most 50 cards each.
The times are synthetic. A riffle costs 3 s, a cut and putting the piles back together 4 s, carrying a packet past another pile 1 s.

| Deck | Within 1/3 of random | | Within 1/10 of random | |
|---|---|---|---|---|
| | our shuffle | nothing is faster than | our shuffle | nothing is faster than |
| 52 cards | 56 s | 23 s | 72 s | 23 s |
| 99 or 100 cards | 133 s | 53 s | 148 s | 53 s |
| 200 cards | 454 s | 123 s | 511 s | 123 s |
| 500 cards | 1804 s | 404 s | 2092 s | 404 s |
| 1000 cards | 6406 s | 953 s | 6904 s | 953 s |

For 500 cards, every fixed routine meeting either target needs at least
76 riffles, 44 cuts and 44 stacks. If the promise covers just
[100 draws in order](docs/big-piles.md#if-you-need-100-cards-from-500),
Lean proves a lower bound of 18 riffles, 17 cuts and 17 stacks, or **122 s**.
Both comparisons assume one player who returns the cards to a single deck.

If you can riffle all 99 or 100 cards at once, 11 riffles (33 s) are within 1/10. Every legal shuffle takes at least 22 s, so the factor is **1.5**.

With a hand of 50, for 99 or 100 cards, our shuffle takes at most
**2.51 times** as long as the fastest legal shuffle at 1/3 (133/53)
and **2.80 times** at 1/10 (148/53).
The 53 seconds pay for at least 11 riffles, five cuts and five stacks. We still do not know how few riffles will work with five cuts.

"Within 1/10 of random" means that no bet on the final order, by someone who knows exactly how you shuffled, wins more than 10 percentage points more often
than with a perfectly shuffled deck (total variation distance). The well-known seven riffles leave 52 cards at 0.3341, a little more than 1/3. Those riffles take the whole deck in
one hand; here two cards are too many.

**Other prices.** You can put your own prices on the operation counts.
For 99 and 100 cards, the factors are at most 37/11 at 1/3 and 42/11
at 1/10 for any constant prices where carrying a packet costs no more
than a cut and a stack. See the [proofs for all prices](docs/results.md).

**Other decks.** One theorem covers every deck, hand, threshold and all constant prices (`every_deck`), and another every deck of 51 to 1000 cards with a hand of 50
and thresholds from 1/1024 to 1/128 (`hand_of_fifty`). Their factors are larger, for `every_deck` far too large to be useful at these sizes.

**Check it yourself.** Two short files: [`Shufflemath/Definitions.lean`](Shufflemath/Definitions.lean) says what a riffle is, what a person may do, when a deck counts as
well shuffled and how time is counted, with nothing but Mathlib. [`Shufflemath/MainResults.lean`](Shufflemath/MainResults.lean) states the results of this page and of the players'
pages in those terms; `times` is the table above.

[**docs/results.md**](docs/results.md) lists the theorems, says which of them are known mathematics and where they come from, and which go further.
[docs/GOAL.md](docs/GOAL.md) says what we are after, and the [ledger](docs/planning/human-time-planner-ledger.md) has all numbers and the open tasks.

### What this assumes

- **Ideal riffles.** A riffle follows the Gilbert-Shannon-Reeds model: a binomial cut, then every interleaving equally likely. There are also results for riffles that
  sometimes fail and for clumpy ones, but the shuffles for clumpy riffles are far from tight.
- **Cards face down.** You do not look, and you follow a fixed list of steps that does not depend on chance.
- **Only these actions:** riffle one pile, cut a pile after a counted number of cards, put one pile on another, carry a pile. "Nothing is faster" is about lists of these
  steps, done one after the other. It says nothing about overhand shuffling, smearing the cards over the table, riffling two separate piles into each other, cuts at a random place,
  or two people working at once.
- **Lean, and our definitions.** `Shufflemath/Definitions.lean` says what a shuffle is and what it costs. That is the file to read if you want to know what
  the main results mean. The general theorems speak of a `Script` (`Shufflemath/HumanTime/Script.lean`), where piles lie in named slots; `StepsAsScript.lean` connects the two.

## Ask for a shuffle

```bash
python3 experiments/human_shuffle_plan.py --help
python3 experiments/human_shuffle_plan.py --profile examples/profiles/reference_constant_time.json \
    --n 100 --epsilon 1/10 --output instructions
```

Python looks for a plan, then writes the steps, your prices and the claimed bounds into a Lean file. If Lean does not accept it, you get no answer. This works for every deck
that fits in one or two hands (up to 100 cards for hands of 50), and for 200, 500, 503 and 1000 cards. `--unproved` also searches for faster plans that rest on proofs on paper, and says so.

**Sharing the work.** Add `--players 2 --handoff 2` to the instructions
command above. Lean also checks which player takes each pile and the
elapsed time. Use the same timing profile for everyone and price a
round trip in seconds. Each person riffles independently. Return every
pile to its place before cutting or stacking. The lower bound and
factor compare single-player routines.

**Putting in your own times.** Try a batch of riffles at each pile size you can handle, then time the counted cuts,
stacks and carries separately. Include retries. The [timing study](docs/timing_study.md) describes the records used
to build a profile. The [player guide](docs/how-to-shuffle.md) shows where the faster routine changes with pile size.
Fast handling alone gives no evidence that a mash follows the GSR model.
[Recording whole packet sequences](docs/planning/proof-strategies/2026-12-27-packets.md)
can reveal a card that barely moves even when average clump size looks ordinary.
With independent repetitions of a whole routine, [reserve some runs for testing](docs/planning/proof-strategies/2026-12-27-packets.md#test-a-whole-routine-on-fresh-runs).
The test can detect neighbors that stay together even when the individual
passes are dependent. It gives a lower confidence bound on TV. A small
bound leaves open whether your shuffle works.

If a full hand slows you down, try the [two-speed profile](examples/profiles/two_riffle_speeds.json).
It charges four seconds for 50 cards and three for every smaller pile.
At 99 cards and 1/3 the extra middle pass goes to the smaller pile.
Lean checks **151 seconds** and a **53-second minimum**. With fixed cut,
stack and carry prices, the planner can use the cheapest riffle from
two cards through your hand limit to bound competing routines.

```bash
python3 experiments/human_shuffle_plan.py --profile examples/profiles/two_riffle_speeds.json \
    --n 99 --epsilon 1/3 --output instructions
```

## Build and check

```bash
lake exe cache get
lake build                      # the library behind the results
./dev/verify_next_phase.sh      # everything: also the earlier library, the planner's catalogue and the Python tests
```

Lean and Mathlib are pinned. Do not run `lake update`.

## Where things are

| Path | What |
|---|---|
| `Shufflemath/Definitions.lean`, `Shufflemath/MainResults.lean` | start here: what the claims mean, and the claims |
| `Shufflemath/HumanTime/` | shuffles in a person's time: the model, minimums, plans, general theorems |
| `Shufflemath/Laws.lean`, `RiffleLaw.lean`, `Eulerian.lean`, `Blocks.lean` | what they are built on: finite laws, riffles, descents, piles |
| `Earlier/` | earlier work that these results do not use, frozen; it still builds |
| `experiments/human_shuffle/` | the planner |
| `dev/human_shuffle_planner/` | scripts that compute the numbers Lean checks |
| `docs/` | [what is current and what is history](docs/README.md) |
| `visualizations/` | an animated course on the mathematics |

Older state of the project: [README until 2026-12-26](docs/history/README-until-2026-12-26.md).
