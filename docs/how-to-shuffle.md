# How to shuffle a deck of 51 to 100 cards

For Commander, 60-card decks and anything else up to 100 cards. The guarantees assume independent Gilbert–Shannon–Reeds (GSR) riffles.
Lean checks the main whole-deck and half-deck routines and the 40-pass shortcut for 60 cards.
The stricter Commander targets and shorter 60-card variant have paper proofs and Python checks.

## If you can riffle or mash the whole deck at once

> **Riffle the whole deck 11 times.** (9 times if you are in a hurry.)

That is all: no piles, no counting. Eleven riffles get any deck of up to 100 cards within 1/10 of perfectly random, nine within 1/3.
If you know the size, use this shorter table. Each entry is the **fewest**
whole-deck riffles for the target. Lean checks that every shorter run fails
even when you pause between batches. The comparison allows no separate cuts.

| Cards | Within 1/3 | Within 1/10 |
|---|---:|---:|
| 51 | 7 | 9 |
| 52 to 57 | 8 | 9 |
| 58 to 83 | 8 | 10 |
| 84 to 92 | 9 | 10 |
| 93 to 100 | 9 | 11 |

Seven on 52 cards misses 1/3 by less than a thousandth. Eight clears it.
For smaller decks, read each column down to the first size that covers
your deck. Each row adds one pass.

| Largest deck | Passes for 1/3 | Largest deck | Passes for 1/10 |
|---:|---:|---:|---:|
| 3 | 1 | 3 | 3 |
| 4 | 2 | 5 | 4 |
| 7 | 3 | 9 | 5 |
| 12 | 4 | 13 | 6 |
| 20 | 5 | 22 | 7 |
| 32 | 6 | 36 | 8 |
| 51 | 7 | 57 | 9 |

These [cutoffs](../Shufflemath/HumanTime/WholeDeckMinimum.lean) start at two cards.
A single card needs no shuffling.

## If you can only do half the deck

### A faster five-pass start for Commander

**99 or 100 cards, exact cuts.** For the 1/10 target follow these steps.

> 1. Put exactly 50 cards in A and the rest in B.
> 2. Riffle each pile **5** times.
> 3. Take the top **25** from each pile. Combine those packets to
>    make the new A and combine the rest to make B. Put A’s packet
>    on top in both cases.
> 4. Riffle each pile **9** times.
> 5. Repeat step 3.
> 6. Riffle each pile **7** times and put A on B.

For 1/3 change only step 4. Riffle **A seven times and B six times**.
Lean checks both routines for the whole deck. For 99 cards, if the
49-card pile is quicker to riffle, **do six on A and seven on B**
in step 4 at 1/3. Lean checks either choice. Keep the cuts unchanged.

| Target | First | After swap 1 | After swap 2 | Passes | Example time |
|---|---:|---:|---:|---:|---:|
| 1/3 | 5 | A 7, B 6 | 7 | 37 | 133 s |
| 1/10 | 5 | 9 | 7 | 42 | 148 s |

**With two equally fast players at 1/3**, seven middle passes on
each pile are also [proved in Lean](planning/proof-strategies/2026-12-27-packet-damping.md#the-37-pass-certificate-in-lean).
Matching counts can be easier to remember. Both versions take the same
elapsed time because the player holding A needs seven passes either way.

Why do five at the start suffice? After the first swap the next batch
mixes the cards within each new pile. The [calculation](planning/proof-strategies/2026-12-27-packet-moments.md)
tracks which names went into each packet and charges separately for the
error in that next batch. Five passes alone would leave the order of
each original pile very predictable. Do both swaps and the final batch.

Why seven at the end? The [last batch](planning/proof-strategies/2026-12-27-packet-damping.md)
also mixes away much of the order left inside the incoming packets.
Both piles can use the shorter middle counts in the table. On 99 cards
the smaller pile has 49 cards throughout. Leave 24 below its cut.

**Two players.** Take one pile each and riffle independently. Return
both piles before each exchange and the final stack. At 1/10 you each
do 21 passes. At three seconds per pass, that takes 63 seconds together.
Add 22 seconds for cuts, stacks and carries and three round trips at
two seconds each. Lean checks **91 seconds at 1/10** and **85 seconds
at 1/3** for this schedule. The table gives single-player times.

For a slower handoff, compare the round trip with the time to riffle
the quicker pile in that batch. If passing the pile takes at least
that long, let one player do both. The planner makes this choice
separately for each batch.

```bash
python3 experiments/human_shuffle_plan.py --profile examples/profiles/reference_constant_time.json \
    --n 99 --epsilon 1/10 --output instructions --players 2 --handoff 2
```

### Other sizes from 51 through 98

Start with the larger half in A. Use the cuts in the table below
for each swap, always stacking A’s packet on top of B’s. Finish
with A on B.

| Cards | Within 1/3 | Within 1/10 |
|---|---|---|
| 51–66 | 6, 9, 6 | 6, 11, 7 |
| 67–72 | 6, 9, 6 | 7, 11, 7 |
| 73–98 | 7, 9, 6 | 7, 11, 7 |

These counts are per pile. At every size from 51 to 100 you can also
use 7, 9, 6 for 1/3 or 7, 11, 7 for 1/10 with exact cuts.

**If your cuts are approximate, use 7, 11 and 7 on both piles.**
The following allowances apply only to those matching counts.

| Every cut is off by at most | Distance from random, for any deck of 51 to 100 cards |
|---|---|
| 0 cards | less than 1/10 |
| 1 card | at most 1/6 |
| 2 cards | at most 1/3 |

That is the worst case over all five cuts at once (the split and two in each swap). A pile can then grow to 54 cards, and you must still be able to riffle it.
If 50 is a hard limit on a 100-card deck, count exactly.
We have proved nothing about cuts that are off by more, or about the shorter routines with cuts that are off. The exact numbers are:

| Deck | A and B | top part of A / of B in a swap |
|---|---|---|
| 100 | 50 and 50 | 25 / 25 |
| 99 | 50 and 49 | 25 / 25 |
| 80 | 40 and 40 | 20 / 20 |
| 60 | 30 and 30 | 15 / 15 |
| any other | the odd card goes to A | B gives half of A's number, rounded down; A keeps the rest of its number on top |

### Stricter targets for 99 or 100 cards

These results have a [paper proof and Python calculations with bounded rounding error](planning/proof-strategies/2026-12-26-two-full-piles.md).
They await Lean and independent review. **Count exactly.** Start with 50 in A and 49 or 50 in B.
Swap between batches by taking the top 25 of each pile and putting them together as the new A.
The rest form B. Keep A's packet on top in both piles. After the last batch put A on B.

| Full-deck target | First | After swap 1 | After swap 2 | After swap 3 | Total |
|---|---|---|---|---|---|
| 1/100 | 7 each | 10 each | 7 each | — | 48 |
| 1/1000 | 7 each | 8 each | 8 each | 7 on A, 6 on B | 59 |
| 1/10,000 | 7 each | 10 each | 10 each | 7 each | 68 |

**With two players, use 7, 8, 8, 7 on both piles for 1/1000.** Each player
riffles one pile. Meet for each swap. If you riffle at the same speed, B's extra
pass fits while A finishes. With 3 seconds per pass, 31 seconds for handling
and 2 seconds per handoff round trip, both the 59- and 60-pass routines take
90 + 31 + 8 = **129 seconds**. The matching counts are easier to remember
and give the tighter bound. Shuffling alone, stopping B one pass early
saves 3 seconds. These are example timings from the Python scheduler.

### How much handling matters

**Can I save a cut?** With 99 or 100 cards and a hard limit of 50, keep
all five. Count one for the split and two per swap. With four or fewer,
some group of cards ends up in a predictable pattern even if you mix each
hand perfectly. Lean checks [why this happens](planning/proof-strategies/2026-12-27-cut-obstructions.md#what-survives-four-cuts)
for every fixed routine in the model. Five is the minimum at both targets.
The fewest riffles for a five-cut routine is still open.

**How much room is there to shorten the counts?** If you keep exactly
these two swaps and split, [the lower bounds](planning/proof-strategies/2026-12-27-two-swap-floor.md)
are 13 passes at 1/3 and 20 at 1/10, across both piles combined.
Matching counts need an even total, so at least 14 at 1/3. At 1/10,
**each middle pile needs at least four passes and one needs five**.
No amount of extra shuffling at the start or finish can make up for
less. These are lower bounds by a paper proof and exact Python.
Use the 37 or 42 passes above for the Lean guarantee.

**Try timing both sizes.** For 99 or 100 cards, measure one
whole-deck pass, a pass on each half and the time for all the handling.
Include counting the exact cuts. Then compare these totals.

| Target | Whole deck | Two piles, one player |
|---|---|---|
| 1/3 | 9 whole passes | 18 per pile + one extra on the quicker pile + handling |
| 1/10 | 11 whole passes | 21 passes on A + 21 on B + handling |

At three seconds per half-deck pass and 22 seconds for handling,
the whole deck wins if a whole pass takes less than 133/9 seconds
(about 14.78) at 1/3 or 148/11 seconds (about 13.45) at 1/10.
Count only sizes you can riffle well.

## A shortcut for 60 cards when you can handle 50

**Lean checks this routine for the whole deck at 1/10** under the ideal riffle model. Count the cuts exactly.

1. Set the bottom ten aside. Riffle the other 50 **eleven times**.
2. Take the bottom ten of that 50 as the new resting pile. Put the old resting ten **under** the remaining 40.
3. Riffle the new 50 **eleven times**. Repeat step 2.
4. Riffle the new 50 **nine times**. Repeat step 2.
5. Riffle the new 50 **nine times**. Put the resting ten underneath.

Change the resting ten three times. With just one change, even perfect mixing leaves a distance
of [at least 0.8637](planning/proof-strategies/2026-12-27-two-cuts.md) by a paper proof.
At the example prices the routine costs 139 seconds. With two piles of 30, the planner checks 6, 10 and 7 passes on each pile for 160 seconds.
If you riffle 30 in 3 seconds and handling prices stay the same, use the routine above
when you can riffle 50 well in under **3.525 seconds**. At that point the two routines tie.

For the same deck and cuts, a shorter **7, 9, 9, 8** routine costs 118 seconds and breaks
even at about 4.27 seconds per riffle of 50. Its evidence is a paper proof and exact Python.
For other deck sizes, run the planner. The number of changes matters as much as the batch lengths.

## What "within 1/10" means

Imagine a perfectly random deck next to yours, matched as well as possible. At least 9 times out of 10 the two are in exactly the same order. It does not matter how the
deck was sorted before, or whether somebody remembers the last game. This is about the order of *all* the cards; what you notice in a game, such as your opening hand, is at
least as close.

## Better than what people usually do?

For 99 or 100 cards:

| Habit | How far from random | |
|---|---|---|
| Counting the deck into piles | as far as possible | the same deal always gives the same order |
| Seven riffles of the whole deck | more than 0.74 | seven is the famous number for 52 cards, where it leaves 0.334 |
| Two halves, swapped **once**, riffled as often as you like | more than 1/3 | once is never enough, so do swap twice |
| Eleven riffles of the whole deck | less than 1/10 | |

**Is there anything faster?** Among ways that only riffle the whole deck, no: 11 is the fewest. If counted cuts and piles are allowed too, we do not know; with a riffle at 3 seconds and
a cut and putting together at 4, Lean proves that no list of such steps takes less than 22 seconds, against 33 for the eleven riffles. For half a deck at a time the routine takes about
148 seconds with exact cuts. Every legal routine takes at least 53 seconds, so this takes at most 2.80 times as long as the fastest.

## What we assume

- **Each riffle follows the model.** In GSR the split is binomial and each interleaving of the two parts is equally likely given that split.
  Real mashes of sleeved cards have yet to be measured here. If the same clumps keep travelling together, these numbers alone
  cannot tell you how many extra passes would suffice. [Record the packet sequence](planning/proof-strategies/2026-12-27-packets.md)
  to check for persistent positions. A normal average clump size can hide a top card that never moves.
- **You do not look** and do not steer.
- **Other ways are not compared.** "Nothing is faster" is about riffles, counted cuts and stacking piles, one after the other. Overhand shuffling, smearing the cards over the table or
  mashing two separate piles into each other are not covered.

For other hands, prices or thresholds, ask the planner (see the [README](../README.md)); it answers for every deck that fits in two hands and has Lean check the answer.

## Where it is proved

The Lean guarantees are stated in plain terms in [`Shufflemath/MainResults.lean`](../Shufflemath/MainResults.lean), including the times. Behind it:

| Statement | Lean, in `Shufflemath/HumanTime/` |
|---|---|
| 9 and 11 riffles, up to 100 cards | `whole_deck` (`Commander.lean`) |
| the routine for halves, 51 to 100 cards | `half_deck_tenth`, `half_deck_third` (`HalfDeck.lean`) |
| 37 passes for 99 and 100, with one fewer on either pile | `ordered_either`, `ordered_third` (`DampedSwaps.lean`), `commander_ordered` (`MainResults.lean`) |
| 38 or 42 passes with matching counts | `damped_third`, `damped_tenth` (`DampedSwaps.lean`), `commander_packets` (`MainResults.lean`) |
| 6 riffles at first, for smaller decks | `short_tenth`, `short_third` (`ShorterHalves.lean`) |
| the same with cuts that are off by 1 or 2 cards | `miscounted_sixth`, `miscounted_third` (`Miscounted.lean`) |
| 11 is the fewest at 99 and 100 cards; seven riffles | `hundred_riffles`, `seven_riffles` (`Habits.lean`) |
| no riffles, no randomness | `Script.Plays.no_riffles` (`Habits.lean`) |
| one swap is never enough | `one_swap` (`Habits.lean`) |
| five cuts are the minimum for 99 or 100 cards with a limit of 50 | `fewest_cuts` (`MainResults.lean`) |
