# How to shuffle a big pile (Cards Against Humanity and the like)

For any pile of up to 1000 cards. For 51 to 100 cards see [how-to-shuffle.md](how-to-shuffle.md), which is much quicker.

## If you will use most of the pile

> **Shuffle the whole pile once. Then play game after game from the top and set used cards aside. Do not put them back until the pile runs out.**

The same bound covers everything drawn in all those games together (proved in Lean). You do not need to shuffle between games to keep that guarantee.
Putting used cards back changes the problem. For a single short draw, see [the packet method](#if-you-only-need-a-few-cards).

All the numbers below assume independent Gilbert–Shannon–Reeds riffles and exact packet sizes. The times are examples for one person.

## The one shuffle

1. **Fill up** with blank or spare cards to 200 or 500 cards (or 100, or 1000). Shuffle them with the rest and skip them when they are drawn. They do no harm.
2. **Make piles of exactly 50** in a circle: 4 piles for 200 cards, 10 for 500.
3. **Riffle every pile.** Share this out among the players; it is most of the work.
4. **Share out around the circle.** Divide each pile into as many equal packets as there are piles. The top packet stays, the next goes to the next pile, the one after that to
   the pile after that, and so on. Each place stacks what it gets: its own packet on top, below it the one from the next pile, and so on around the circle.
5. Repeat 3 and 4 as the table says, end with riffles, and put the piles together.

| Cards | Packets | Riffles of each pile, round by round | Promise | Time alone |
|---|---|---|---|---|
| 200 | 12 or 13 cards | 10, share, 8, share, 9 | within 1/3 | 8 min |
| 500 | 5 cards | 11, share, 9, share, 10 (9 is enough for six of the piles) | within 1/3 | 30 min |
| 500 | 5 cards | 12 (11 for five piles), share, 11, share, 10, share, 9 | within 1/10 | 44 min |
| 1000 | | seven rounds, ask the planner | within 1/3 | 1 h 47 min |

For 200 cards some packets have 12 cards and some 13; the planner prints which. The times are for one person at 3 seconds a riffle, 2 a cut, 2 a stack and 1 to carry
a packet. At 500 cards within 1/3 the riffles account for about 15 of the 30 minutes.
Five people riffling at the same speed in parallel could save about 12 minutes before coordination costs.
The time bounds compare single-person routines only.

Half an hour is long. But 500 cards last for five games of 100 draws, so it is about 6 minutes a game for one person.

## What the promise means

"Within 1/3": whatever you ask about the draws, such as who gets a certain card or whether two cards turn up together, the chance is at most 1/3 away from what it would be with
a perfectly shuffled pile, in any game. That is the worst case over all questions, by someone who knows how you shuffled and how the pile was sorted. It is about what seven
riffles leave of 52 cards (0.334).

## If you only need a few cards

**Paper proof and exact Python, outside Lean.** Decide in advance how many cards you will use.
These guarantees cover the whole sequence up to that point, in order. **Stop there.** The cards
underneath can still be very predictable.

For **seven draws from 500 cards**, with hands that can riffle 50, the following gets within 1/10.

1. Make two groups of five piles of 50. You can work through one pile at a time.
2. Riffle each pile **12 times**. Take the top **10** from each. Keep the two groups separate.
3. Each group has supplied 50 cards. Riffle each of those two stacks **12 times**.
4. Take **25** from each stack. Put those packets together and riffle the 50 cards **12 times**. Draw seven.

Why two groups? Taking five from each of the ten piles straight into one stack makes draws
from the same original pile too rare. Even with perfectly mixed piles this gives distance
0.1004 for seven draws. The extra stage reduces it to 0.0541 or less, leaving room for
the error from a finite number of GSR riffles.

| Cards | Draws | Groups | Riffles per pile | TV at most | Time alone | Lower bound for these draws |
|---|---|---|---|---|---|---|
| 500 | 10 | 1 | 10 | 0.329094 | 6 min 55 s | 66 s |
| 500 | 7 | 2 | 12 | 0.099486 | 9 min 21 s | 66 s |
| 1000 | 7 | 2 | 14 | 0.091401 | 19 min 9 s | 136 s |

The first row uses five cards from each of ten piles and shuffles the resulting 50.
The last uses two groups of ten piles. Take five from each pile, then 25 from each
group and riffle the final 50. The times include stacking the reserves below the draws.
The printed steps use at most five piles on the table for the first row and seven for the others.
The lower bounds apply to every fixed script with the same draw target and prices.

[Derivation and limitations](planning/proof-strategies/2026-12-27-pooled-draws.md).
The planner compares a single pool and all equal groupings of these source piles that fit.
Use `--groups 2` to fix the grouping. For every step, with your own profile if desired, run

```bash
python3 -m experiments.human_shuffle.draws --unproved --profile examples/profiles/reference_constant_time.json \
    --n 500 --draws 7 --epsilon 1/10 --steps
```

If you have a trusted dealer and fresh private random counts, you can also use
[the private table](#if-you-need-100-cards-from-500) with `--sample-counts --draws 7`. This takes
121 riffles, at most 463 s including the table lookup. The TV bound is 0.080096.

## Where it is proved

| Statement | Lean, in `Shufflemath/HumanTime/` |
|---|---|
| any pile up to 1000 cards, filled up: every question about the draws within 1/3 or 1/10 | `big_pile_third`, `big_pile_tenth` (`BigPile.lean`) |
| fillers do no harm | `Script.Plays.fair_filled`, `share_filled` (`Draws.lean`) |
| all games from one shuffle | `Script.Plays.fair_games` (`Draws.lean`) |

`fillers`, `big_pile_third`, `big_pile_tenth` and `times` in [`Shufflemath/MainResults.lean`](../Shufflemath/MainResults.lean) say the same in plain terms.

The exact steps:

```bash
python3 experiments/human_shuffle_plan.py --profile examples/profiles/reference_constant_time.json --n 500 --epsilon 1/3 --output instructions
```

## If you need 100 cards from 500

**Use 8, 9 and 11 riffles.** You need to be able to riffle 50 cards at a time,
count in fives and make room for up to 20 piles. Everyone can know the counts.
The guarantee covers **the first 100 cards together, in order** from any starting
deck. Stop there. The 400 cards underneath can still be predictable.

1. **Start with ten piles of 50.** Number their places 1 to 10. Riffle each 8 times.
2. **Make a new row of ten piles.** Take the first pile. Put its top five cards in
   the first new place, its next five in the second, and so on to the tenth.
   Repeat with the other nine piles, sliding each packet **under** the packets
   already there. Keep every packet in order. Check that the new piles each have 50.
3. **Riffle each new pile 9 times.** From each, take the top five for A, the next
   five for B and put the remaining 40 in reserve. Again, add each packet
   underneath the ones already there. A and B should each have 50.
4. **Riffle A and B separately 11 times each.** Put A on B and both on the reserve.
   Draw through A, then B.

| Target | Riffles per pile in the three stages | Total riffles | Joint TV at most | Alone | Five players |
|---|---|---:|---:|---:|---:|
| 1/10 | 8, 9, 11 | 192 | 0.091326 | 19 min 11 s | 12 min 24 s |
| 1/3 | 7, 8, 9 | 168 | 0.291106 | 17 min 59 s | 12 min 6 s |

These are **synthetic times** with independent GSR riffles and exact packet sizes.
Handling alone costs 575 seconds for 119 cuts, 119 stacks and 99 carries. At
three seconds per riffle, the stricter plan adds just 72 seconds for one player.
Both targets require at least 90 seconds for any single-player fixed script
at these prices. The resulting factors are at most 12.79 and 11.99 respectively.

[Paper proof and exact Python, outside Lean](planning/proof-strategies/2026-12-27-colored-draws.md).
The calculation treats A, B and the reserve as three destinations. It keeps
the dependence between A and B while ignoring the order within the reserve.

```bash
python3 -m experiments.human_shuffle.output_piles --unproved --n 500 --draws 100 \
    --epsilon 1/10 --profile examples/profiles/reference_constant_time.json --steps
```

**For smaller decks**, use the same rule with five places in each row.
The packet size in the table applies both when making the new row and when
taking cards for A and B. These examples also reach 1/10.

| Cards | Draws | Piles per row | Packet | Riffles per pile | Total riffles | Alone |
|---|---|---|---|---|---:|---:|
| 250 | 100 | 5 of 50 | 10 | 7, 9, 12 | 104 | 7 min 52 s |
| 200 | 80 | 5 of 40 | 8 | 7, 8, 12 | 99 | 7 min 37 s |

**With a trusted dealer and a fresh private random table**, allow up to 546 seconds.

1. Split into ten piles of 50. Riffle each 11 times.
2. Use the command below once per game. For each source take the indicated
   number of cards from the top for pile A, then for B, then put the rest
   in reserve. Skip zeroes. Keep packets in source order in each pile.
3. Riffle A and B separately 11 times each. Put A on B and both on the reserve.

That takes 132 riffles for joint TV at most 0.087839. The dealer needs
space for up to 13 piles. The guarantee includes the random choice of
table. Keep it private from players who know the starting deck. Reusing
it, rerolling awkward counts or exposing the table can spoil the guarantee.

```bash
python3 -m experiments.human_shuffle.output_piles --unproved --n 500 --draws 100 \
    --epsilon 1/10 --profile examples/profiles/private_count_table.json --sample-counts --steps
```

[Private table proof and exact Python, outside Lean](planning/proof-strategies/2026-12-27-pooled-draws.md#several-output-piles-with-a-private-count-table).

## Share the riffles

Add `--players 5 --handoff 2 --steps` to either ordered-draw command
above. Five people includes the dealer. The 2 seconds is an example for
passing one pile to a helper and getting it back. Everyone needs the
same capacity and timing profile. Give each person the assigned piles.
Keep the batches on a pile in order and return it to the same place.
Wait for all piles before doing any further cutting, moving or stacking.
Only the trusted dealer should see the private counts or packet transfers.

For the fixed counts, each person takes two piles in each of the first
two rounds. The dealer and one helper take A and B. At 1/10 the riffles
take 135 seconds in parallel. Add 34 seconds for 17 round trips and the
same 575 seconds of handling for **744 seconds** in all.

For the private-table routine, assign **two sources each**, then have
the dealer and one helper shuffle the two outputs. With the example
prices this takes at most **267 seconds**. The ten sources take 66
seconds in parallel and the outputs 33, plus nine round trips at two
seconds and at most 150 seconds for all original handling. Once five
people are involved, adding a sixth changes neither batch time here.

### How the time comparison works

**Paper proof and exact Python** in [schedule.py](../experiments/human_shuffle/schedule.py).
Riffles on disjoint piles commute. The joint law stays the same when
players use the same independent riffles. All other handling is serial,
including handoffs. Each pile in a batch stays with one player. This is a
comparison of assignments of the selected routine. It says nothing about
the fastest possible multi-person shuffle over all routines.

For each possible number d of delegated piles, pay d round trips. Among
n jobs the dealer needs at least the sum of the n−d shortest durations.
The helpers need at least the sum of the d shortest divided by the
number of helpers. Also take the overall average per player. Among the
i longest jobs, some player has at least i divided by the player count
rounded up, each lasting at least the i-th longest duration. Take the
largest of these lower bounds, add handoffs, then minimize over d.
An assignment with an idle dealer can always move a helper job to that
dealer without increasing time. For equal durations, distributing the
delegated jobs evenly is optimal for each d. For unequal durations
the scheduler tries several assignments and reports the lower bound too.
