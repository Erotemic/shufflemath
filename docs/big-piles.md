# How to shuffle a big pile (Cards Against Humanity and the like)

For [a few draws](#seven-or-25-draws-from-any-size-pile) from any number of cards, or a whole pile up to 1000 cards. For 51 to 100 cards see [how-to-shuffle.md](how-to-shuffle.md), which is much quicker.

## If you will use most of the pile

> **Shuffle the whole pile once. Then play game after game from the top and set used cards aside. Do not put them back until the pile runs out.**

The same bound covers everything drawn in all those games together (proved in Lean). You do not need to shuffle between games to keep that guarantee.
Putting used cards back changes the problem. If you will only use part of
the deck, see [short draws](#if-you-only-need-a-few-cards) or
[100 draws from 500](#if-you-need-100-cards-from-500).

All the numbers below assume independent Gilbert–Shannon–Reeds riffles and exact packet sizes. The times are examples for one person.

## Without fillers

For **every deck of 101 to 1000 cards** with a 50-card hand limit, you can
use the cards you have. This covers the whole deck. It has a
[paper proof and exact Python checks](planning/proof-strategies/2026-12-27-repeated-routes.md)
outside Lean. The [method with fillers](#the-one-shuffle) has Lean proofs
and can be quicker, especially for the biggest piles.

1. **Make nearly equal piles.** Divide the deck size by 50 and round up
   to get the number of piles. Make them as equal as possible with the
   larger piles first. Leave space for a second row of the same length.
2. **Riffle every pile 13 times** for TV at most 1/10, or **11 times**
   for 1/3. Use that same number throughout.
3. **Deal packets to the new row** using the counting rule below. Riffle
   every new pile. Repeat this step for the total number of deals in the
   table. Both rows have the same pile sizes in the same order each time.
4. **Stack the final piles in order** with the first on top.

| Cards | Packet deals in all | Times you riffle the whole row |
|---|---:|---:|
| 101 to 350 | 2 | 3 |
| 351 to 850 | 3 | 4 |
| 851 to 1000 | 4 | 5 |

**How to count the packets.** Divide each source size by the number of
destinations. That gives the base packet for each destination. Give out
the remainder by adding one card to each of the next few packets.
Start the extras at destination 1. Across sources, keep going where the
last extras left off, wrapping around to 1. Restart at 1 for each new deal.
Cut the packets from the top in destination order, 1 through the end,
with the extra cards already included. Slide each whole packet underneath
earlier packets at its destination. Keep all cards in order within each packet.

**Example with 503 cards.** Make eight piles of 46 and three of 45.
Each pile sends four to each of the eleven destinations. The first pile
adds one to destinations 1 and 2, the second adds one to 3 and 4,
and so on. Pile 6 adds one to 11 and 1. The last three sources each
have only one extra, going to 6, 7 and 8 respectively. After the deal
you should have eight piles of 46 and three of 45 again.

To print the packet table and check the price, run

```bash
python3 -m experiments.human_shuffle.even_piles --unproved --n 503 --epsilon 1/10 \
    --profile examples/profiles/reference_constant_time.json --simple
```

Omit `--simple` to search for a cheaper number of deals and riffles.
Add `--steps` for every cut and stack or `--players 5 --handoff 2` to
share the riffles. Here are single-player results of that search at
1/10, including all handling. The times are synthetic.

| Cards | Deals | Riffles per pile each time | Time alone | Lower bound | Factor at most |
|---|---:|---:|---:|---:|---:|
| 150 | 2 | 11 | 361 s | 82 s | 4.41 |
| 300 | 2 | 12 | 958 s | 211 s | 4.55 |
| 400 | 2 | 14 | 1582 s | 306 s | 5.17 |
| 503 | 3 | 12 | 3244 s | 412 s | 7.88 |

## The one shuffle

**With fillers, checked in Lean.** Use this when spare cards are available
and you want a plan with a machine-checked proof.

1. **Fill up** with blank or spare cards to 200 or 500 cards (or 100, or 1000). Shuffle them with the rest and skip them when they are drawn. They do no harm.
2. **Make piles of exactly 50** in a circle: 4 piles for 200 cards, 10 for 500.
3. **Riffle every pile.** Share this out among the players; it is most of the work.
4. **Share out around the circle.** Divide each pile into as many equal packets as there are piles. The top packet stays, the next goes to the next pile, the one after that to
   the pile after that, and so on. Each place stacks what it gets: its own packet on top, below it the one from the next pile, and so on around the circle.
5. Repeat 3 and 4 as the table says, end with riffles, and put the piles together.

| Cards | Packets | Riffles of each pile, round by round | Promise | Time alone |
|---|---|---|---|---|
| 200 | 12 or 13 cards | 10, share, 8, share, 9 | within 1/3 | 8 min |
| 500 | 5 cards | 11, share, 9, share, 9 | within 1/3 | 30 min |
| 500 | 5 cards | 15 on piles 1–6 and 14 on piles 7–10, share, 12, share, 12 | within 1/10 | 35 min |
| 1000 | [rows and columns](#a-grid-for-1000-cards) | seven rounds | within 1/3 | 1 h 47 min |

For 200 cards some packets have 12 cards and some 13; the planner prints which. The times are for one person at 3 seconds a riffle, 2 a cut, 2 a stack and 1 to carry
a packet. At 500 cards within 1/3 the riffles account for about 15 of the 30 minutes.
The lower bounds and factors compare single-person routines.

**Five players and 500 cards.** Give each person two piles. The dealer
takes piles 1 and 2. The other four take 3 and 7, 4 and 8, 5 and 9,
and 6 and 10. Riffle each pile separately and return it to its place.
Use the same assignments after each deal. At two seconds per pile
sent out and returned, the 24 round trips cost 48 seconds.

| Full-deck target | One player | Five players | Time saved |
|---|---:|---:|---:|
| 1/3 | 30 min 4 s | 19 min 16 s | 10 min 48 s |
| 1/10 | 34 min 52 s | 20 min 16 s | 14 min 36 s |

Lean checks the planner's assignments and elapsed times. The example
assumes everyone works at the same speed and the dealer handles all
cuts, moves and stacks. That handling alone takes 934 seconds.

```bash
python3 experiments/human_shuffle_plan.py --profile examples/profiles/reference_constant_time.json \
    --n 500 --epsilon 1/10 --output instructions --players 5 --handoff 2
```

Half an hour is long. But 500 cards last for five games of 100 draws, so it is about 6 minutes a game for one person.

**Why exchange packets across the table?** Imagine ten piles of 50. Pair
them off and let each pair swap cards and shuffle as long as it likes.
If the pairs stay fixed and you stack them in a fixed order, only 100
cards could end up on top. In a uniform deck the other 400 would come
up 80% of the time. That alone puts the routine at least 0.8 from uniform.
Send packets across pairs. Even if every riffle perfectly mixed its pile,
the cuts would still limit how many orders you could make. With hands of
50, the [count of possible orders](planning/proof-strategies/2026-12-27-cut-obstructions.md#how-many-orders-can-the-cuts-supply)
requires at least 44 cuts for 500 cards, 12 for 200, and 110 for 1000.
These minimums hold for any fixed routine at either full-deck target.
The routines above use more cuts.

### Two deals for 500 or 503 cards

For **500 cards**, the same two deals work at both thresholds. To go from
1/3 to 1/10, add 96 riffles in total and keep the five-card packets.
At the example prices that adds 288 seconds. A third deal alone would cost
449 seconds for 90 cuts, 90 stacks and 89 carries. To price the 1/10 plan
yourself, count **386 riffles, 189 cuts, 189 stacks and 178 carries**.
Use your time for a 50-card riffle and for cutting five-card packets.

For **503 cards with a 47-card limit**, the following plan is checked in Lean.
It uses a different packet table from the [example without fillers](#without-fillers).
Number the piles clockwise from 1 to 11. Put the first 46 cards in pile 1,
the next 46 in pile 2, and continue with 46 through pile 8. Put 45 in each
of piles 9–11.

On every deal send **four cards to every destination**, including the source
pile itself. Make the following packets five cards instead. These are destination
numbers. Always cut from the top starting with your own packet, then go clockwise.

| Source | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Five-card packets go to | 1, 2 | 1, 8 | 7, 8 | 6, 7 | 5, 6 | 4, 5 | 3, 4 | 2, 3 | 9 | 10 | 11 |

Stack at each destination with its own packet on top, then the packet from
the next source clockwise, and so on. Check for eight piles of 46 and three
of 45 before riffling again.

| Full-deck TV | Riffles of each pile, with a deal between batches | Time alone |
|---|---|---|
| 1/3 | 13 on piles 1–9 and 12 on 10–11, deal, 10, deal, 10 | 56 min 43 s |
| 1/10 | 12, deal, 11 on piles 1–9 and 10 on 10–11, deal, 10, deal, 10 | 77 min 2 s |

Finish with pile 1 on top, then pile 2, through pile 11 on the bottom.
These times use the [size-dependent example](../examples/profiles/size_dependent_example.json).
The printed steps specify the layout used to charge for carries.

```bash
python3 experiments/human_shuffle_plan.py --profile examples/profiles/size_dependent_example.json --n 503 --epsilon 1/3 --output instructions
```

## A grid for 1000 cards

**Lean checks these routines for the whole deck.** Make 20 piles of 50
in four rows of five, filling each row from left to right. For TV 1/10,
riffle each pile **13 times**. Then do a row deal, a column deal, a row
deal, a column deal, a row deal and a column deal. Riffle each pile
**11 times after each deal**, including the last.

* **Row deal.** In each row, cut every pile from the top into five packets
  of ten. Keep the first packet, send the next to the right, the next two
  places to the right, and so on, wrapping around.
* **Column deal.** In each column, cut every pile from the top into
  **13, 12, 13, 12**. Keep the first, send the others one, two and
  three places down respectively, wrapping around.
* **Collect in the same direction.** At each destination put its own
  packet on top. Below it put the packet received from the next pile
  to the right (or down), then the one from two places away, and so on.
  Every pile should again have 50. Keep each packet in order.

Finish by stacking the piles in their original grid order, top left first
and bottom right last. Two deals let every source pile contribute to
every destination. The repeated deals also randomize how many of its
cards reach each destination.

| Target | Riffles of each pile, with one deal between entries | Total passes | Alone | Five players |
|---|---|---:|---:|---:|
| 1/3 | 11, 10, 10*, 10, 10, 10, 10 | 1414 | 6406 s | 3237 s |
| 1/10 | 13, 11, 11, 11, 11, 11, 11 | 1580 | 6904 s | 3336 s |
| 1/1024 | 15, 13, 17, 17, 17, 17, 17, 12, 11 | 2720 | 11020 s | 4780 s |

At the starred entry riffle the first 14 piles ten times and the last six
nine times. The last row uses eight deals, again alternating rows and
columns. At constant prices where carrying a packet costs at most a cut
plus a stack, that routine takes at most 16 times the minimum for any
target from 1/1024 to 1/128. This factor compares single-player scripts. Times charge carries using
the model's single row of numbered slots. Your table layout may change the time.

**Five players including the dealer.** Each takes one column, riffles its
four piles separately and returns them to their places. Wait for everyone
before each deal. At 1/10 the riffles take 948 seconds in parallel. Add
2164 seconds for handling and two seconds per pile sent out and returned
(16 piles, seven times) for **55 minutes 36 seconds**. These assignments
reach the [scheduling lower bound](#how-the-time-comparison-works) at
all three targets with fixed handling and the same speed for everyone.
That timing comparison has a paper proof and exact Python checks.

The first two rows are [catalogue plans](../Shufflemath/HumanTime/Thousand.lean).
The last is [a separate Lean result](../Shufflemath/HumanTime/ThousandFactors.lean).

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
| 500 | 10 | 1 | 10 | 0.329094 | 6 min 55 s | 90 s |
| 500 | 7 | 2 | 12 | 0.099486 | 9 min 21 s | 98 s |
| 1000 | 7 | 2 | 14 | 0.091401 | 19 min 9 s | 204 s |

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

## Seven or 25 draws from any size pile

**With hands of 50, the same shuffle covers the first seven draws within
1/10 and the first 25 within 1/3.** Choose how many you need before
playing. Stop there. The guarantee includes the order of the cards.
It assumes exact counts and independent GSR riffles. The evidence is a
[paper proof with exact Python](planning/proof-strategies/2026-12-27-recursive-pools.md).

1. Cut the deck into two near-equal halves. Keep halving each pile bigger
   than 50. Keep track of which piles came from the same split.
2. Riffle each small pile **14 times**.
3. Undo the last split by taking the top **25** from each of the two
   piles, stacking the packets and riffling the result **14 times**.
   Set the unused cards aside. If a split was 25 and 26, take **24**
   from each instead. Work back up through all the splits in this way.
4. Use the top of the final packet. Stack the unused cards underneath.
   Never draw into that reserve on this guarantee.

If the original deck already fits in one hand, just do step 2. One card
needs no shuffle. Fourteen works up through 6,400 cards. Above that,
count the levels of riffles along the longest branch, including the first
and last piles. Use 15 riffles everywhere for 9 to 32 levels, 16 for 33
to 128, then add one each time the level limit quadruples. No fillers or
random counts are required.

### Faster choices when you know the size

For **seven draws from 2,000**, make four groups of ten piles of 50.
Riffle every pile **14 times**. Take five cards from each pile to make
one packet of 50 per group. Riffle each packet **14 times**. Combine
the four packets in pairs, taking 25 from each and riffling the result
**14 times**. Repeat with the last two packets and draw seven.

For **25 draws from 2,000**, start with eight groups of five piles of 50,
take **ten** per pile, and use **13** riffles throughout. Again combine
in pairs, taking 25 from each, until one packet remains. These timings
include collecting the reserves. At the reference prices, the plain rule
with 14 passes on 127 piles takes 6,153 seconds for 2,000 cards.
The wider groupings save over an hour for seven draws.

| Cards | Draws | Riffles | TV at most | Time | Minimum time bound |
|---:|---:|---:|---:|---:|---:|
| 500 | 25 | 169 | 0.318319 | 10 min | 90 s |
| 2,000 | 7 | 658 | 0.095024 | 39 min 13 s | 419 s |
| 2,000 | 25 | 715 | 0.309811 | 42 min 36 s | 380 s |

The 500-card row uses two groups of five piles of 50. Use the same
packets and counts as the 25-draw routine above. The reference prices
are synthetic. The lower bounds cover all fixed scripts for the same
draw target. To compare groupings or print all the cuts, run

```bash
python3 -m experiments.human_shuffle.draws --unproved --recursive \
    --profile examples/profiles/reference_constant_time.json \
    --n 2000 --draws 7 --epsilon 1/10 --steps
```

Use `--recursive 2` to keep the binary splits. The planner computes a
pass count for the supplied size and can use fewer than 14. Other hand
limits of at least four can be checked individually.

## Where it is proved

| Statement | Lean, in `Shufflemath/HumanTime/` |
|---|---|
| any pile up to 1000 cards, filled up: every question about the draws within 1/3 or 1/10 | `big_pile_third`, `big_pile_tenth` (`BigPile.lean`) |
| the two-deal routines for 500 and 503 cards | `FiveHundred.third_reached`, `FiveHundred.tenth_reached`, `FiveHundredThree.third_reached` |
| fillers do no harm | `Script.Plays.fair_filled`, `share_filled` (`Draws.lean`) |
| all games from one shuffle | `Script.Plays.fair_games` (`Draws.lean`) |
| cuts for any fixed choice of draws | `Script.Plays.allocation_cuts_by` (`DrawCuts.lean`) |
| minimum time for 100 ordered draws from 500 | `time_ge_draw_100` (`DrawTimes.lean`) |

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
| 1/10 | 8, 9, 11 | 192 | 0.091325 | 19 min 11 s | 12 min 24 s |
| 1/3 | 7, 8, 9 | 168 | 0.291104 | 17 min 59 s | 12 min 6 s |

**How many games will you play?** At 1/10, preparing just 100 cards saves
15 min 41 s compared with the 34 min 52 s full-deck routine. If you plan
to use more than 100 cards without replacement, shuffle the whole deck
once. You can then play five games of 100 draws by setting used cards
aside. The 1/10 guarantee covers all five games together. If the rules
require returning cards between games, prepare a fresh draw each time.

These are **synthetic times** with independent GSR riffles and exact packet sizes.
Handling alone costs 575 seconds for 119 cuts, 119 stacks and 99 carries. At
three seconds per riffle, the stricter plan adds just 72 seconds for one player.
**Lower bound in Lean.** If one person follows a fixed routine and finishes
with one deck, either target requires at least 18 passes and
[17 cuts with matching stacks](planning/proof-strategies/2026-12-27-cut-obstructions.md#how-many-orders-can-the-cuts-supply).
That costs at least 122 seconds. The two plans therefore take at most
9.44 and 8.85 times the fastest possible time at their respective targets.
The lower bound holds for any 100 distinct positions chosen in advance.
The times and guarantees for the two routines above cover the first 100.

**Upper bounds by [paper proof and exact Python](planning/proof-strategies/2026-12-27-colored-draws.md).**
The calculation treats A, B and the reserve as three destinations. It keeps
the dependence between A and B while ignoring the order within the reserve.
Lean checks the last riffles of A and B and
[how the four error bounds combine](planning/proof-strategies/2026-12-27-colored-draws.md#what-lean-checks).
The three earlier estimates for these particular deals still rely on the paper proof.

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

**Lean** proves that reordering the riffles within a batch leaves the
deck law unchanged (`perm_chance` in [Parallel.lean](../Shufflemath/HumanTime/Parallel.lean)).
The main planner also checks the printed schedule with `Parallel.valid`.
Players use independent riffles. All other handling is serial,
including handoffs. Each pile in a batch stays with one player. This is a
comparison of assignments of the selected routine. It says nothing about
the fastest possible multi-person shuffle over all routines.

**Paper proof and exact Python** cover the scheduling lower bound
in [schedule.py](../experiments/human_shuffle/schedule.py) and the
separate ordered-draw schedules. For each possible number d of
delegated piles, pay d round trips. Among
n jobs the dealer needs at least the sum of the n−d shortest durations.
The helpers need at least the sum of the d shortest divided by the
number of helpers. Also take the overall average per player. Among the
i longest jobs, some player has at least i divided by the player count
rounded up, each lasting at least the i-th longest duration. Take the
largest of these lower bounds. Since each player does whole jobs,
round the work up to a multiple of the greatest common time unit of
the jobs. Then add handoffs and minimize over d. For example, in the
starred grid phase, 194 passes over five players require at least 39
passes from someone. Giving each player a column achieves this.
An assignment with an idle dealer can always move a helper job to that
dealer without increasing time. For equal durations, distributing the
delegated jobs evenly is optimal for each d. For unequal durations
the scheduler tries several assignments and reports the lower bound too.
