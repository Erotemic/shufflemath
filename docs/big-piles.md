# How to shuffle a big pile (Cards Against Humanity and the like)

For any pile of up to 1000 cards. For 51 to 100 cards see [how-to-shuffle.md](how-to-shuffle.md), which is much quicker.

## The rule

> **Shuffle the whole pile once, properly. Then play game after game from the top and set used cards aside. Do not put them back until the pile runs out.**

Everything that is drawn in all those games together is as fair as the one shuffle was (proved in Lean). Shuffling between games gains nothing. If you put the used
cards back, you have to start again.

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
a packet. At 500 cards within 1/3 the riffles are 15 of the 30 minutes, so five people riffling at the same time save about 12.

Half an hour is long. But 500 cards last for five games of 100 draws, so it is about 6 minutes a game for one person.

## What the promise means

"Within 1/3": whatever you ask about the draws, such as who gets a certain card or whether two cards turn up together, the chance is at most 1/3 away from what it would be with
a perfectly shuffled pile, in any game. That is the worst case over all questions, by someone who knows how you shuffled and how the pile was sorted. It is about what seven
riffles leave of 52 cards (0.334).

## Can it be quicker?

- With riffles, counted cuts and stacking, one step after the other, nothing gets the *order* of 500 cards within 1/3 in less than 300 seconds (Lean). Our plan is within a factor of about 6.
- If only the first hundred cards matter, less is probably enough. A first estimate, not a proof, says about half the riffles for 100 draws from 500 cards. That would make
  one *game* cheaper, but the one-shuffle rule is better per game as soon as you play more than about two.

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
