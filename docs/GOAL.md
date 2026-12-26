# The goal of this repository

**This is the one canonical statement of what shufflemath is for.** If another
goal, contract, ledger or handoff disagrees with it, this one wins.

*Rewritten 2026-12-25 at the operator's direction.* The earlier version asked for a
provably fastest shuffle (gap 0) at up to 1000 cards. No method for that is known
here, so it gave no reachable next step. The question is the same; what counts as an
answer is now a proven factor. *2026-12-26, operator:* the targets of M1 are 3.5 and 4
(were 2 and 3), and M3 says what Lean has to confirm. *Later that day, operator:* 1/3 and 1/10 are
better thresholds than 1/100 and 1/1000. Seven riffles of 52 cards, the well-known advice, leave
0.334, so 1/3 is about that standard and 1/10 is stricter. The simplification and the presentation of
the repository are now part of the work (M6).

## What it is for (operator, 2026-12-26)

1. **First: practical advice that is proved.** Players of Commander (99 or 100 cards) and owners of big piles such as Cards Against Humanity (any
   number of cards) get one fixed routine, the same every time, with no phone or dice, and can say: this is proved, and this is how you
   should shuffle, because it beats anything you would think of.
2. **Second: interesting new mathematics**, where it turns up.

M1 to M6 below are the groundwork. What the advice still needs:

| # | Milestone | Done when |
|---|---|---|
| M7 | **Commander routine** | one routine that fits on an index card, for players who can riffle or mash the whole deck and for those who can only do half; Lean proves how random it is; other sizes from 51 to 98 follow from a small table |
| M8 | **Better than the habits** | Lean proves how far from random the usual ways leave the deck (counting into piles, seven riffles, one swap between halves), and that our routine is the shortest of its kind, next to the factor against every legal shuffle |
| M9 | **Big piles** | one rule for any number of cards, with a promise about **the cards that get drawn** instead of the order of the whole pile; first find out how much shuffling that takes |

Do not say "the best" or "better than anything" before it is proved; until then give the factor.

## The question

> A person has a deck of **N** cards, a **profile** (how long they take to cut,
> riffle, stack, and carry cards, and the largest pile they can riffle) and a
> threshold **epsilon**. What is a quick way to bring the whole deck within total
> variation distance epsilon of uniform, and how much faster could any other way be?

## The goal

> **For any deck size, hand size and timings, give a practical shuffle that is proven
> random enough, and prove that no legal shuffle is more than X times faster, with X
> as small as we can make it.**

L is a proven minimum time over *every* legal script, U is the time of a plan proven to
reach epsilon, and X = U/L. We are building a general theory: prefer theorems for all
N, hand sizes, prices (zero included) and epsilon. The headline decks are its examples.

## Definition of done

Current numbers are only in the [ledger](planning/human-time-planner-ledger.md).

| # | Milestone | Done when |
|---|---|---|
| M1 | **Good answers for real decks** | X <= 3.5 at N=52 and X <= 4 at N=99 and 100, at epsilon 1/3 and 1/10, reference profile, with plans and minimums proved in Lean |
| M2 | **General theorem** | Lean: for every N, hand size, epsilon and constant prices, a lower bound, a plan that reaches epsilon, and an explicit bound on their ratio, for any number of piles |
| M3 | **Trusted planner** | Python may search for a plan and print it, but Lean confirms **that very plan**: its steps, its time at the given prices and its distance from uniform, and the same for L. An answer without this is not given unless it is asked for by name, and then says so. For N = 52, 99, 100, 200, 500, 1000 and 503 (cap 47) |
| M4 | **Imperfect riffles** | L and U for riffles that fail and for clumpy riffles, reducing to the perfect case |
| M5 | **Usable** | the CLI takes (N, profile, epsilon) and prints the steps, a time breakdown, the TV bound, L, U, X and what backs each; one command regenerates the report |
| M6 | **Readable** | a newcomer can see from the README what is proved, and from one page which results formalize known mathematics (with the source) and which go beyond it; code that no result uses is gone or set apart |

- N = 200, 500, 1000 and 503 must have a proven L and U and a reported X. No size of X is required there.
- Exact optima (X = 1) are wanted only for tiny decks. N <= 6 is done; 7 and 8 are optional.
- The stricter thresholds 1/100 and 1/1000 stay in the tables, with X reported and no size required.
- X <= 2 at N=52 and X <= 3 at N=99 and 100 stay open as research.
- Out of scope unless the operator asks: gap 0 at N >= 52, and biased cuts or miscounts.

A paper proof with exact Python is a **result**, and may enter the headline table with
that label. It closes neither M1 nor M3: we do not assume that the Python has no bugs.

## Working rules

1. **One task at a time, small enough to finish.** Take the first open task under "Next
   steps" in the ledger. Before starting, write down which milestone it serves, what
   it should change and how you will check it.
2. **Progress is one of:** a smaller X, a more general theorem, a planner plan moved into
   Lean, or a wrong claim corrected. A new probe, note or ledger entry alone is not.
3. **Stuck means switch.** After three commits, or about half a day, with none of the above,
   write down exactly what blocks the task and take the next one.
4. **Be exact about evidence.** Say which of these a claim has: Lean, paper proof + exact
   Python, or floating point only. Floating point is a lead, never a bound. Lean theorems may not
   take the hard step as a hypothesis.
5. **Prefer structure to search**, and reuse what is proved before building something new.
6. **Report honestly.** Until M1 to M6 are all done, a handoff says **NOT COMPLETE**, gives
   L, U and X for the headline decks, and names the next task. Finishing a milestone is a good
   place to report, then go on to the next.
7. **Only the operator changes this goal.**

## Where to look

- Numbers, evidence and the task list: [ledger](planning/human-time-planner-ledger.md)
- Model and profile details: [specification](planning/goals/2026-12-15-human-time-optimal-shuffling.md)
  (where it demands exact optimality, this file replaces it)
- Original problem statement: [`docs/problem.md`](problem.md)
