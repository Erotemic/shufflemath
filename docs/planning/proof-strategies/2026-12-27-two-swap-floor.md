# How short could two swaps be?

**Paper proof and exact Python.** Keep the [Commander cuts](../../how-to-shuffle.md#a-faster-five-pass-start-for-commander)
and vary all six riffle counts independently, including zero. Begin
with 50 cards in A. Both swaps put the top 25 of each pile together,
leaving the other cards together, A’s packet first each time. Finish
with A on B. Assume independent forward GSR riffles. The table gives
pass counts over the two piles combined.

| Size | Target | At least | Enough in Lean | Time interval for these steps |
|---|---|---:|---:|---:|
| 99 | 1/3 | 12 | 40 | 58–142 s |
| 100 | 1/3 | 12 | 40 | 58–142 s |
| 99 | 1/10 | 17 | 46 | 73–160 s |
| 100 | 1/10 | 18 | 46 | 76–160 s |

At 99 cards the lower bound for **matching** counts on both piles
rises to 18 at 1/10 because the total is even. Times assume three
seconds per pass and the fixed 22 seconds of handling. A routine
allowed to change the cuts or omit a physical handling step lies
outside this comparison. The Lean lower bound for **all** legal fixed
scripts with a limit of 50 remains 53 seconds.

## Why one total suffices

For a given total b there are exactly C(b+5,5) weak compositions into
six ordered batches. If a script with fewer passes worked, adding the
missing passes to the last batch would work too. That last random
permutation acts independently and preserves the uniform distribution,
so TV contracts. Thus it suffices to rule out every allocation at b.
There is no monotonicity assumption about adding middle passes.

## Exact integer exclusions

For a uniform permutation the position of a particular card is uniform
on n places. The positions of two specified cards are uniform over
n(n−1) ordered pairs of distinct places. Both statements also hold in
reverse, asking for the names at prescribed positions. Each of these
observations can only decrease TV.

[The checker](../../../dev/human_shuffle_planner/two_swap_floor.py)
uses [the one-card position kernel](../../../experiments/human_shuffle/projection.py)
and the [ordered-pair kernel](../../../dev/human_shuffle_planner/few_card_distance.py)
in integer count mode. To count one pass, fix two output places i < j.
Choose the two source bits there. Count zeros in the three intervening
regions of lengths i, j−i−1 and s−1−j. The three binomial coefficients
multiply to the number of words with those counts. At a zero, the
source index is the number of earlier zeros. At a one it is the total
number of zeros plus the number of earlier ones. This determines both
indices, including when the two cards come from the same packet.

Within one pile apply the joint kernel once per pass. In distinct
piles use the two independent one-card powers, acting on the two
coordinates separately. The swap just exchanges the middle two
packets of 25. Transposing each kernel and reversing the order of
operations exchanges the two observation directions.

All retained entries are integers in units of 1/D with D = 2^30.
At each product divide by D rounding down. The matrices are nonnegative,
so the resulting entries remain lower bounds. Every exact transition
is a mixture of permutation matrices and hence doubly stochastic.
Consequently integer row and column sums stay at most D and each dot
product is at most D², safely inside signed 64-bit arithmetic.
Counting words before scaling also fits, since s ≤ 50 here.

For a row with lower estimates r(z)/D and M possible observations,
the set of outcomes with M r(z) > D witnesses a TV of at least

    sum_z max(M r(z) − D, 0) / (M D).

A short row need never be normalized. All comparisons are strict
integer inequalities. The weakest witness found before stopping at
the first successful test for each allocation is recorded below.

| Size | Total | Allocations | Observations | Weakest bound |
|---|---:|---:|---|---:|
| 99 | 11 | 4,368 | single | 2216630663/6643777536 |
| 100 | 11 | 4,368 | single | 8952504181/26843545600 |
| 99 | 15 | 15,504 | single | 3543733627/35433480192 |
| 100 | 15 | 15,504 | single | 268555339/2684354560 |
| 99 | 16 | 20,349 | singles and pairs | 3543733627/35433480192 |
| 100 | 17 | 26,334 | singles and pairs | 2685278629/26843545600 |

The first two bounds exceed 1/3 and the other four exceed 1/10.
The code tries every single position if needed. It only needs selected
pairs near the ends of the two piles.

## A union test on three cards from two pair laws

At 99 cards and **17** passes, 72 allocations pass the single-card
tests at 1/10. Five pass the selected pairs. Two of these five can be
excluded using pair laws with one name in common.

Fix a card and write X for its position. For each x independently,
choose two distinct other cards Y and Z and two sets of positions F
and G outside x. Consider the event X=x and either Y lands in F or
Z lands in G. With M=n(n−1), its uniform probability is

    (|F| + |G|) / M − (|F| |G| − |F ∩ G|) / (M (n−2)).

The actual probability is at most the sum of the two actual pair
masses on F and G. For example, with rounded Y row r at x and
actual anchor probability p(x), its mass on F is at most

    sum_{y in F} r(y)/D + p(x) − sum_y r(y)/D.

The same holds for Z. Subtract both upper estimates from the uniform
probability. Apart from −2p(x), every term is computable. We may
maximize this expression separately for each x because different
anchor positions give disjoint events. On summing, subtract exactly
two since the anchor law has total mass one. This charges all rounding
loss even if the selected partners depend on x.

The checker takes F at several thresholds of the first pair’s
deficit. For a fixed F, include z in G when its deficit exceeds the
uniform overlap penalty (|F| − 1[z in F]) / (M (n−2)). This search
only needs a witness. The intermediate sums fit in signed 64 bits
even at the implementation limit of n = 124, since the bound
4 n²(n−1)(n−2) D is below 2^63.

The following three allocations survive these tests, grouped by
phase in A/B order. **Their full-deck TV remains unknown.**

- 5/4, 3/3, 1/1
- 5/5, 2/3, 1/1
- 5/5, 3/2, 1/1

A sharper necessary test could follow three cards jointly, avoiding
the union bound. [The upper calculation](2026-12-27-packet-moments.md)
does not decide which short routines fail.

## Reproduction

Run from the repository root with NumPy. SciPy speeds up sparse
products. The tests compare every pair in both directions to literal
forward shuffles on five and seven cards, and check downward rounding
separately on longer batches.

~~~bash
PYTHONPATH=. python3 tests/test_two_swap_floor.py
PYTHONPATH=. python3 dev/human_shuffle_planner/two_swap_floor.py
~~~
