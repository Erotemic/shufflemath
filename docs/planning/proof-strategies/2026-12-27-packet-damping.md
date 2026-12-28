# How the last riffles reduce the error of the middle ones

**Lean and independent exact Python.** Use the same [two exact exchanges](../../how-to-shuffle.md#a-faster-five-pass-start-for-commander)
on 99 or 100 cards. Each count is per pile. All passes are independent
forward GSR riffles. Times use the reference prices. The table gives
the exact Python estimates rounded up. The [Lean certificate for 37
passes](#the-37-pass-certificate-in-lean) uses slightly looser rounding.

| First | Middle | Last | Passes | TV at most, 99 | TV at most, 100 | Seconds |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | A 7, B 6 | 7 | 37 | 0.307546 | 0.318177 | 133 |
| 5 | 7 | 7 | 38 | 0.209885 | 0.213565 | 136 |
| 5 | 9 | 7 | 42 | 0.097892 | 0.099271 | 148 |

The [earlier calculation](2026-12-27-packet-moments.md) charges for
every detail of both middle orders. Many of those details are hard
to see after the final seven riffles. We keep the error in **which
cards crossed the cut**, and bound how much of the remaining error
in **order inside the packets** survives. All norms and expectations
below use normalized counting measure unless specified.

## What is being compared

Compare the physical script with the same script using two independent
uniform orders **only in the middle**. The same cards stay in each
pile during those two shuffles. The comparison script is within

    E = sqrt((X−1) (471/10^6 + 7331400/10^10)) / 2
    X = C(n,50) M(50,25,5) M(n−50,25,5) / (C(50,25) C(n−50,25))

of uniform by the argument of [swap_ends](../../../Shufflemath/HumanTime/TwoSwaps.lean)
and [ThreePhases](../../../Shufflemath/HumanTime/ThreePhases.lean).
Here M is the [packet second moment](2026-12-27-packet-moments.md).
Only the term comparing middle shuffles changes. The Lean theorem
`three_phases_after_last` allows exactly this comparison. Its corollary
`three_phases_of_middle` recovers the full middle charge.
The comparison below gives a smaller charge for the surviving error.

Fix any input to the middle. Let p be the density of its two independent
orders relative to uniform local orders. Under that reference, first
choose the four packet sets and then independently order each set
uniformly. Keep the sets as additional observations, even if the final
deck does not identify them. For fixed sets write y for the four
orders relative to arbitrary reference lists. The difference of the two
input densities is f(y) = p(y)−1. **Do not divide by the actual mass
of these sets.** The average of f on this fiber need not be zero.

Group the four packets by their two destinations. For one destination
let t,u be its incoming sizes, H the symmetric group on s=t+u slots,
and Y the subgroup permuting the two packets separately. Let q be the
density on H of the last riffles. Permutations send output slots to
input slots. The map from input densities on Y to output densities
on H is

    T h(z) = average over y in Y of h(y) q(y⁻¹ z).

Indeed the composition has order y times the last permutation.
The joint map is the tensor product of the two T's. Each is an L1
contraction by nonnegativity and unit mass of q. This analysis works
for every input to the middle, so we may average over the actual
first phase.

## Removing sign terms

On each packet use the orthogonal projection onto its permutation
sign, keeping other coordinates fixed. In a middle pile of size s
with a packet of t consecutive output slots this projection of p
has L1 norm, averaged over the sets too, at most

    S(s,t,r) = min(1, max density of r riffles on s
                     times product over 0 ≤ i < floor(t/2) of 2/(s−2i−1)).

Pair consecutive packet slots disjointly. If any pair contains
nonconsecutive input names in this pile, swap the first such pair.
The sign changes, the chosen pair stays the same, and no inverse
descent changes since the two slots are neighbors and their names
are not. All these terms cancel. Under uniform order, given the
earlier pairs, the second name in the next pair has at most two
qualifying values among s−2i−1. This proves the bound by multiplying
the conditional probabilities and the maximum likelihood, attained
at zero descents. The other independent pile has mean density one.
The constant in f has zero sign projection.

Apply the four complementary projections in sequence. These commute
and each has L1 norm at most two. By telescoping, the discarded part
costs at most B = S₁ + 2 S₂ + 4 S₃ + 8 S₄ in L1, using packet order
top then bottom within each middle pile, A before B. For the scripts
above B is below 10^−9. Orthogonal projection never increases L2.

## A bound for one final pile

Split the functions on each packet into constants, sign, and their
orthogonal complement. T intertwines left translations by Y, hence
also the uniform and signed averages over either factor. These are
orthogonal projections on both spaces. The four surviving input
blocks therefore have mutually orthogonal outputs.

Write W for an upper bound on the squared norm of T on constants.
Write J(t,u) for the chi-square against uniform of the final order
when **only the second incoming packet** is first ordered uniformly.
Let C be the chi-square of q. A squared norm bound on the three
remaining blocks together is

    K = C − J(t,u) − J(u,t) + W − 1
    Z = max(J(t,u)/(t−1), J(u,t)/(u−1), K/(max(t,u)−1)).

### The one-packet estimate in Lean

For s ≥ 17 take a packet weight d with zero average and zero signed
average. Let ι be any homomorphism embedding the packet action in
a larger pile. [packet_operator](../../../Shufflemath/HumanTime/PacketOperator.lean)
proves for every function Q on that pile

    ‖average_y d(y) Q(ι(y)⁻¹ z)‖₂² ≤ ‖d‖₂² ‖Q‖₂² / (s−1).

The input need not be a density. This follows by applying
[push_sq_le](../../../Shufflemath/HumanTime/ShuffleNorm.lean) and
`size_reorder`. The one-card contributions for d and its product with
sign are each bounded by the second moment divided by s−1 by
`split_one`. The remaining spaces have at least s−1 dimensions.
[PacketDimension](../../../Shufflemath/HumanTime/PacketDimension.lean)
proves the dimension bound for all nonzero translation-invariant
spaces without the constant and sign directions. Its estimate
`roomy_linear` for the higher degrees suffices here. Lean also proves
`packet_operator_avg`, which permits d to depend on an additional
index and the output to be translated by that index. Average the
squared norms of the slices on the right by Jensen.

### Applying it to two packets

Let P₁ and P₂ average input-name permutations separately in the
first and second packet of q. They are commuting orthogonal
projections. Thus ‖P₂ q‖₂² = 1 + J(t,u), and
‖P₁ q‖₂² = 1 + J(u,t). The second identity follows by reversing
both the input and output orders, preserving the number of inverse
descents. Write w = ‖P₁ P₂ q‖₂², so 1 ≤ w ≤ W.

* For an input varying only on the first packet, the average over
  the second replaces q by P₂ q. Centering on the first permits
  subtraction of P₁ P₂ q. The remaining squared norm is
  1 + J(t,u) − w ≤ J(t,u). Apply `packet_operator` and exchange
  packet roles for the other single-packet block.
* For an input centered separately on both packets, replace q by
  (I−P₁)(I−P₂) q. Every omitted term vanishes by averaging on one
  of the packets. The squared norm of this function equals
  1+C − (1+J(t,u)) − (1+J(u,t)) + w ≤ K.
  Now fix the order of the smaller packet and apply the one-packet
  estimate in the larger. The fixed permutation is a translation
  commuting with the larger packet. Averaging the results is
  exactly `packet_operator_avg`. Lean checks this third term in Z
  in [packetPair_sq](../../../Shufflemath/HumanTime/PacketInteraction.lean).
  It uses inverse output coordinates to reuse `mixPile`. The two
  packet actions need only commute. Put the larger packet on the
  inner index to get the displayed divisor.

[PacketBlocks](../../../Shufflemath/HumanTime/PacketBlocks.lean)
proves the combination for a single final pile in Lean. Write the
weight as mean + g(x) + f(y) + h(x,y), with f,g centered and h
centered in each coordinate. Theorems `packet_weight_sq` and
`packet_blocks_sq` give the exact sum of squared norms at the input
and output. With the one-packet signs removed, `packet_blocks_le`
uses the exact w (the squared norm of the averaged density) on the
mean and the maximum of
the three centered multipliers on the rest. Replacing that squared
norm by W in the positive terms and by one in the subtractions
gives the displayed estimate.

[PacketWeight](../../../Shufflemath/HumanTime/PacketWeight.lean)
constructs those four parts for any joint weight with zero sign
average along every row and column. In
[InputRates](../../../Shufflemath/HumanTime/InputRates.lean),
`Factors.apply` takes four rational inequalities as a certificate.
`factors_seven` in [InputRatesFifty](../../../Shufflemath/HumanTime/InputRatesFifty.lean)
checks them for both sizes with W = 1.04 and Z = 0.016.

### Numerical inputs without a permutation matrix

For W average q over both incoming packet orders. In the inverse
position list the two internal descent counts are independent
Eulerian counts. The boundary comparison adds zero or one. The GSR
likelihood decreases with descents. Averaging it in those two cases
gives an upper h and lower l valid for every output. This averaged
density has mean one, so W = min(1+C, 1 + (1−l)(h−1)) suffices
by orthogonal projection and the bound on its range.

[InputJoin](../../../Shufflemath/HumanTime/InputJoin.lean) proves
the range estimate in Lean for every nonempty pair of packets.
`join_descents` uses two changes of variable, one in each packet.
`between` applies the existing Eulerian sum twice. Averaging
(h−q)(q−l) ≥ 0 gives the second moment bound in `mix_both`.
The [two numerical checks](../../../Shufflemath/HumanTime/InputJoinFifty.lean)
give W < 1.04 for 25+25 and 25+24 after seven passes.

For J(t,u), fix the ordered positions of the first t names. Let i
count their descents and let b unused slots precede their last
position. If the u remaining positions in input-name order begin at
relative rank k and have j descents, the full count is
i+j+1[k < b]. Sum the integer GSR weights at those counts using
Eulerian numbers refined by the first rank. Deleting a first rank h
loses a descent exactly when the next rank after deletion is below h.
This proves the recurrence in [first_rank](../../../experiments/human_shuffle/packet_damping.py).

If the last rank in the first list is h, choose the slots of this
list in C(h+b,h) C(s−1−h−b,t−1−h) ways. Reversing the list changes
i to t−1−i and puts h first, so the same refined table counts it.
Square the summed weights for each first list, sum over those lists,
multiply by s!/(u! 2^(2rs)) for r final passes, and subtract one.
Indeed each list has u! completions with equal mass after averaging.
This is `one_packet_chi2`. Tests compare both packet calculations
with literal repeated forward riffles through six cards.

### Revealing positions in Lean

[InputRanks](../../../Shufflemath/HumanTime/InputRanks.lean) counts
the same observations in another order. Record the zero-based rank
of each position among the slots still available. If the last rank
was a, the next rank h creates a descent exactly when h < a.
Mathlib's `Perm.decomposeFin'` preserves the order of the other slots.
Starting with a = 0 omits a comparison at the beginning.

With n slots remaining and d descents so far, add the entries for
(n−1, h, d+1) for h < a and (n−1, h, d) for h ≥ a. At n = 0 use
the GSR word count for d. At n = u square the sum, since the two
orders agree through the first t names and complete independently.
Above that cut continue adding. Two prefix sums for each (n,d)
give every preceding rank in O(n) arithmetic operations. The whole
table takes O(s³) operations.

In [InputPacket](../../../Shufflemath/HumanTime/InputPacket.lean),
`mix_last` proves the normalization s!/(u! 2^(2rs)) against the
physical permutation average. For `mix_first`, reversing both lists
preserves descents by TauCeti's reversal identities. Both statements
include empty packets. The [kernel checks](../../../Shufflemath/HumanTime/InputFifty.lean)
give the following strict intervals after seven passes.

| Named t | Randomized u | J(t,u) |
|---:|---:|---:|
| 25 | 25 | (0.369, 0.370) |
| 25 | 24 | (0.352, 0.353) |
| 24 | 25 | (0.336, 0.337) |

### Two swaps in the final pile

Lean gives a second way to handle parity, entirely inside a final
pile. Write P for averaging against the sign of the first packet.
For two odd permutations A and B within that packet, P applied to

    q(p) − q(pA) − q(pB) + q(pAB)

is 4Pq. Suppose the absolute value of this difference times K is
at most the sum of the four likelihoods. Squaring, averaging and
using Cauchy–Schwarz gives K² ‖Pq‖² ≤ ‖q‖². This is
[`parity_difference`](../../../Shufflemath/HumanTime/PacketParity.lean).

For the position list, [swap entries 1 and 2, then 4 and 5](../../../Shufflemath/HumanTime/PacketSwapsParity.lean)
in one-based numbering. The two swaps affect disjoint comparisons.
Each changes the descent count by at most one, since an increase
inside the swapped pair can only decrease the two neighboring
comparisons. The four weights therefore cancel or give, up to sign,
the second difference w(d)−2w(d+1)+w(d+2). Their sum in the latter
case is w(d)+2w(d+1)+w(d+2). The [integer test](../../../Shufflemath/HumanTime/PacketCurvature.lean)
uses just s−2 inequalities for any packet of size at least six.
Reversal transports it to the last packet.

For both sizes after seven passes, the [Lean checks](../../../Shufflemath/HumanTime/ParityFifty.lean)
give K = 15 and ‖q‖² < 1.888. Thus ‖Pq‖² ≤ 0.009 on either packet.
The swaps in this calculation are changes of variable in a sum.
Players perform no extra moves.

To use this estimate, subtract the signed average times sign from
each row of the input weight. [RemoveParity](../../../Shufflemath/HumanTime/RemoveParity.lean)
proves that this subtracts exactly the orthogonal sign projection
from the output. If the coefficients are g(x), the omitted output
is an average of translates of Pq weighted by g. Its squared norm
is at most ‖g‖² ‖Pq‖² by Cauchy–Schwarz. The loss in squared input
norm is exactly ‖g‖² and the overall mean is unchanged.
Repeat for the columns. As long as both projected squared norms
are at most Z, restoring both signs still gives the same bound.
[`destination_seven`](../../../Shufflemath/HumanTime/PacketDestination.lean)
therefore holds for all real weights, including negative weights.
The Python planner uses the exact ratio of second differences
to the four-term sum and checks it against its own, tighter Z.

## Putting the two destinations together

Let R be the chi-square of the two independent middle orders against
uniform, and F the product of their two packet moments minus one.
These are respectively the average squared norm of f and the average
square of its constant component on each fiber. Removing signs
leaves the latter intact. With factors W₁,Z₁ and W₂,Z₂ from the
two destinations, orthogonality and the product of operator norms
bound the average squared output by

    V = W₁ W₂ F + max(W₁ Z₂, Z₁ W₂, Z₁ Z₂) (R−F).

[MomentTensor](../../../Shufflemath/HumanTime/MomentTensor.lean)
proves this for arbitrary finite kernels and correlated inputs.
If w is the input, average it in each coordinate. The sum of
the variances of the resulting two functions is at most the
variance of w. This follows by subtracting the row means before
applying Jensen to each column. Apply the single-kernel estimates
in succession and use that inequality on the two marginal terms.
For W ≥ Z ≥ 0 on each side the centered multiplier is the larger
of W₁ Z₂ and Z₁ W₂. [TwoDestinations](../../../Shufflemath/HumanTime/TwoDestinations.lean)
specializes the bound to the four incoming packets of Commander,
with squared multipliers 1.0816 and 0.01664.

[MiddleFifty](../../../Shufflemath/HumanTime/MiddleFifty.lean) and
[MomentBudget](../../../Shufflemath/HumanTime/MomentBudget.lean)
check the following rounded bounds in Lean for both sizes. The
second column includes the constant one in the full second moment.

| Middle passes | Full | Packet sets | Upper bound on sqrt(V)/2 |
|---:|---:|---:|---:|
| 7 | 1.888 | 1.021 | 0.149 |
| 9 | 1.0414 | 1.00123 | 0.032 |

[MomentTransport](../../../Shufflemath/HumanTime/MomentTransport.lean)
retains the full uniform middle order p as the auxiliary observation.
For packet orders y, replace p by p times the packet action. This
preserves the uniform measure for every fixed y. Averaging over y
now amounts to recording only the packet sets. [MiddleTransport](../../../Shufflemath/HumanTime/MiddleTransport.lean)
uses `ideal_mean` to identify this average with `folded` on each
source pile. Subtract the midpoint of the test's range to get the
factor 1/2 by Cauchy–Schwarz. This works for every initial order.

Take L1 by Cauchy–Schwarz over sets and orders, divide by two for
TV, and use the triangle inequality. For the Commander scripts the
full bound is **E + sqrt(V)/2**. If the sign check fails the
fallback is **E + (sqrt(V)+B)/2**. All arithmetic is rational
with square roots rounded up. The two final pile types have W < 1.04
and Z < 0.016 at seven passes.

## Physical scripts in Lean

[ExchangePackets](../../../Shufflemath/HumanTime/ExchangePackets.lean)
proves that the exchange transposes the two middle packet coordinates
and leaves the outer ones fixed. This holds for every legal exchange.
[FinalExchange](../../../Shufflemath/HumanTime/FinalExchange.lean)
uses this identity to transport the test through the forward GSR
batches. [DampedSwaps](../../../Shufflemath/HumanTime/DampedSwaps.lean)
adds at most 0.068 for the ends. The resulting bounds are 0.217
and 0.100. The table above uses tighter rational inputs in Python.
Lean checks both full scripts at their requested thresholds of
1/3 and 1/10, together with their actions and counts.

## Keeping the order in just one destination

**Lean and exact Python for 37 passes at 1/3.** Use five
passes on both piles, then seven on A and six on B, then seven on
both. All cuts are unchanged. The 38-pass version has identical counts
on both piles, which is convenient for two players. The table gives
the tighter exact Python estimates. Lean checks both orientations.
On 99 cards the catalogue includes both so the planner can give the
seventh pass to whichever pile is cheaper.

| Cards | Middle A / B | Middle TV charge | Total TV at most | Time alone |
|---|---|---:|---:|---:|
| 99 | 7 / 6 | 0.240654 | 0.307546 | 133 s |
| 99 | 6 / 7 | 0.246717 | 0.313609 | 133 s |
| 100 | either | 0.250300 | 0.318177 | 133 s |

All decimals are rounded up independently. The planner tries both
orientations to account for different prices at 49 and 50 cards.

### A moment for ordered draws

Write O(s,t,r) for the second moment of the likelihood of the
first t **output cards in order** after r passes on s cards. This
differs from randomizing one packet of the input before the passes.
Let p and q be maps from names to positions. The two prefixes agree
if the position labels agree on each name, labelling each position
below t by itself and the rest by one common label (zero-based).
There are (s−t)! completions of every prefix. Thus O is the probability
that two independent copies agree times C(s,t)t!. For the suffix
of length t the same formula holds by reversing both the names and
the positions. This preserves the inverse descent count.

[OrderedPacketMoment.lean](../../../Shufflemath/HumanTime/OrderedPacketMoment.lean)
proves the matching criterion, the fiber size and the collision formula
for every t ≤ s. To evaluate it efficiently, modify the
[run calculation](2026-12-27-packet-moments.md). For a run of length
k among m unused prefix slots, choose the positions once, then choose
the same order in both copies. The bivariate factor changes from
C(m,k)² A_k(x) A_k(y) to C(m,k) A_k(xy), where A_k counts permutations
by descents. Each descent enters both degrees. Suffix runs and the
forced descents between runs are unchanged. The old coefficient bound
still applies since the matching relation has only been restricted.
This recurrence is implemented by `packet_moment(..., ordered=True)`.

### Two marginal energies

Let R be the second moment of f = p−1 over all packet sets and
orders, F the corresponding moment after averaging both destination
orders, and A and B the moments after retaining respectively just the
first or just the second destination's orders. The sets are retained
throughout. The middle shuffles are independent. Consequently each
moment is a product of two second moments, minus one.

* For R use both full GSR likelihoods.
* For F use M for both sources, retaining just the sets.
* For A use O on the two prefixes going to A.
* For B use O on the two suffixes going to B.

For example, retaining the ordered prefix of a source already
determines both its packet sets. Its conditional density on that
observation is exactly the ordered-prefix likelihood. All four
subtractions use the fact that the averaged density has mean one.

Let (W,Z) and (V,Y) be the squared multipliers for the two final
piles on constants and on centred weights, including signs. Apply
the one-pile inequality first in A for each output of B. The term
with coefficient Z retains the entire input to B. The term with
coefficient W−Z averages out A. Apply the B inequality to each term.
[MomentBound.tensor_marginals](../../../Shufflemath/HumanTime/MomentTensor.lean)
proves the resulting inequality for every joint weight. Average over
the sets to get the squared bound

    Z (Y R + (V−Y) A) + (W−Z) (Y B + (V−Y) F).

In particular, the interaction R−A−B+F gets coefficient ZY. Only
a single destination's centred multiplier was guaranteed in the
previous estimate. Take half the upper square root and add the same
end error E as before. Lean now checks the shorter routine from the two actual exchanges.

### The 37-pass certificate in Lean

[SharedRuns](../../../Shufflemath/HumanTime/SharedRuns.lean) keeps two
sets of unused positions. Their visible positions agree exactly.
Their hidden positions may differ, provided their sizes match.
`shared_step` gives the two run factors above. Both counting rules
use the same `runWith` and `runLayers_eq`. The
[ordered table](../../../Shufflemath/HumanTime/OrderedPacketTable.lean)
checks the likelihood moment at every cut of any nonempty pile.

[OrderedFifty](../../../Shufflemath/HumanTime/OrderedFifty.lean)
evaluates the three needed pairs of pile and packet sizes, (50,25),
(49,25) and (49,24). The [output packet proof](../../../Shufflemath/HumanTime/OutputPacket.lean)
reverses both the names and positions for the suffix. These estimates
apply to actual forward riffles. The following are upper bounds on the
second moments before subtracting one.

| Source at reference prices | Passes | Full order | Ordered prefix | Ordered suffix | Sets |
|---|---:|---:|---:|---:|---:|
| A | 7 | 1.888 | 1.390 | 1.390 | 1.021 |
| B | 6 | 11.031 | 3.546 | 3.546 | 1.095 |

Use W = V = 1.04 and Z = Y = 0.016 in the inequality above.
[OrderedMiddle](../../../Shufflemath/HumanTime/OrderedMiddle.lean)
bounds the middle contribution by 0.254 and transports it across the
second exchange. Adding the same 0.068 from the ends gives 0.322.
`ordered_third` in [DampedSwaps](../../../Shufflemath/HumanTime/DampedSwaps.lean)
checks the steps and the 1/3 target on both decks. Each row holds
at both sizes. Interchanging the rows preserves all four products.
`ordered_either` checks both orientations, including the tally.
The smaller decimals
from the Python run use tighter intermediate rounding.

## Reproduce

~~~bash
PYTHONPATH=. python3 tests/test_packet_moments.py
python3 experiments/human_shuffle_plan.py --profile examples/profiles/reference_constant_time.json --n 100 --epsilon 1/10 --output instructions
~~~

The default selects the Lean catalogue. The time ratios against the
all-script Lean floor are 133/53 at 1/3 and 148/53 at 1/10.
[Lower bounds with the same two swaps](2026-12-27-two-swap-floor.md)
still leave the minimum open.
