# How the last riffles reduce the error of the middle ones

**Paper proof and exact Python.** These shorter scripts await Lean and
independent review. Use the same [two exact exchanges](../../how-to-shuffle.md#a-faster-five-pass-start-for-commander)
on 99 or 100 cards. Each count is per pile. All passes are independent
forward GSR riffles. Times use the reference prices.

| First | Middle | Last | Passes | TV at most, 99 | TV at most, 100 | Seconds |
|---:|---:|---:|---:|---:|---:|---:|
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
`three_phases_of_middle` recovers the full middle charge. Bounding
the surviving error numerically still uses the paper argument below.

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

    Z = max(J(t,u)/(t−1), J(u,t)/(u−1),
            C/(floor(t/2) floor(u/2))).

The Hilbert–Schmidt norm squared of T is the average square of its
kernel q(y⁻¹ z), or 1+C. The constant vector alone accounts for at
least one by Jensen. Restricting to inputs constant on the second
packet replaces the kernel by its average over that packet. Its
squared norm is 1+J(t,u). Removing constants leaves at most J(t,u).
Reversing both the input and output orders preserves the number of
inverse descents and exchanges the two packet roles.

For clarity, the divisors in Z come from the multiplicity of a
largest eigenvalue of the restricted T* T. Every eigenspace is
invariant under the corresponding packet translations. The trace
bounds the eigenvalue times that multiplicity.

* For one nonconstant, unsigned packet of size t ≥ 24 the dimension
  is at least t−1. Lean proves this already for t ≥ 17 in
  [packet_dimension](../../../Shufflemath/HumanTime/PacketDimension.lean).
  Apply [dim_big](../../../Shufflemath/HumanTime/BigSpaces.lean)
  after inversion to convert left translations to right translations.
  Take a = floor(sqrt(t−1)) and D = t−1. The condition `Roomy` follows
  from [overlap_le](../../../Shufflemath/HumanTime/Blocks.lean).
  For a < j ≤ t−2 put k = min(j,t−j). If k=j, C(2j,j)/(j+1)
  is at least j² ≥ t for j ≥ 5, by induction starting at 42.
  Otherwise C(t,k)/(k+1) ≥ t−1 by treating k=2 separately and using
  C(t,3)/(floor(t/2)+1) for k ≥ 3. The exceptional spaces in
  `dim_big` cause no loss. Constants and signs are absent. A
  nonconstant function of one card and its translates already span
  at least t−1 dimensions, since a linear relation among its t
  translates must have equal coefficients by exchanging two places.
  Multiplying by sign preserves dimension.
* For two nonconstant unsigned packets it suffices to use disjoint
  transpositions in each factor. The commuting involutions diagonalize
  simultaneously over the reals. Some product of two disjoint
  transpositions in the first factor acts nontrivially. Otherwise
  all transpositions act alike, since any two admit a common disjoint
  one, leaving only constants and signs in that factor. Its negative
  eigenspace is invariant under the second factor. By the same
  argument some double transposition in the second acts nontrivially
  there. Extend the two pairs to maximal lists of disjoint swaps and
  choose a common eigenvector negative on both double transpositions.
  Its individual signs in each list are mixed. Permuting the pairs
  independently produces at least floor(t/2) floor(u/2) distinct
  sign patterns and hence that many independent vectors.

### Numerical inputs without a permutation matrix

For W average q over both incoming packet orders. In the inverse
position list the two internal descent counts are independent
Eulerian counts. The boundary comparison adds zero or one. The GSR
likelihood decreases with descents. Averaging it in those two cases
gives an upper h and lower l valid for every output. This averaged
density has mean one, so W = 1 + (1−l)(h−1) suffices.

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

## Putting the two destinations together

Let R be the chi-square of the two independent middle orders against
uniform, and F the product of their two packet moments minus one.
These are respectively the average squared norm of f and the average
square of its constant component on each fiber. Removing signs
leaves the latter intact. With factors W₁,Z₁ and W₂,Z₂ from the
two destinations, orthogonality and the product of operator norms
bound the average squared output by

    V = W₁ W₂ F + max(W₁ Z₂, Z₁ W₂, Z₁ Z₂) (R−F).

Take L1 by Cauchy–Schwarz over sets and orders, restore the discarded
sign terms, divide by two for TV, and use the triangle inequality.
The full bound is **E + (sqrt(V)+B)/2**. All arithmetic is rational
with square roots rounded up. The two final pile types have W < 1.04
and Z < 0.016 at seven passes.

## Reproduce

~~~bash
PYTHONPATH=. python3 tests/test_packet_moments.py
python3 experiments/human_shuffle_plan.py --profile examples/profiles/reference_constant_time.json --n 100 --epsilon 1/10 --unproved --output instructions
~~~

The default still selects the Lean catalogue. The paper result at
1/10 has ratio 148/53 < 3 against the all-script Lean floor.
[Lower bounds with the same two swaps](2026-12-27-two-swap-floor.md)
still leave the minimum open.
