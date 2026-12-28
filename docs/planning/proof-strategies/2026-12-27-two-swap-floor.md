# How short could two swaps be?

**Lower bounds by paper proof and exact Python.** The
[upper bounds are in Lean](2026-12-27-packet-damping.md#physical-scripts-in-lean).
Keep the [Commander cuts](../../how-to-shuffle.md#a-faster-five-pass-start-for-commander)
and vary all six riffle counts independently, including zero. Begin
with 50 cards in A. Both swaps put the top 25 of each pile together,
leaving the other cards together, A’s packet first each time. Finish
with A on B. Assume independent forward GSR riffles. The table gives
pass counts over the two piles combined.

| Size | Target | At least | Enough in Lean | Time interval |
|---|---|---:|---:|---:|
| 99 or 100 | 1/3 | 13 | 37 | 61–133 s |
| 99 or 100 | 1/10 | 20 | 42 | 82–148 s |

[Unequal middle batches](2026-12-27-packet-damping.md#keeping-the-order-in-just-one-destination)
save one pass at 1/3. Lean checks seven passes on A and six on B.

The bounds allow unequal counts on the two piles. Matching counts
require an even total, hence at least 14 passes at 1/3 and 20 at 1/10. Times assume three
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

## Three named cards together

[The three-card check](../../../dev/human_shuffle_planner/triple_positions.py)
follows the first and last cards of A and the last card of B. These
are names fixed **before** the shuffle. Under uniformity their three
final positions are uniform on n(n−1)(n−2) distinct ordered triples.
Here are the exact excesses over uniform on the selected sets of
triples for the remaining three allocations.

| First A/B | Middle A/B | Last A/B | TV at least |
|---|---|---|---:|
| 5/4 | 3/3 | 1/1 | 7820197040362299097/75684117637868027904 |
| 5/5 | 2/3 | 1/1 | 1255096207976178139/12040655078751731712 |
| 5/5 | 3/2 | 1/1 | 27648816121404178091/264894411732538097664 |

All three exceed 1/10. This completes the exclusion of all 26,334
allocations at 99 cards. [The upper calculation](2026-12-27-packet-damping.md)
still leaves a gap.

### One pass on any number of tracked positions

In a pile of s cards let f be the input joint mass on d named
positions. The binary word of a forward riffle sends output slot j
to input slot R(j), its zero-based rank when we stably sort the bits.
Thus the output mass at q is the average of f(R(q)), applying the
**same** permutation to every coordinate.

Build the stable ranks in order, leaving unprocessed slots in place.
After processing i slots with z zeros, the first z ranks hold zeros
and the next i−z hold ones. Processing a one leaves every rank alone.
Processing a zero moves rank i to z and shifts ranks z through i−1
up one. Call this permutation C(z,i). The remaining transformations
depend on the prefix only through i and z. Averaging over the next
fair bit gives the backwards recursion

    T(s,z)(q) = f(q)
    T(i,z)(q) = (T(i+1,z)(q) + T(i+1,z+1)(C(z,i)(q))) / 2.

The result is T(0,0). For fixed d this takes O(s^(d+2)) operations
and O(s^(d+1)) storage using two consecutive layers. At d=3 the full
transition matrix alone would have order s^6 entries.

Partition the joint mass by the pile of each name. In a mixed block
apply the pair kernel to the two names together and the independent
single kernel to the remaining name. At an exchange permute every
axis by the fixed packet swap. Repeated positions have mass zero.

Store mass in units of 1/H, with H = 2^50. Round each average down
and retain the previous lower kernels in units of 1/D. For a kernel
product with an H-scaled vector v, split v = B h + l with B = 2^25,
0 ≤ l < B. Exact downward division is possible using

    floor(K v / D) = floor((K h + floor(K l / B)) / (D / B)).

Both dot products are at most D B = 2^55 since each kernel row sums
to at most D. Every step preserves nonnegativity and underestimates
the exact entry, so the total remains at most H. Sum the entries
above uniform first, then subtract the uniform mass of that set
using arbitrary precision fractions.

## How many cards return to A?

Mark all 50 cards originally in A. Both new piles begin the middle
phase with exactly 25 marks at the top, whatever the first phase did.
After the second swap, the number of marks in A cannot change. Thus
its law depends **only on the two middle lengths**. The next two
necessary conditions hold even with arbitrarily long outer batches.

| Target | Necessary middle passes | TV floor if violated, 99 | 100 |
|---|---|---:|---:|
| 1/3 | At least one each and four in total | 0.387392 | 0.389397 |
| 1/10 | At least four each and nine in total | 0.113452 | 0.115746 |

The decimals round down. Passing this test says nothing about the
order within each pile. For example, four and five in the middle
pass the count test at 1/10 on both decks.

### A general formula for two prefixes

[The function `prefix_hits`](../../../experiments/human_shuffle/probability.py)
works with s cards, the first m marked, and t observed at the top.
After r riffles give the output positions independent digits from
0 to a−1 with a = 2^r. Stable ranks are input positions. If m is
positive, distinguish the unique digit at position i of rank m−1,
starting at zero. Suppose it has value v, with j marked positions on
its left and k = m−1−j on its right. Fix which positions these are.
The word count is

    (v+1)^j (a−1−v)^(i−j) v^k (a−v)^(s−1−i−k).

Earlier ties count as marks and later ties do not. Choose the j and k
positions with binomials, separating positions inside and outside
the first t and including the distinguished position if i < t.
These mutually exclusive cases exhaust all words. Summing over v
only requires the first min(s,a) evaluations. Indeed the polynomial
has degree below s. In the Newton basis the coefficient of C(v,h)
is the h-th forward difference at zero. Its basis sum is C(a,h+1).

[The checker](../../../dev/human_shuffle_planner/middle_batches.py)
convolves the two independent count laws for m = t = 25. At
uniformity the probability of j returning cards is

    C(50,j) C(n−50,50−j) / C(n,50).

Compute TV directly. For each forbidden short batch, check the other
length from zero through eleven. For any larger length substitute a
uniform pile, then subtract its full-order TV after twelve passes
by the triangle inequality and contraction. This uses the Eulerian
formula in `joint_tv` with the other pile empty. Finally check the
few pairs with both individual minimums met and too small a total.

### Eighteen passes cannot work at 1/10

At each size the checker starts with all C(23,5) = 33,649 allocations.
It stops at the first successful test. The three-card test uses the
same names as above, taking the last name of B at the given size.

| Size | Return count | One card | Pair | Triple | Weakest triple witness |
|---|---:|---:|---:|---:|---:|
| 99 | 30,932 | 2,654 | 56 | 7 | 57321982227988618807/529788823465076195328 |
| 100 | 30,932 | 2,647 | 66 | 4 | 209187718318476031/1896437655588044800 |

Both fractions exceed 1/10. The implications for total passes again
use contraction of the last batch. No other split or swap is covered.

## Where the position tests stop

The next two totals already contain examples that none of the
individual observations in `exclude_eighteen` can exclude, even
with perfect arithmetic. Each number below is an **upper bound for
one projection** rounded up. The single and pair columns give
maxima over individual tests. No upper bound on the full deck
follows.

| Size | Batches in A/B order | Return count | Any single | Selected pairs | Selected triple |
|---|---|---:|---:|---:|---:|
| 99 | 2/2, 3/3, 1/1 | 0.245 | 0.214 | 0.288 | 0.298 |
| 100 | 2/2, 3/3, 1/1 | 0.244 | 0.218 | 0.293 | 0.302 |
| 99 | 2/2, 5/5, 2/3 | 0.064 | 0.062 | 0.084 | 0.094 |
| 100 | 2/2, 5/5, 2/3 | 0.064 | 0.065 | 0.088 | 0.097 |

For a retained row r of total mass at most one, let L be its excess
above uniform. Each entry of the true row p is at least that of r.
Increasing r to p increases the sum of positive excesses by at most
the mass added. Hence the true projected TV lies between L and
L + 1 − sum(r). This proves the ceilings, including the cost of
downward rounding. The same argument works for any finite uniform
observation and permits zero padding for impossible tuples.

The first two rows block a proof by these tests that 13 passes are
necessary at 1/3. The last two block a proof that 20 are necessary
at 1/10. A joint event involving more of the order, or even a
different triple, might still exclude these allocations.

## Combining positions into one score

[The score checker](../../../dev/human_shuffle_planner/position_score.py)
uses the same pair kernel to study the whole deck. Group the names into
colours and give each (position i, colour a) an integer weight w(i,a).
Let S be the sum of the weights in the final deck. Write P for the
script and Q for a uniform permutation. For any integer h and d > 0,

    d² TV(P,Q) ≥ E_Q min(d², (S−h)²) − E_P (S−h)².

Indeed the clipped square lies in [0,d²], and removing its cap only
increases the expectation subtracted on the right. This uses no
independence between positions. It works with any real score and
any two laws.

To upper bound the last expectation, subtract integers summing to h
from the rows of w. Call the resulting matrix v. Expand the square.
For every ordered pair of positions i,j we need the expectation of
v(i,a)v(j,b) under the joint colour law. Start the pair calculation
with an indicator on two sets of names, zero on the diagonal. Each
kernel is doubly stochastic, so the transported entries are still
between zero and one. Downward rounding supplies a lower mass
for every colour pair. For i=j use the one-card law. In each block
multiply the retained masses by the signed products, then charge all
missing mass at max_a |v(i,a)| max_b |v(j,b)|. This upper bounds the
answer even for negative weights. With at most 124 positions and
|v| ≤ 512, the absolute sum before rescaling is at most
124² · 512² · 2^30 < 2^63.

For Q all colour words of the prescribed multiplicities are equally
likely. Expand the product over positions i of

    sum_a x_a z^w(i,a).

Take the coefficient of the assigned powers of x. The coefficient of
each z^s counts words of score s. Subtract each row minimum before
expanding and restore the sum at the end. At each step the number of
positions used determines one colour count. Store the others, keeping
the polynomial in z as an integer whose base exceeds the total number
of full words. Each partial word of given counts can be completed by
appending the remaining colours in fixed order. That injection proves
there is no carry between scores.

Floating point proposes groups by similarity of position profiles and
weights from the difference in means and a regularized covariance matrix.
The exact integer check works for any partition and integer weights.
The following minima are rounded down to millionths among the cases
that needed the score. Each row covers all C(17,5) = 6,188 allocations.

| Size | Return count | One card | Pair | Score | Weakest score bound |
|---|---:|---:|---:|---:|---:|
| 99 | 3,911 | 2,239 | 30 | 8 | 0.340554 |
| 100 | 3,911 | 2,259 | 11 | 7 | 0.345491 |

Both minima occur at 2/2, 3/3, 1/1. Six colours suffice there and
five for the remaining cases. This raises the minimum at 1/3 to at
least 13 passes. For 2/2, 5/5, 2/3 at 1/10, the same method gives
at least 0.116247 and 0.118257 respectively. It excludes all four
examples where the individual tests above stop.

## Four overlapping triples

[The combined checker](../../../dev/human_shuffle_planner/triple_cover.py)
uses the first and last card of each initial pile, numbered 0, 49,
50 and n−1. For each of these four names assign the final positions
to eight bins. The bins may differ between names. For each j, omit
name j and let T_j be a table of integers indexed by the bins of
the three remaining names, in order. Define

    F(x₀,x₁,x₂,x₃) = ∑_j T_j(x with coordinate j omitted).

The expectations of the four terms use only three-name marginals.
Their dependence matters when bounding the range. Enumerate all
8⁴ tuples of bins and set w = max F − min F. Even tuples that cannot
occur may be included. Then

    w TV(P,Q) ≥ E_P F − E_Q F.

For w > 0 this is the test (F − min F)/w. Subtract the minimum from
each individual table first. This preserves the range and the
difference in expectations. The resulting entries are nonnegative,
so the integer lower masses of the triple calculation give a lower
bound on E_P F. Count distinct ordered triples of positions for Q.
The exact denominator per triple is n(n−1)(n−2).

A linear program proposes four tables whose sum lies in [0,1]
and whose mean difference is large. It uses one constraint in each
direction per bin tuple. Multiply its solution by a million and round.
The certificate recomputes the range and expectations with integers.
It relies on neither feasibility nor optimality of the numerical
solution. Bin counts and lower masses sum to at most 124³ and 2^50
respectively per triple, so their aggregation fits in int64. The
verifier caps the absolute table entries at 10^9. Expectation products
use arbitrary precision integers.

### Nineteen passes cannot work at 1/10

Check all C(24,5) = 42,504 allocations per deck. After the count,
one-card and pair tests, try the score and then the triples with
names 0, i, n−1 for i = 49 and 50. Apply the combined test to the
remaining cases. Counts stop at the first successful exclusion.

| Size | Return count | One card | Pair | Score | Triple | Combined |
|---|---:|---:|---:|---:|---:|---:|
| 99 | 38,500 | 3,823 | 114 | 49 | 16 | 2 |
| 100 | 38,500 | 3,800 | 146 | 38 | 18 | 2 |

Both sizes need the combined test for 4/4, 4/5, 1/1 and
4/4, 5/4, 1/1. Its bounds exceed 0.10015 at 99 cards and
0.10048 at 100. Padding the last batch rules out every shorter
routine with these same two swaps.

## What two separate marginals can prove

Suppose we know the entire law of C, the number of original A cards
back in A, and the entire law of Z, the ordered positions of cards
0, 49 and n−1. How far from uniform must a deck with these two
marginals be? Minimize over **all deck laws** having those same
marginals. The [flow calculation](../../../dev/human_shuffle_planner/marginal_flow.py)
brackets that minimum. Each interval is rounded outwards.

| Size | Passes | Lower | Upper |
|---|---|---:|---:|
| 99 | 2/2, 3/3, 1/2 | 0.272989 | 0.273290 |
| 100 | 2/2, 3/3, 1/2 | 0.278255 | 0.278556 |
| 99 | 4/4, 5/5, 1/1 | 0.091023 | 0.091281 |
| 100 | 4/4, 5/5, 1/1 | 0.091101 | 0.091364 |

Only the lower endpoint carries over to the script. For instance,
the two exact marginals together at 99 cards and 13 passes admit
a deck law within 0.274 of uniform. To exclude this allocation at
1/3 we need information beyond those two marginals. The actual
dependence between the count and the three positions could help.

### Bounding the least distance

Write a and b for the actual marginals and Q for the uniform deck's
joint law on (C,Z). For any row set S and column set J the probability
of their intersection is at least a(S)+b(J)−1. Subtract Q(S,J) to
get a lower bound on TV. For fixed S, include columns whose available
lower mass exceeds their uniform mass on S. The flow's residual cut
proposes S. This bound holds for any choice of S and J.

For the upper endpoint, keep the actual joint masses in rows where
some column is impossible. Write δ for their total. On the remaining
rows, find nonnegative F bounded entrywise by Q, with row sums at
most a and column sums at most b. Subtract the kept rows' column
masses from b. If F now exceeds any column budget, trim that column
to fit. This costs at most δ in total. Fill the residual row and
column demands by their product divided by their common sum, doing
nothing if it is zero. Every such cell is possible. The resulting
joint law matches a and b and shares at least sum(F)−δ with Q.
Draw a uniform permutation within each chosen cell. This preserves
both marginals and the TV distance, at most 1−sum(F)+δ.

For d tracked cards, each distinct tuple z has uniform mass (n−d)!/n!.
Conditional on z, choose slots for the remaining original A names uniformly among
the n−d unused slots. Thus the conditional return histogram is
hypergeometric shifted by the known returns. It depends only on
which side of the cut each tracked card occupies. Group tuples by
those sides and by the integer quotient of their lower masses by
⌈2⁵⁰ / (1024 times the number of tuples)⌉, capped at 1024.
For the lower bound add up the retained masses in a group.
For the upper bound use its cardinality times the smallest retained
mass. Any flow into this group can then be shared equally among its
tuples. The program rounds capacities down to units of 2⁻³⁰ and
checks the proposed flow with integer inequalities. Neither endpoint
requires the solver to be optimal.

## Choosing a card after counting returns

Compute the joint law of the return count C and the position of
any one named card. After seeing C, choose which name to locate
or which position to inspect. The observer sees a finished shuffle
and the original labels. The player performing the routine still
follows fixed steps face down.

### One pile

The [prefix and position kernel](../../../experiments/human_shuffle/prefix_positions.py)
refines the [prefix formula](#a-general-formula-for-two-prefixes).
Use its notation and hold the distinguished slot i and digit v
fixed. Remove that slot from the list of marked slots. The remaining
j+k slots in position order have alphabet sizes v+1 for the first
j and v for the last k. Write these sizes as Aₗ. To find the input
rank of a particular slot h, give it digit x and form

    ∏_{l<h} (Aₗ−x−1 + (x+1) z)  ∏_{l>h} (Aₗ−x + x z).

The coefficient at degree b counts assignments in which exactly b
slots precede h in the stable sort. Sum over 0 ≤ x < Aₕ. The missing
distinguished slot always has rank m−1. Multiply by the number of
assignments to the unmarked slots from the prefix formula and sum
over v. Each coefficient before summing over x has degree at most
m−2 in x and v together. The power sum adds at most one degree,
so after multiplication by the unmarked factors the degree in v
is at most s−1. Thus the same Newton weights give the exact sum
even for very large alphabets.

The cut and the distinguished slot divide the remaining positions
into at most three intervals. For a given hit count the number of
marks in each interval is fixed. In an interval of length L with
d marks, the number of choices placing the b-th mark at offset u
is C(u,b) C(L−1−u,d−1−b), with indices starting at zero. Multiply by
the unrestricted choices in the other intervals. This places each
rank count in the correct output row. The implementation evaluates
the rank polynomial at base 2^(sr+1). Every final coefficient counts
at most 2^(sr) words, so the digits recover the counts without carry.

To count unmarked names, reverse input and output order and complement
every digit. Stable ranks reverse, and c hits become s−m−t+c in the
two complementary prefixes. Summing over c recovers the single-card
matrix. Every row and column at a given c sums to its prefix count.
The tests also compare every entry to literal small-deck shuffles.

### Two swaps

The [script calculation](../../../dev/human_shuffle_planner/return_positions.py)
convolves the two middle kernels. For each tagged pile use the full
matrix on that side and the scalar hit count on the other. The two
exchanges permute the rows and columns. The initial and final
one-card kernels multiply on opposite sides of each matrix since
neither batch changes the return count.

At uniformity and given C=c, the four blocks contain c, 50−c,
50−c and n−100+c cards. Each entry within a block has conditional
probability equal to its count divided by the block area. Multiply
by the hypergeometric probability of c. For each c, subtract those
joint probabilities from the actual ones. The largest positive
excess summed along one row or one column gives the best event
using the selected position or name. Add over the disjoint count
outcomes. These are exact TVs for the indicated observation schemes,
rounded down to millionths.

| Size | Passes | Choose a position | Choose a name | Either |
|---|---|---:|---:|---:|
| 99 | 2/2, 3/3, 1/2 | 0.264770 | 0.300501 | 0.300501 |
| 100 | 2/2, 3/3, 1/2 | 0.266207 | 0.303410 | 0.303410 |
| 99 | 4/4, 5/5, 1/1 | 0.068877 | 0.083555 | 0.083555 |
| 100 | 4/4, 5/5, 1/1 | 0.068437 | 0.082575 | 0.082575 |

At 13 passes the adaptive observation proves more than the separate
count and triple laws can prove. At 20 passes the separate triple
test is stronger. Neither comparison excludes these allocations.

## What Lean checks

[ObservationBounds.lean](../../../Shufflemath/HumanTime/ObservationBounds.lean)
proves the statistical inequalities for arbitrary finite observations
of a single outcome. The theorem `pair_score` charges missing mass in
every pair, including the diagonal, and applies `clipped_loss` to the
sum of the centred scores. The theorem `overlapping_tests` combines
nonnegative marginal tests using the width of their sum. Both use
the library's finite expectation and TV results. The computation of
the masses, uniform histograms, table ranges and allocation sweeps
remains a paper proof with exact Python.

[Marginals.lean](../../../Shufflemath/Marginals.lean) proves the two
inequalities for separate observations. `Table.rectangle_bound` allows
fractional row and column selections. `Table.matching_marginals` trims
columns, fills the deficits and proves the shared mass bound even with
forbidden cells. `Dist.match_observations` lifts this construction to
the original sample space by reweighting each fiber. These results
apply to arbitrary finite reference laws. The four numerical intervals
above still use exact Python for the histograms and flow certificates.

## Reproduction

Run from the repository root with NumPy. SciPy speeds up sparse
products and supplies the optimizers for the triple and flow tests. The tests compare every pair in both directions to literal
forward shuffles on five and seven cards. They also check the stable
rank recursion on one to three axes, the full three-card calculation
on small decks and downward rounding on longer batches.

~~~bash
PYTHONPATH=. python3 tests/test_probability_api.py
PYTHONPATH=. python3 tests/test_two_swap_floor.py
PYTHONPATH=. python3 dev/human_shuffle_planner/two_swap_floor.py
PYTHONPATH=. python3 dev/human_shuffle_planner/triple_positions.py
PYTHONPATH=. python3 dev/human_shuffle_planner/middle_batches.py
PYTHONPATH=. python3 dev/human_shuffle_planner/position_score.py
PYTHONPATH=. python3 dev/human_shuffle_planner/triple_cover.py
PYTHONPATH=. python3 dev/human_shuffle_planner/marginal_flow.py
PYTHONPATH=. python3 dev/human_shuffle_planner/return_positions.py
~~~

Reproduce the limits of the individual tests from the repository root.

~~~python
from math import ceil
from dev.human_shuffle_planner.middle_batches import observation_ceilings

for n in (99, 100):
    for batches in [(2, 2, 3, 3, 1, 1), (2, 2, 5, 5, 2, 3)]:
        print(n, batches, [ceil(1000*x) for x in observation_ceilings(n, batches)])
~~~
