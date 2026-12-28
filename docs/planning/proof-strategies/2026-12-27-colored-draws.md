# Two balanced routes for an ordered part of a deck

**Paper proof and exact Python for the physical routines. Lean checks the
pair projection in section 1, the two final batches of GSR riffles, the conditional error bound in section 5
and its final arithmetic.**
[Certificate](../../../experiments/human_shuffle/colored_draws.py),
[physical planner](../../../experiments/human_shuffle/output_piles.py),
[independent finite checks](../../../tests/test_colored_draws.py),
[player instructions](../../big-piles.md#if-you-need-100-cards-from-500).
All cuts are counted, the original order is arbitrary, and the only randomness
comes from independent forward binary GSR riffles.

## The result

Write \(s=pc,\ N=ps\). Use \(p\) source piles of \(s\) cards.
Riffle each \(a\) times. Deal each into \(p\) packets of \(c\), stacking
packet \(j\) from every source into middle pile \(j\), in source order.
Riffle each middle pile \(b\) times. Send \(c\) from each to each of
\(o=1\) or \(2\) outputs, where \(o<p\). Stack the rest underneath as
a reserve. Riffle each output \(d\) times. Keep the middle piles in
the same order when assembling each output.

For \(N=500,\ s=50,\ c=5,\ o=2\) this gives the following guarantees.
The observable is **all 100 distinct named cards in order**, compared
with drawing without replacement from the whole deck. Every shorter
prefix inherits the same bound by projection.

| \(a,b,d\) | Riffles | Ideal TV bound | Finite error bound | Total TV bound |
|---|---:|---:|---:|---:|
| 7, 8, 9 | 168 | 0.029420 | 0.261685 | 0.291104 |
| 8, 9, 11 | 192 | 0.029420 | 0.061905 | 0.091325 |

All displayed bounds round up. The [earlier projection](2026-12-27-pooled-draws.md#a-fixed-routine-from-any-full-deck-script)
charges for mixing ten separate sets, even though eight are discarded.
We charge for just three colors here. We also use the fact that a
permutation error inside a source cannot alter its total contribution
to any color. The two outputs need not be independent.

## 1. Ideal local shuffles

First replace all batches by independent uniform permutations within
their piles. The middle deal to the reserve is equivalent for this
observation to forming \(p\) outputs of size \(s\) and forgetting the
distinction between the last \(p-o\). Given the observed sets, final
order is uniform. We bound chi-square divergence for these sets.

Use the notation and marked-card trace identity of the
[trace certificate](2026-12-22-plancherel-routing-certificate.md)
and [its sharpening](2026-12-24-sharper-chain.md). For the constant
table of cell size \(c\), one ideal route \(P\) acts on allocations of
named cards to \(p\) equal piles. The matrix is symmetric. The two-route
operator is \(P^2\), followed by projection onto the recorded colors.
All starting allocations are equivalent by relabeling. Therefore its
squared Hilbert–Schmidt norm off the constants is exactly the chi-square
divergence from uniform for each start. All operator norms in this
argument use uniform probability on the corresponding allocations.

### The part detected by two cards

The one-card component is zero because every source sends the same
fraction to every destination. For two marked cards the next pair of
piles depends only on whether the cards are now together. If together
their chance of remaining together is \((c-1)/(s-1)\), otherwise
\(c/s\). Center the together indicator at \(u=(s-1)/(N-1)\).
This gives the only nonzero direction on the nonconstant two-marked
chain, with eigenvalue \(\lambda=(c-1)/(s-1)-c/s\).
It is symmetric in the marks with zero one-mark component, hence in
shape \((N-2,2)\) of dimension \(N(N-3)/2\). In particular the
antisymmetric degree-two component is zero.

Projection onto recorded colors replaces the indicator by its
conditional expectation. This is one on a common observed pile, zero
on different colors and \((s-1)/(r-1)\) when both cards are in the
reserve of size \(r=N-os\). Its second moment is

\[
 v=\frac{os(s-1)+r(r-1)((s-1)/(r-1))^2}{N(N-1)}.
\]

Thus the retained fraction of its squared norm is
\((v-u^2)/(u(1-u))\). The degree-two contribution is exactly

\[
 B_2=\frac{N(N-3)}2\,\lambda^4\frac{v-u^2}{u(1-u)}.
\]

This projection is on **output** piles only. Averaging the source
identities as well would change the problem.

[PairProjection.lean](../../../Shufflemath/HumanTime/PairProjection.lean)
checks the conditional expectation against any test of the recorded group
of **every** card. Fix the first marked card's position. Exchanging the
second mark with each other name in its recorded group leaves the test
unchanged. Among the other positions in that group exactly \(s-1\) share
the first mark's fine pile, provided the marks have the same recorded
group. This proves the prediction, even with that extra position known.

More generally let group \(i\) contain \(g_i\) fine piles. Multiplying
the prediction by itself and using it as the test gives
\(v = u\sum_i (g_i/p)(s-1)/(sg_i-1)\). In the example \((1,1,8)\),
`merge` and `retained_100_of_500` give **569/2565** of the original
variance, about 22.18%. This is a fraction of one centered statistic's
variance. The eigenvalue, multiplicity and passage to the full divergence
above still rely on the paper argument.

### The remaining degrees, with integer bounds

Projection cannot increase the norm on any higher degree since the
projection commutes with relabeling. Apply the [repeated-table
bound](2026-12-27-repeated-routes.md#repeated-tables-with-arbitrary-matching-margins)
with \(R=2\), omitting degrees one and two. In particular the remaining
degree \(k\) contributes at most \(\binom Nk h_k^2\), and at any cutoff
\(K\) the entire tail contributes at most \(T_N^2/D_K\).
Use the exact low-degree inversion for the constant table and the
integer trace bounds and first-row dimension floor of that note.
Call the resulting upper bound \(B_{\ge3}\).
For ten piles of 50 the two contributions are at most 0.003137 and
0.000326. Put \(I=\tfrac12\sqrt{B_2+B_{\ge3}}\).

## 2. Separate the color counts from the names

Think of a color as an output number or the reserve. In each middle
pile, color the **input positions** by their destinations after the
middle shuffle. The ideal word has margins
\(m=(c,\ldots,c,s-oc)\) in uniformly random order. Write \(C\) for
all \(p\) independent words. Read them backwards through the deterministic
first deal. Source \(i\) then sees a length-\(s\) word \(C_i\) made of
one length-\(c\) block from each middle pile. Write \(X_i\) for the
counts in that word. Different source words generally depend on each other.

Let \(Y_i\) color the actual named cards of source \(i\). Under ideal
source shuffles, given \(C\), these are independent uniform assignments
with counts \(X_i\). Thus under the ideal joint law the conditional
distribution of \(C\) given \(Y\) depends only on \(X\), the table of all
source counts. Write \(E\) for expectation in this ideal experiment.

Let \(1+M(C)\) be the middle likelihood ratio for finite shuffles.
Given \(C\), the finite source likelihood ratio is
\(1+G=\prod_i(1+g_i(C_i,Y_i))\), where each \(g_i\) is centered
over the corresponding uniform named assignment. The actual density
of the named sets relative to the ideal named sets is exactly

\[
 1+S+J,\qquad S=E[G\mid Y]+E[M\mid X],\qquad J=E[GM\mid Y].
\]

This follows by multiplying independent permutation likelihoods and
conditioning. The two terms of \(S\) are orthogonal since
\(E[G\mid X]=0\). Given bounds
\(E[G^2]\le A,\ E[E[G\mid Y]^2]\le A_0,\ E[M^2]\le B,\)
and \(E[E[M\mid X]^2]\le B_0\), we get

\[
 \tfrac12\|S\|_2\le L=\tfrac12\sqrt{A_0+B_0},\qquad
 \tfrac12\|J\|_1\le H=\tfrac12\sqrt{AB}.
\]

The second inequality uses conditional contraction and Cauchy–Schwarz.
There is no independence assumption between \(G\) and \(M\).

## 3. Source errors under a random observation

Fix a source and write \(W(C_i)=E[g_i^2\mid C_i]\).
This is the squared norm of the mean-zero permutation likelihood
projected onto the assignment of cards to that word's color classes.
It is always at most the full local chi-square \(D\).

### Average over exchangeable words

For a uniformly reordered word of given counts the color stabilizer
is a uniformly conjugated Young subgroup. Averaging the corresponding
orthogonal projections acts by a scalar on each irreducible. By taking
the trace, the scalar is the subgroup-fixed dimension divided by the
irreducible dimension. This is a statement about the **average squared
norm**, since each projection is self-adjoint and idempotent.

For \(q\le3\) colors, [Young's rule](https://math.berkeley.edu/~ltomczak/notes/Mich2022/RepSn_Notes.pdf#page=45)
counts the fixed dimension by semistandard tableaux of the specified
weight. Only shapes of at most \(q\) rows occur. The standard representation
has ratio at most \(\alpha=(q-1)/(s-1)\), capped at one. For a shape
\((u,v,w)\) of degree at least two there is at most one filling with two
colors. With three colors there are at most \(v-w+1\). Indeed the
height-three columns are forced, the rest of row two contains only
twos and threes, and the counts then determine the sorted top row.
Divide by the hook dimension

\[
 \frac{s!(u-v+1)(u-w+2)(v-w+1)}{(u+2)!(v+1)!w!}
\]

and take the largest of these ratios, capped at one, calling it \(\beta\).
At \(s=50,q=3\) the two bounds are \(2/49,3/1175\).

The standard part of the full likelihood has energy
\(D_1=(s-1)\sum_{ij}(P_{ij}-1/s)^2\), by Plancherel on the one-mark
permutation representation, where \(P_{ij}\) is the probability that
output place \(i\) receives card \(j\). The one-mark kernel and the
Eulerian GSR masses are both computed in integers. Thus for any
exchangeable word \(E W\le V=\alpha D_1+\beta(D-D_1)\).
The same calculation gives \(V_e\) for the average of the likelihood
and its output reversal. Reverse the rows of the one-mark matrix and
replace inverse descent count \(d\) by \(s-1-d\) in the mass formula.

### The actual source words

For any \(t\) specified sources, each middle pile supplies \(tc\)
colors without replacement. Relative to iid colors of probabilities
\(m_j/s\), the density ratio of a word of counts \(z_j\) is

\[
 \frac{s^{tc}}{(s)_{tc}}\prod_j\frac{(m_j)_{z_j}}{m_j^{z_j}},
\]

using falling factorials. Maximize by taking the \(tc\) largest
successive factors from the lists \(1,(m_j-1)/m_j,\ldots,1/m_j\).
The lists decrease, so a maximizing choice respects their prefixes.
Raise the result to power \(p\) for the independent middle piles and
call it \(K_t\). Under the dominating iid law the source words are
independent and exchangeable. For any \(j\) source rows we therefore
have
\[
 E\prod W(C_i)\le R_j=\min_{0\le t\le j} K_t V^t D^{j-t}.
\]

Products of the \(g_i\) on distinct nonempty source subsets are mutually
orthogonal conditional on \(C\). After conditional expectation over \(C\)
given \(Y\), they remain orthogonal given \(X\). Indeed each resulting
term depends on \(X\) and just its own named rows, and has zero average
in any one of those rows. Conditional contraction bounds its squared
norm by its original squared norm.

For singleton terms we can improve this bound. Given \(X\), the ideal
law of \(C\) is unchanged by reversing the order of middle piles and
reversing each source block inside each pile. This reverses every
\(C_i\), preserving all source totals. Thus in each singleton average we
may replace the permutation likelihood by its reversal average **before**
applying conditional contraction. This is a symmetry in the proof.
No physical reversal is performed. Consequently, with
\(R=\sum_{j=2}^p\binom pj R_j\), we can take

\[
 A=p\min(D,K_1 V)+R,\qquad A_0=p\min(D,K_1 V_e)+R.
\]

## 4. Middle errors

Use the [two-sided residual calculation, section 2](2026-12-24-two-sided-residual.md)
for one middle pile. Let \(Z=(s-1)/2-\mathrm{ides}\), where inverse
descents count adjacent original cards that finish in reverse order.
Write the likelihood minus one as
\[
 \frac{sZ}{2^b}+\frac{\binom s2}{4^b}(Z^2-EZ^2)+z .
\]
The full mean square of \(z\) comes from the Eulerian masses.

For \(B\) observe the colors assigned to all positions. For \(B_0\)
observe the table of color counts in the \(p\) consecutive input
blocks of size \(c\) in each middle pile. This finer table determines
\(X\), so bounding the squared density norm there suffices. In either
case, the projection averages over permutations within the input
blocks and within the output colors. For the first observation the
input blocks are singletons.

For input sizes \(u\), the projected variance of \(2Z\) is
the junction variance of \(u\) against \(m\). Within an input block
the signs average to zero. Across a junction compare the output colors
of a random member of each block, counting ties as zero. Squaring the
sum gives exactly the shared-endpoint covariances computed by
the existing junction formula. For the quadratic term, use the variance
of the projected \(Z^2\) after averaging over output colors for \(B\)
and after averaging over input blocks alone for \(B_0\). The latter
is an upper bound, since further projection is a contraction.

The linear and quadratic projections are orthogonal. Reversing the
input respects the partition into equal blocks, reverses the sign
of \(Z\) and preserves \(Z^2\). Thus add the two weighted variances,
take a square root, add \(\|z\|_2\) and square for a one-pile bound
\(w\), capped by its full chi-square. Independence of the middle
piles gives \((1+w)^p-1\) for each of the respective bounds \(B,B_0\).

## 5. Order the observed cards

Let \(F\) be half the square root of the product chi-square for the
\(o\) final batches, using independent permutations. Conditional on
the named sets \(Y\), the exact output order has density \(1+W_Y\)
against uniform order of those sets. It mixes translates of the final
product law over possible incoming orders, so
\(E[W_Y\mid Y]=0\) and \(E[W_Y^2\mid Y]\le4F^2\) under the reference
uniform order. On sets with zero actual probability use \(W_Y=0\).

The density relative to the ideal protocol on ordered draws is
\((1+S+J)(1+W_Y)\). Subtract one and group it as
\(S+(1+S)W_Y+J(1+W_Y)\). The first two terms are orthogonal.
Since \(ES=0\), their combined squared norm is at most
\(4L^2+4F^2(1+4L^2)\). For the last term use **nonnegativity**
of \(1+W_Y\). Its conditional absolute mean is exactly \(|J|\).
Hence the final TV bound is

\[
 \boxed{ I + \sqrt{L^2(1+4F^2)+F^2} + H } .
\]

The code also takes the minimum with the plain triangle bound
\(I+L+H+F\) and with one. In all versions the target is the entire
ordered draw. The calculation includes the uncertainty in order
within both outputs even for known starting order.

### What Lean checks

[DrawOrder.lean](../../../Shufflemath/HumanTime/DrawOrder.lean) uses two
finite uniform indices. The first can be the entire random seed of the
ideal deal. It produces the sets \(Y\), which need not have equal
probabilities. The second specifies an ordering of each observed set.
The observation can forget the seed, the reserve and any auxiliary labels.

* `OrderErrors.of_mixture` allows a different distribution of incoming
  orders for every assignment. For any exact finite distribution of
  relabellings, averaging the translated densities preserves the mean
  and cannot increase the mean square error.
* `OrderErrors.of_two_riffles` applies this to two independent batches of
  GSR riffles. The two outputs can have different sizes and pass counts.
  It uses `dens_sq` from `Squares.lean` and multiplies the second moments
  of the densities. If the single-pile chi-square divergences are \(x,y\),
  the product divergence is \((1+x)(1+y)-1\).
* `OrderErrors.joint_sq` and `OrderErrors.joint_abs` give the square and
  absolute mean bounds above. The last density need only be nonnegative,
  normalized and satisfy the conditional mean square estimate.
* `DrawsWithin.of_order` turns the resulting density bound into the event
  test on the ordered sample. It assumes the ideal event error is at most
  \(I\) and the actual law has the stated representation on these indices.

For the two 100-draw routines the inputs below are rational upper bounds
rounded up to billionths. The displayed outputs are rounded up to millionths.

| Passes per pile | \(I\) | \(L\) | \(H\) | \(F\) | Combined |
|---|---:|---:|---:|---:|---:|
| 7, 8, 9 | 0.029419838 | 0.111948256 | 0.075486374 | 0.145191067 | 0.291104 |
| 8, 9, 11 | 0.029419838 | 0.031611351 | 0.014217256 | 0.035632946 | 0.091325 |

[DrawOrderExamples.lean](../../../Shufflemath/HumanTime/DrawOrderExamples.lean)
checks both \(F\) entries directly from the Eulerian numbers, then checks
each implication by squaring the remaining allowance after deducting
\(I+H\). The test `test_order_error_inputs` compares every input to
`draw_certificate` with exact fractions. The bounds on \(I,L,H\) in
sections 1–4 and the identification of the densities with the physical
scripts remain paper proofs.

## 6. Reproduction and scope

For 500 cards the reference computation uses 119 cuts, 119 stacks,
99 carries and 192 passes for the 1/10 target. Its 575 seconds of
handling and 576 seconds of riffles sum to 1151 seconds. All numbers
are synthetic. The [draw lower bound](2026-12-27-pooled-draws.md#a-lower-bound-for-the-same-question)
together with the [allocation bound](2026-12-27-cut-obstructions.md)
requires 18 passes and 17 cuts with matching stacks, or 122 seconds.
It applies to fixed scripts and to a single worker.

The projection tests enumerate the colorings on small piles. They
also convolve the exact count laws of three intermediate piles for
a single observed output, checking the degree-two calculation and
higher-degree bound separately. For two outputs they enumerate all
\(6^6\) choices of source and middle orders on nine cards and then
both final GSR permutations. The large example replays every cut,
stack and riffle on the physical interpreter.

The theorem needs equal cells. The planner tries integral equal
grids, one or two observed outputs, one common pass count per layer
up to 16, and a single reserve. It can return a shorter prefix of
the certified outputs. If this family fails, the earlier full-deck
projection is still available. A failed certificate gives no
impossibility result for that routine.
