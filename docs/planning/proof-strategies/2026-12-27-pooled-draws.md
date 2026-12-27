# When only the first few cards matter

**Paper proof and exact Python, outside Lean.** [Code](../../../experiments/human_shuffle/draws.py)
and [tests](../../../tests/test_draw_pools.py). The target is the joint law of the first
\(k\) distinct cards **in order**, compared with drawing without replacement
from the whole deck. The initial order can be known. The script is fixed,
with no inspection or outside randomness. Put the rest back underneath in
a fixed order. No claim is made for any later draw.

## A tree of packets

A leaf is a shuffled pile. At each parent take the top \(t_i\) cards from
child \(i\), stack those packets in a fixed order, and shuffle that stack.
The root supplies the draws. Every leaf and pooled stack must fit the
hand. Intermediate reserves need space but never need riffling.

First replace each shuffle by an independent uniform permutation **of that
pile only**. The following calculation gives the exact distance in this
comparison model, including for uneven piles.

At any node let \(n\) count all original cards below it and \(m\) the number
it actually shuffles. For a particular \(d\)-subset \(S\), \(d\le m\), let
\(L(S)\) be its chance of being the top \(d\) cards in any order divided by
\(1/\binom nd\). Conditional on those cards, all orders are equiprobable by
the last shuffle. Thus taking the set loses **zero** TV for these ordered
draws. At a leaf every ratio is one.

For a parent put \(S_i=S\cap\text{child}_i\), \(j_i=|S_i|\), and let
\(n_i\) count the original cards of that child. Then

\[
 L(S) = \frac{\binom nd}{\binom md}
        \prod_i \frac{\binom{t_i}{j_i}}{\binom{n_i}{j_i}} L_i(S_i).
\]

An impossible quota \(j_i>t_i\) gives zero. Indeed the top \(d\) places
select a uniform subset of the pooled positions. Its child counts have
mass \(\prod_i\binom{t_i}{j_i}/\binom md\). Given the counts, samples
inside the child packets are independent. By uniform order at the end
of each child, a random \(j_i\)-subset of its top \(t_i\) has exactly
its top-\(j_i\) set law. Multiplying and dividing by the uniform reference
gives the recursion. No independence of the counts is assumed.

For each \(d\le k\), store how many subsets give each positive rational
ratio. When combining children, add sizes, multiply weights and
multiplicities, and add multiplicities of equal ratios. At the root,
sum \((L-1)_+\) times multiplicity and divide by \(\binom nk\). This is
exact TV by the positive-excess formula, so missing outcomes need no
separate entries. This saves a great deal for short prefixes. The number
of distinct ratios can grow rapidly with the number of draws.

## Charge the actual riffles

Use the same deterministic function of independent local permutations
to produce the ordered prefix in both models. TV contracts under this
function. If pile \(v\) has size \(m_v\) and receives \(r\) independent
GSR riffles, let \(c_v\) be the chi-square divergence of that local
permutation from uniform, computed by the Eulerian formula in
[the scaffold, section E](2026-12-15-human-time-planner.md).
The likelihood ratios multiply on independent inputs, so their second
moments multiply. Cauchy–Schwarz and the triangle inequality give

\[
 D_{\rm draws}\le D_{\rm tree}
        + \tfrac12\sqrt{\prod_v(1+c_v)-1}.
\]

The implementation tests the squared inequality in exact rationals
after checking that the remaining budget is positive. This is a
sufficient condition. A failure to certify a plan says nothing about
whether a different plan or even the same finite riffles meet the target.

The CLI considers near-equal source piles with the smallest count that fits
the hand limit, then direct pooling and every equal grouping of those piles
into one intermediate layer with at least two piles per group. Each packet
takes as many cards as equal quotas allow while leaving a reserve at each
leaf. The action interpreter checks pile, stack and hand limits. The search
minimizes the supplied cost over those candidates with a common pass count.
The `Pool` API also accepts custom trees. A failed search does not rule
out a different tree, unequal pass counts or other kinds of shuffles.

## A lower bound for the same question

For every \(1\le j\le k\), find the least \(u\) with
\(\binom uj\ge(1-\epsilon)\binom nj\). At least \(u\) original cards
must be possible in those first \(j\) places, by testing whether all
draws lie in that set. Trace the positions backwards through a fixed
script. Handling preserves the count. A riffle touching at least one
traced place can add at most \(s-1\) places for hand limit \(s\).
Thus \(R\) passes require \(j+(s-1)R\ge u\). Independently there are
at most \(2^{sR}\) outcomes, which must cover at least
\((1-\epsilon)n!/(n-k)!\) ordered prefixes.

Track original cards up to their first riffle. Initially they form one
intact block. Each cut can split at most one such block. A first touch
of any member of an intact block necessarily includes it all, so each
block that gets touched has at most \(s\) cards. Consequently at most
\(s(C+1)\) cards ever enter a riffle with \(C\) cuts. Untouched cards
finish in fixed places, so at most \(j\) of them can contribute to the
possible sources. If \(\epsilon<1-1/n\) even one fixed observed place
is impossible. Hence \(s(C+1)\ge u\) in that case and
\(s(C+1)\ge u-j\) in general. Each cut needs a matching stack.
There is a second way to charge cuts. For each possible allocation of
draws to source piles, count how many orders can come from that allocation.
The [allocation bound](2026-12-27-cut-obstructions.md) also limits how many
allocations each cut can create. Take the larger cut count.
These counts give a time lower bound at constant prices. The code
omits a time factor for size-dependent prices.

## Checks and a route into Lean

The tests enumerate literal binary words and, separately, every local
uniform permutation on small examples. They apply the actual cut, move
and stack instructions, then compare ordered tuples of named cards.
At 500 cards, ten equal piles each contributing five cards give
\(D_{\rm tree}=0.1004018788\ldots\) for seven draws. Two groups of
five piles contributing ten each, then 25 from each group, give
\(0.0540243211\ldots\). The latter leaves enough room for 12 GSR passes
at each of the 13 nodes.

In `Shufflemath/Observation.lean`, `Dist.tv_map_le` proves contraction
and `Dist.tv_map_eq_of_ratio` proves exact preservation when the
observation determines the likelihood ratio. For example the ratio of
the ordered sample laws above depends only on the unordered set.
Applying those facts to a formalized tree is still open.

TauCeti's `Finset.map_card_filter_uniformOn_powersetCard` and
`multivariateHypergeometricMeasure_real_singleton` supply the count law.
Mathlib's `Nat.add_choose_eq` normalizes the two-child convolution.
The step to prove here is the conditional law of the named cards
inside those counts, including why order costs nothing after a uniform
final shuffle. The finite-riffle error is separate. When using
`MeasureTheory.tvDist`, remember the factor of two relative to
`Shufflemath.Dist.tv`. The older bridge in `Earlier/TauCetiBridge.lean`
records this convention. Do not import the two libraries together.

## Beyond one hand of draws

**Paper reduction only.** For 100 draws with a 50-card cap, keep two
final piles. Suppose the source piles are mixed uniformly before routing
and the two final piles are mixed uniformly after routing, all independently.
Intermediate handling may depend on positions and pile sizes only.

Let \(x_{ij}\) count cards of source \(i\) in observed pile \(j\).
Include column 0 for the unobserved remainder. Write \(n_i\) for the
source sizes and \(d_j\) for the column sizes, including \(d_0=n-k\).
For a uniform ordered draw the table has mass

\[
 Q(x)=\frac{\prod_i n_i!\,\prod_j d_j!}{n!\,\prod_{ij}x_{ij}!}.
\]

Indeed, split the named cards of each source among the columns, then
order each column. Ordering the remainder simply counts completions.
Under either law, ordered draws with the same table are equiprobable.
A permutation within each output pile matches the source patterns,
and relabelling within sources matches the individual cards. Both
operations preserve the law by the two uniform mixing assumptions.
Thus TV of the two observed piles in order is exactly TV of the table.
Dropping the distinction between the two columns would require another
argument.

For the proposed route through several intermediate piles, each receives
known quotas from the sources and sends known quotas to both outputs
and the remainder. With independent uniform intermediate mixes, use
the same formula with the local margins in each such pile. The law of
the final table is the convolution of those independent tables, with
any direct reserves added to column 0. Conditional on the source packets
the count laws depend only on the fixed margins, which justifies independence.

A variance estimate for one column cannot certify the two-column distance.
For two equal routes the [three-color calculation](2026-12-27-colored-draws.md)
bounds this convolution and the actual finite riffles without listing
every table. Unequal routes remain open.

## Several output piles with a private count table

**Paper proof and exact Python.** There is a direct solution when the
rules allow a fresh private random table. It avoids the intermediate
convolution. See [the sampling law](../../../experiments/human_shuffle/observations.py),
[the planner](../../../experiments/human_shuffle/output_piles.py) and
[small exhaustive checks](../../../tests/test_output_piles.py).

Choose source sizes and ordered output sizes up to the hand limit. Append
one reserve column for any unused cards. Draw the source of the next
output slot with probability proportional to its remaining number of
cards. Decrement that number and continue through all output columns.
The last column follows by subtraction. This is exactly the source word
of a uniform permutation, so its table has the joint mass Q above.
In particular the second output draws from the remaining tickets.
Independent tables for each output would give a different law.

Uniformly mix the sources, split according to this table and stack each
column in source order. Independently mix each output column, skipping
the reserve. Conditional on the table, the first shuffles assign uniform
disjoint named subsets to columns within each source. The final shuffles
give every ordering of each output subset equal probability. This is the
conditional law of the uniform ordered prefix. Averaging over Q gives
exactly the target. The same construction works for unequal outputs.

For finite passes, use the independent chi-square product above with
one factor for each source and each observed output, zero ideal error.
The fresh table is independent of the local noise, with the same law
in both comparisons, so contributes a factor of one. The target is the
unconditional ordered prefix. Anyone who sees the table and knows the
starting order learns information about the draw. Never choose a cheap
table, reuse a table, or condition the guarantee on a published table.

For 500 cards, ten sources of 50 and two outputs of 50, eleven passes
on each of twelve piles give TV at most 0.087839. The 400-card reserve
needs no riffles. If there are M positive cells, setup and routing
together take M-1 cuts, and routing and assembly together take M-1
stacks. Each cell after the first costs at most one carry. Here M ≤ 30.
At constant prices the all-table time bound is 132×3 + 29×5 + 5 = 546 s.
The planner validates the handling budget before sampling, then prints
the actual cost for the table drawn. Growing columns in front of the
remaining sources needs at most 13 places. This uses the separately
priced randomized-count model. Fixed-script lower bounds do not apply.

## A fixed routine from any full-deck script

**Paper proof and Python.** Track positions backwards from the first k
outputs. During a deterministic replay, assign labels to the original
positions and carry them through cuts, stacks and moves, leaving them
in place at riffles. These labels specify positions independently of the
random cards occupying them. Whenever a riffle touches any tracked
label, keep the riffle and track all labels of that pile. Delete other
riffles. Couple retained permutations identically. By backwards induction
each required output is identical for every realization of the original
randomness. The TV guarantee follows by projection.

The planner also tries merging unused columns of the last route before
cutting. It accepts the cheaper route only if the original and proposed
scripts agree on the ordered labels of every retained riffle input, its
pass count, and the observed labels at the end. Induction over riffles
with the same sequence of local permutations proves this check sufficient.

For 100 from 500 the [two-sided bound](2026-12-24-two-sided-residual.md)
uses two full routes and exact rational verification. At 1/10, omit
80 of 320 passes and combine eight unused columns. This costs 1295 s
instead of 1878. At 1/3 it costs 1211 s with 212 passes. The [direct bound on the
draws](2026-12-27-colored-draws.md) improves these to 192 and 168 passes
respectively with the same fixed packet sizes.
