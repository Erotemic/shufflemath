# Two full piles and a certificate by degree

**Evidence as of 2026-12-27** — paper proof and Python with bounded
rounding error, pending Lean and independent review. The model assumes
exact cuts and independent forward GSR riffles. Times use the reference
profile with a hard limit of 50 cards.

| Passes on A/B in successive phases | Total passes | TV at most, 99 | TV at most, 100 | Time |
|---|---:|---:|---:|---:|
| 7/7, 10/10, 7/7 | 48 | 0.00665 | 0.00756 | 166 s |
| 7/7, 11/10, 7/7 | 49 | 0.00499 | 0.00475 | 169 s |
| 7/7, 8/8, 8/8, 7/6 | 59 | 0.000890 | 0.000928 | 208 s |
| 7/7, 8/8, 8/8, 7/7 | 60 | 0.000589 | 0.000573 | 211 s |
| 7/7, 10/10, 10/10, 7/7 | 68 | 0.000091 | 0.000065 | 235 s |

Start with 50 cards in A and 49 or 50 in B. A plan is
A_0 T A_1 T ... T A_R, where A_j riffles the two piles.
T swaps the bottom 25 of A with the top 25 of B. Both top packets
form the new A and both bottom packets form the new B, in source
order. This is an involution. The old low-degree calculation swapped
the two bottom packets. That preserved the cell sizes but changed
the finite riffle kernel. All entries above use the same deal as
`route_fixed` in the planner.

H = S_s1 × S_s2 and Y = H ∩ THT is the product of the symmetric
groups of the four packets, also called cells. The [packet argument](#packet-symmetry)
below tightens the route bounds in the next proof.

## Proof

Let P be the likelihood ratio of the shuffled deck against the uniform law.
Cauchy–Schwarz bounds TV by half the L² norm of P − 1. By Plancherel,

    ‖P − 1‖² = ∑_{λ ≠ (N)} d_λ ‖λ(plan)‖²_HS.

Here λ indexes an irreducible representation of S_N of dimension d_λ.
The degree J = N − λ₁ tells us how many named cards we need to track
before this representation occurs. The share of a degree means its
contribution to this squared norm.

1. **Degrees 1 and 2** occur in the functions of an ordered pair of places, so the kernels of one and two cards give their share exactly.
2. **Norms.** On an irreducible of H of degrees (k_1, k_2) the operator of a phase has norm at most nu(k_1) nu(k_2), nu(0) = 1. nu(1) is the norm of the one-card kernel, nu(2)
   is sqrt(share / dimension) on each of the two irreducibles, and for k >= 3 nu(k) = sqrt(chi_m / dmin(k)), m = ceil(k/2) (lemma in the
   [12-25 note](2026-12-25-degree-by-degree.md)); for k >= 2 this bounds the HS norm on the irreducible too. Let h(k) bound the squared HS norm: h(0) = 1, h(1) the squared HS norm
   of the centred one-card kernel, h(k) = nu(k)^2 for k >= 2. Let S be the operator nu(k_1) nu(k_2) on each isotypic part. It commutes with C[H], so A = S^a C S^(1-a) with |C| <= 1.
3. **Routes.** Put half of every inner S on each side and leave the end phases whole. On V_lambda

       |lambda(plan)|_HS^2 <= t_1 t_2 ... t_R,  t_1 = Tr(A_0* A_0 T S_1 T), t_i = Tr(S_(i-1) T S_i T), t_R = Tr(A_R A_R* T S_(R-1) T),

   since the HS norm of a product is at most the product of the HS norms.
   In fact the middle factors need only their operator norms, since
   ‖AB‖_HS ≤ ‖A‖_HS ‖B‖_op and ‖B‖_op ≤ ‖B‖_HS.
   This is the inequality we sharpen below.
4. **End phases.** T S_1 T is central in C[THT], so it commutes with Y, and A_0* A_0 may be averaged over conjugation by Y. Take a component of a pile of degree k, restricted to its
   two cells. By Schur the average is B x identity on (multiplicity space) x (rho x sigma), and Tr(B) d_rho d_sigma <= h(k). So the average is at most

       M_0 D,   M_0 >= h(k) central in C[H],   D = 1 / (d_rho d_sigma) on each pair of cells, central in C[Y];

   the two commute, so any larger M_0 and D will do. This is where the plans gain over charging nu(k)^2 in every direction.
5. **Degrees 3 to 9.** For 2J <= N and i <= J the functions of J places hold V_lambda of degree i exactly C(J, i) f^mu times (mu is lambda without its first row). So
   removing lower degrees from the traces on J places by binomial inversion leaves q_J = sum over degree J of f^mu t_lambda. With d_lambda <= C(N, J) f^mu
   the share of degree J is at most C(N, J) q_J(1) ... q_J(R).
   Indeed the product of the nonnegative sums contains the same-shape terms with
   multiplicities at least f^mu. The multiplicity formula follows by branching.
   Remove the first N − J boxes of the first row. The remaining J − i boxes of
   that row lie strictly to the right of the lower shape mu, so the two tableaux
   can be interleaved in C(J,i) ways.

   *Weights.* S, M_0 and D are replaced by larger sums of w_k F_k, F_k = "freeze k random cards of the pile (cell), mix the rest". F_k vanishes above degree k, and its
   eigenvalue on a shape is the number of ways to remove a horizontal strip of s - k boxes, weighted by dimension, over the dimension. The weights are solved from the cutoff down
   (either sign). Higher degrees inside a pile do not occur in V_lambda of degree at most 9. For D use the least dimension of each degree.

   *Traces.* A trace on J places is a sum over x and y of M(x -> y) M'(y -> x); y_i lies in the cell of x_i. For a central M the entry depends only on the numbers of cards that stay, that
   move, and of new places used in the pile. For M_0 D (x -> u by D, u -> y by M_0) it does not, but only its sum over all x, y with given numbers is needed. Let L be the frozen places of D and K
   those of M_0 in one cell. A card in L stays under D; a card in K stays under M_0. Sort the places by membership in K and L, choose x and y by class, and count the u with u_i = y_i where u_i is
   in K: a product of falling factorials, with inclusion and exclusion over the cards whose place is in both x and y but not their own (`cellmoves`).
6. **Degrees above 9, together.** Here the weights must work on all
   shapes. For k > 14 take w_k = bound(k) C(s,k). These weights are
   nonnegative and suffice because F_k has eigenvalue f^mu / d ≥ 1/C(s,k)
   on degree k. Solve for the lower weights as before. For each end,
   the trace on all functions of the deck is

       W = N! × (value of M_0 D T M_1 T at the identity)
         = N! ∑_{y in Y} (M_0 D)(y) M_1'(y⁻¹).

   M_1' is M_1 conjugated by T. On Y the frozen averages of a pile expand
   into products of the averages of its cells. Character orthogonality
   pairs up class functions on a cell. Thus `whole_trace` uses matrices
   indexed by freeze counts from zero through the cell size, with entries
   summed over all irreducibles of S_24 or S_25 and the exact 1/d from D.

   With three phases split the middle S equally as in step 3. With four
   phases put S_1 and S_2 entirely on the outer routes, so they appear
   squared in the traces. The middle route then has operator norm one.
   Since W = ∑ d_λ t_λ, the trace on each shape is at most W/d_λ. Hence

       share of degrees > 9 ≤ W_left × max(W_right / d_min, e).

   Here d_min is the least dimension over shapes with rows and columns
   of at most N − 10 boxes. Conjugate to make the first row the longest
   line and apply `log_min_dims`. For a longer column, restriction to H
   gives k_1 + k_2 ≥ N − 11 since the two local first columns together
   have at least the length of the original first column. On these shapes
   bound the squared operator norm of the right route by e, the maximum
   product of the two inner pile norms to the same powers used in that
   trace. The outer riffles are contractions. The two cases partition the
   sum weighted by the left traces, which explains the maximum.

## Packet symmetry

A cell is the packet sent from one source pile to one destination pile.
For a given irreducible of Y, mark a cell **active** when permutations
inside it act nontrivially. There are 16 possible sets of marks.
For an inactive cell the projector E onto constants is the average over
all internal orders. It is exactly F_0. We can learn which packet a card
came from without learning its place inside that packet.

### The subset lemma

In a pile of s cards, consider a product of j comparisons of the form
`g(i) > g(l)` for a uniform permutation g. Put c = floor(s/2). For an
arbitrary c-subset B of the labels, condition on S = g⁻¹(B). If 2j ≤ c,
the conditional expectation is a multilinear polynomial of degree at most j
in the membership bits of S.

To prove this, form a graph with one edge for each comparison and omit
unused vertices. Only the bits at the incident vertices matter. All
patterns of these bits are feasible since there are at most 2j vertices
and at least 2j labels of each colour. Fix a connected component with v
vertices. Its full mixed difference in these v bits vanishes for every
setting of the other bits. Indeed, first expose the actual labels of
all vertices in the other components. These are uniform injections by
colour and their marginal distribution is independent of the v bits.
For each h from 0 to v, average over all patterns having h marked vertices
in this component. The remaining labels used here can have a biased set
of values, but their assignment to the v vertices is exchangeable.
Their relative order is therefore uniform, independent of h. The alternating
sum over h is a constant times (1 − 1)^v, hence zero. This argument
does not assume independence of orders in different components.

Consequently every monomial omits at least one bit per component.
Summing v − 1 over components gives at most j. This proves the lemma.

Each coefficient of order j in the GSR likelihood is a polynomial of
degree at most j in the number of descents, so the lemma applies by
linearity. In the permutation module on c-subsets, each column of its
matrix is a multiple of such a conditional expectation. A monomial of
degree i comes from the module on i-subsets by inclusion. By Pieri's
rule only shapes (s−k,k) with k ≤ i occur. The c-subsets contain every
two-row shape, so the coefficient vanishes on (s−k,k) for j < k and
2j ≤ c. The ordinary 2j-card argument still covers 2j < k without a
size condition. In particular, with

    m = max(ceil(k/2), min(k, floor(s/4) + 1)),

the squared HS norm on this shape is at most
`chi(s,r,m) / (binom(s,k) − binom(s,k−1))` by Plancherel.
At s = 49 or 50 this starts the tail at order k throughout the
calculation on seven cards. The same bound applies to the adjoint.

### Piles with two inactive cells

By Frobenius reciprocity and Pieri, a pile with cell sizes c and s−c
has a fixed vector only in a two-row shape with k ≤ min(c,s−c),
and there it has just one fixed line. A single row counts as k = 0.
Use the smaller of the general and subset bounds for k ≥ 2, taking
a square root for an inner S. This choice can be made on the whole
two-row isotypic component before splitting the inner phase. On an
unmarked pile, `packet_weights` only has to majorize those shapes.

At k = 1 the fixed line is spanned by v = s 1_top − c, with
squared norm sc(s−c). At the first end use |A v|²/|v|², and at the last
use |A* v|²/|v|², since the end operators are A* A and A A* respectively.
`packet_square` computes these quotients using the integer one-card counts
in `probability.position_counts`. A has input places down the rows and
output places across the columns.

### Why the middle uses a maximum

Let X = S_left^(1/2) T S_right^(1/2). Since T normalizes Y, X sends
each Y-isotypic space to the space with the corresponding packets
permuted. Hence X* X commutes with Y. On type ρ it is B ⊗ I_ρ, so
its largest eigenvalue there is at most the trace there divided by
dim ρ. This division is precisely D from the end calculation.
We may bound the squared operator norm by the **largest** of the
16 weighted traces. Within one pattern of active cells we sum over
types, which only increases the bound. At an end we need the HS
square and sum all 16 traces after the conjugation average in step 4.

For each pattern use E on inactive cells and the computed majorant
of D minus E on active cells. The latter is positive on the relevant
degrees, including the trivial type since the majorant there is at
least one. Any excess on that type only increases the trace. A row
or column with no active cells uses the preceding fixed-line estimates.
All matrix comparisons take place on the indicated types, where the
two sides are positive and the cell operators commute with both sides.
Trace monotonicity in either positive factor justifies the substitutions.

Binomial inversion in step 5 applies separately to each pattern,
using the same weights throughout the inversion. Each resulting
trace sums nonnegative contributions with multiplicities f^mu ≥ 1,
so the maximum of the 16 sums bounds the middle norm square for
**every** shape of that degree. Use the two end sums to bound the
remaining weighted sum over shapes. In degrees 8 and 9 one trace
using D for all cells suffices, without distinguishing patterns.
The bound above degree 9 is unchanged in form.

## Rounding

- *Kernels of one and two cards*: products of nonnegative matrices in doubles. Each entry has a relative error of at most (number of terms) x 2^-53 for any order of summation, so r passes of s cards
  are off by at most r (6000 + s^2) units and the plan by about 1e-11, relative. Centring and averaging over the two orders are projections, so a norm is off by at most this times the norm
  of the kernel, about 1. This assumes that the BLAS multiplies by the definition (OpenBLAS does; no Strassen).
- *nu(1)*: t^2 - A^T A is shown positive definite in fractions. Roots and all other bounds are fractions rounded up.
- *Weights*: rounded to 45 digits, then checked in fractions against every relevant shape. The modified coefficient of F_0 in D − E is also checked to round-trip exactly.
- *Traces on 0 to 9 cards*: quad precision where every operation carries an error bound (`E` in the C++ file); integers are checked to stay below 2^113. The decimal output includes an allowance for the final conversion. Add the error before summing or maximizing over patterns.
- *Trace on the whole deck*: fractions.
- *Least dimension*: logarithms in doubles, lowered by 1e-6; about a thousand operations on numbers below 400, so the error is below 1e-9.

## Checks

Run `python dev/human_shuffle_planner/two_full_piles.py` with NumPy,
gmpy2 and g++ to recompute the bounds in
`experiments/human_shuffle/full_piles.py`. The script checks each
stored rational against its unprinted upper bound. The option
`--check` compares the trace calculation with explicit matrices on
3 + 3 cards. It also checks nine plans on 3 + 3, 4 + 3 and 4 + 4
against the exact integer counts of all orders, including the
three-card contribution by itself.

For that check, on k-tuples measure three HS squares. Use ordered
tuples, unordered subsets and oriented subsets (the exterior power).
Remove the constant and lower degrees from the ordered triples by
binomial inversion. The remainder contains the three shapes below
the first row with multiplicities 1, 2, 1. Subtract the subset
square at k = 2 from that at k = 3 to isolate (3). On oriented
triples subtract the clean oriented pair share to isolate (1,1,1),
since the exterior cube of the permutation module is the sum of the
second and third exterior powers of the standard module. Half the
remaining ordered square gives (2,1). Multiply each by its full
Specht dimension. This avoids estimating the three-card contribution
by subtracting bounds on other degrees.

`tests/test_degree_norms.py` checks third differences of the quadratic
likelihood coefficient on four-subsets of eight cards, including
interleaved targets. `tests/test_full_piles.py` checks the named-card
deal, pass counts and prices.

## What changed

With 100 cards and 59 passes, separating packet types through degree
six gave a TV upper bound of 0.001080. Separating them through degree
seven drops the degree-seven squared contribution from about 1.2e-6
to 4.6e-9. The leading contributions are then degree three (about
2.0e-6) and degrees four and eight (about 4.4e-7 each). The full bound
falls below 1/1000. These are upper bounds on the shares. Exact triple
shares at Commander size, a corresponding Lean theorem, and adaptation
to failed or clumped riffles remain open.
