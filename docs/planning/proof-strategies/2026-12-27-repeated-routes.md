# Full decks of 101 to 1000 cards with no fillers

**Paper proof and exact Python, outside Lean.** [The rule for players](../../big-piles.md#without-fillers),
[ideal bound](../../../experiments/human_shuffle/repeated_routes.py),
[physical plans](../../../experiments/human_shuffle/even_piles.py),
[all sizes](../../../dev/human_shuffle_planner/check_even_piles.py).

## The printed rule

For \(101\le N\le1000\), take \(p=\lceil N/50\rceil\) piles with
sizes as equal as possible, larger ones first. Number destinations
cyclically starting with the first. Allocate one destination per card,
continuing across source boundaries. The **counts** are used to cut
contiguous packets in destination order. In each new pile stack earlier
sources above later sources. This is the existing `balanced_overlap` table.
The destination sizes equal the source sizes since the extra cards in
the last cycle go to the first \(N\bmod p\) piles. Repeat the same table
on each deal.

Riffle every pile independently \(b\) times before the first deal and
after each deal, including the last. Stack in order. For \(b=11\) the
whole deck has TV at most \(1/3\) from uniform, and for \(b=13\) it has
TV at most \(1/10\). The initial order can be arbitrary. The table
shows the largest upper bound in each range, rounded upwards, and a size
at which it occurs. These are bounds on the **joint law of the entire
permutation**.

| Cards | Deals | 11 riffles per pile | 13 riffles per pile |
|---|---:|---:|---:|
| 101–350 | 2 | 0.175508 at 322 | 0.099655 at 315 |
| 351–850 | 3 | 0.246613 at 801 | 0.097190 at 801 |
| 851–1000 | 4 | 0.293785 at 1000 | 0.088495 at 1000 |

The proof is a finite check of all 900 sizes for both thresholds.
Every arithmetic comparison uses integers and rationals. The physical
interpreter checks all 1800 scripts including the final stack, with no
more than \(2p\) piles present at once. Reproduce from the repository root
with `python3 dev/human_shuffle_planner/check_even_piles.py --jobs 12`.

## Repeated tables with arbitrary matching margins

Let \(m\) be any nonnegative integer square table on \(p\) piles, with
matching positive row and column margins \(s_i\), and \(N=\sum s_i\ge4\).
First use perfect local shuffles within each pile. On allocations of
named cards to piles, one step \(P\) deals with counts \(m\). Relabeling
commutes with \(P\) and acts transitively, so uniform is stationary.
After \(R\ge1\) identical deals the squared Hilbert–Schmidt norm of
\(P^R\) off the constants equals the chi-square divergence from uniform
of any starting row. Uniform order within the final piles preserves
that divergence on full permutations. The table can be asymmetric.

Use the [marked-card trace identity](2026-12-22-plancherel-routing-certificate.md)
and [exact low-degree traces](2026-12-24-sharper-chain.md). Write
\(A_\lambda\) for the one-step operator on the multiplicity space of
shape \(\lambda\), \(f^\lambda\) for its dimension as a symmetric group
representation and \(H_\lambda=\|A_\lambda\|_{\rm HS}^2\). Then

\[
 T_N=\sum_\lambda f^\lambda H_\lambda
     =\frac{N!\prod_{ij}m_{ij}!}{\prod_i(s_i!)^2}.
\]

Indeed the one-step row is uniform on allocations at the prescribed
overlap, so \(T_N\) is the reciprocal of the uniform table probability.
Contraction gives the fallback upper bound \(T_N-1\) for every \(R\).

For degree \(k=N-\lambda_1\) write \(\lambda=(N-k,\mu)\) and put
\(h_k=\sum_\mu f^\mu H_\lambda\). The contribution of this degree
to chi-square is at most

\[
 \sum_\mu f^\lambda\|A_\lambda^R\|_{\rm HS}^2
 \le \binom Nk\sum_\mu f^\mu H_\lambda^R
 \le \binom Nk h_k^R .
\]

Here one can choose the \(k\) labels below the first row then fill
\(\mu\), and each \(f^\mu\ge1\). This argument uses submultiplicativity
of the norm and requires no spectral symmetry.

Compute \(h_1,h_2\) exactly. For constant tables use the exact trace
inversion through \(\min(10,\lfloor N/2\rfloor)\). For any other
degree \(3\le k\le N/2\) and \(k\le j\le N-k\) use

\[
 h_k\le\frac{T_j-1-jh_1-\binom j2 h_2}{\binom jk}.
\]

The first-row strip left after deleting \(N-j\) boxes is disjoint in
columns from \(\mu\). Thus the multiplicity on \(j\) labeled cards is
\(\binom jk f^\mu\), and the same reasoning gives the two subtracted
terms. The other terms are nonnegative. Use upper bounds for \(T_j\)
from the existing row and column polynomial calculation. Any one \(j\)
works, so the code samples a grid of them, always including \(k\).

## A dimension floor using the first row

At any cutoff \(K\le N/2\) we need a lower bound \(D_K\) on \(f^\lambda\)
for **all** shapes of degree at least \(K\) occurring in the allocation
representation, including degrees beyond \(N/2\). They have at most
\(p\) rows by Young's rule. Here are two bounds whose maximum we take.

**Capped rows.** For first row at most \(a\), put
\(B(t)=(t+p-1)!/(p-1)!\). Hooks in a row of length \(t\) have product
at most \(B(t)\) since each leg has length at most \(p-1\).
The ratio \(B(t+1)/B(t)\) increases, so concentrating lengths up to
the cap maximizes this product bound. Thus with \(N=qa+r\),

\[
 f^\lambda \ge D(a)=N!/(B(a)^q B(r)).
\]

Use this with \(a=N-K\).

**Short legs on average.** Let the actual first row have length \(x\)
and leg lengths \(t_1\ge\cdots\ge t_x\), summing to \(N-x\).
If their mean is at most an integer \(d\), then

\[
 \prod_{i=1}^x(x+1-i+t_i)\le (x+d)!/d!.
\]

To see this, take the last maximum and the first minimum of the legs.
When they differ by at least two, transferring one unit from the former
to the latter preserves the decreasing order and increases the product,
since the earlier factor was larger by at least two. The sum of squares
of the legs decreases strictly. When all lengths differ by at most one,
each is at most \(d\), proving the inequality.

Hooks below row one are unchanged after removing that row. Their
product is at most \((N-x)!\) by the hook formula for the remaining
shape. It follows that \(f^\lambda\ge\binom Nx/\binom{x+d}d\).
Put \(a=\lfloor2N/5\rfloor\) and distinguish three ranges.

* For \(x\le a\) use \(D(a)\).
* For \(a<x\le N/2\) the mean leg length is below two. Use
  \(\binom Na/\binom{\lfloor N/2\rfloor+2}2\).
* For \(N/2<x\le N-K\) the mean is below one. Use
  \(\binom NK/(N-K+1)\).

Take the minimum of these three bounds, then its maximum with \(D(N-K)\).
This avoids charging for \(p-1\) boxes under every cell of a long
first row. The [dimension test](../../../tests/test_even_piles.py)
checks the floor by independently counting standard tableaux through
21 boxes.

## Tail, physical riffles and search

For the tail \(H_\lambda\le T_N/D_K\) since its contribution to the
trace is \(f^\lambda H_\lambda\). Thus the tail is bounded by
\(T_N(T_N/D_K)^{R-1}\). Accumulate the lower degrees and take the
minimum over the cutoffs tried. Rounding each contribution up to a
multiple of \(2^{-400}\) keeps the sum rational. For the
[partial observation](2026-12-27-colored-draws.md) start the sum at
degree three and calculate the two-card projection separately.

If the resulting full ideal bound is \(C\) in chi-square, the physical
GSR routine has TV at most

\[
 \tfrac12\sqrt C+
 \tfrac12\sqrt{\left(\prod_i(1+\chi^2_{\rm GSR}(s_i,b))\right)^{R+1}-1}.
\]

Indeed take the joint product law of all independent local permutations.
The script is a deterministic function of them, so TV contracts. Compare
to the ideal product with the exact Eulerian GSR masses and use the
triangle inequality. Both square roots are rounded up.

The search command tries one through four deals on the same table and
uses the smallest common pass count certified by this product estimate
at each deal count. It compares costs after compiling all cuts, stacks
and carries. The printed rule is always available at the stated sizes
and thresholds with capacity 50 and enough space. Other hand limits or
thresholds can exhaust the search. Failure to certify a plan implies
nothing about its true distance. The simpler rule can cost substantially
more than the specialized full-deck plans, particularly at 1000 cards.
