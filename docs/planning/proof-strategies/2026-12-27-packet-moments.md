# What survives a cut after finitely many riffles?

**Lean proves both scripts at 1/3 and 1/10.** The smaller decimal
bounds below use the paper proof and exact Python. This replaces
the first-phase estimate in
[the two-swap argument](2026-12-26-ends-in-mean-square.md#one-fewer-middle-riffle).
It gives the following full-deck bounds with exact cuts and independent
forward GSR riffles. Each entry in the first column applies to **both** piles.

| Passes per pile | Total | TV at most, 99 | TV at most, 100 | Seconds |
|---|---:|---:|---:|---:|
| 5, 9, 6 | 40 | 0.293142 | 0.298307 | 142 |
| 5, 11, 7 | 46 | 0.095000 | 0.095596 | 160 |

Start with 50 in A. At each of two swaps put the top 25 of A on the
top 25 of B. These make the new A. Put the remaining A cards on the
remaining B cards for the new B. Finish with A on B. These scripts keep the same
handling and save three passes each over the staggered schedules. At
the reference prices every fixed script with hands of 50 costs at least
53 seconds. The [current catalogue](2026-12-27-packet-damping.md)
also bounds the middle error after the final riffles, improving
these times to 136 and 148 seconds. The fewest passes remain unknown.

## Two orders with the same top set

Take a pile of \(s\) distinct cards in any fixed starting order, riffle it
\(r\) times, and cut after \(t\) cards. Put \(u=s-t\). Let \(P(S)\)
be the probability that the set above the cut is \(S\).
Average the density relative to uniform order over permutations internal
to the two packets. Each fiber contains \(t!u!\) orders and has uniform
probability \(1/\binom st\), so the averaged density there is
\(\binom st P(S)\). Its second moment under uniform order is
\[
 M(s,t,r)=\binom st\sum_S P(S)^2 .
\]
The sum is the chance that **two independent orders give the same top
set**. It does not assume that the cards within either packet are fair.

Number the names by their initial order. For an output order let \(q(i)\)
be the position of name \(i\). If \(q\) has \(d\) descents, the GSR mass
of the order is \(w_d/A^s\) where \(A=2^r\) and
\(w_d=\binom{A+s-1-d}s\). Thus it suffices to count pairs with the same
top set by the two descent numbers. Write the counts as \(C_{ij}\). Then
\[
 M(s,t,r)=\frac{\binom st}{A^{2s}}\sum_{i,j} C_{ij} w_i w_j .
\]

### What Lean checks

[PacketMoment.lean](../../../Shufflemath/HumanTime/PacketMoment.lean)
proves the last formula in `folded_moment` for all \(s>0\),
\(0\le t\le s\) and \(r\ge 0\). The general identity `mean_square`
works with any partition of the positions and any real weights. It uses
the symmetry and idempotence of the averaging operator in `Rounds.lean`.
The reduction to two descent numbers uses `riffles_mass`, which in turn
uses TauCeti's count of words that sort to a specified order.

The theorem `row_sum` proves \(\sum_j C_{ij}=E(s,i)t!u!\) for \(i<s\).
Each first order admits exactly \(t!u!\) second orders. This gives a
check on the calculation, but many different matrices have those row
sums. Lean evaluates the recurrence for the full generating function
at both Commander sizes. The Python search uses another grouping.

## Count the pairs by runs

Read the names in their **original** order. Write 0 if a name lands above
the cut and 1 otherwise. The two orders have the same word. A step from
1 to 0 is a descent in both position lists. A step from 0 to 1 is an
ascent in both. All remaining comparisons lie within constant runs.

[PacketRuns.lean](../../../Shufflemath/HumanTime/PacketRuns.lean)
proves this split for any monotone labelling of positions. If \(d(w)\)
counts the falls of the label word and \(H_w(X)\) enumerates the
permutations with labels \(w\) by their descents internal to runs,
`counts_by_word` gives
\[
 \sum_{i,j} C_{ij}X^iY^j
   = \sum_w (XY)^{d(w)} H_w(X) H_w(Y).
\]
Mathlib's `List.splitBy` partitions positions into maximal runs.
TauCeti's `List.card_descentSet_get_append_cons` counts comparisons
at their boundaries and `descentSet_standardize` preserves every
comparison counted inside a run. The formula also holds at empty
and full cuts. It still sums over words.

For a single prescribed word,
[RunCounts.lean](../../../Shufflemath/HumanTime/RunCounts.lean)
computes \(H_w(X)\) by removing the first run. Suppose its label has
\(n\) unused positions and occurs \(\ell\) times before the label changes.
Choose any \(\ell\) of the \(n\) positions. The order embedding of the
chosen set, `Finset.orderEmbOfFin`, preserves the descent count for
every permutation. The \(\ell!\) orders therefore contribute the Eulerian
polynomial \(E_\ell(X)\). The remaining weight depends only on the new
packet sizes by induction, so the factor for the run is
\(\binom n\ell E_\ell(X)\). The Lean theorem `runs_eq` implements this
calculation for any number of packet labels, including an impossible
word for which one of the binomial coefficients vanishes.

### Sum over all words in Lean

[PacketRecurrence.lean](../../../Shufflemath/HumanTime/PacketRecurrence.lean)
sums the fixed-word formula by **first** label and **first** run length.
For remaining sizes \(c=(t,u)\), let \(B_a(c)\) be the paired generating
function on words starting with label \(a\). Write \(n=t+u\). Both
initial labels allow the empty word at \(n=0\), with value 1.
For positive \(n\), `batch_step` gives
\[
 B_a(c) = \sum_{k=1}^n \binom{c_a}k^2 E_k(X)E_k(Y)
 (XY)^{[a=1,\ k<n]} B_{1-a}(c-k e_a).
\]
Terms with \(k>c_a\) vanish. For every other term the counts of
unused slots and the next label specify the whole remaining problem.
The power of \(XY\) accounts for a downward transition to the other
label, so the last run never incurs one. For a nonempty pile
`total_batch` identifies \(B_0(c)+B_1(c)\) with
\(\sum C_{ij}X^iY^j\) over any commutative semiring.

### Recovering all coefficients

[PacketDigits.lean](../../../Shufflemath/HumanTime/PacketDigits.lean)
uses \(X=W^s\) and \(Y=W\), with \(W>(s!)^2\). The entry \(C_{ij}\)
is at most the number of all pairs of permutations. It therefore fits
in one base-\(W\) digit. Each row fits in a base-\(W^s\) digit.
Applying `pack_digit` twice recovers \(C_{ij}\) at index \(si+j\).
`moment_table` reduces the exact first-phase moment to this one
integer evaluation of the two initial labels.

### What the kernel evaluates

[PacketTable.lean](../../../Shufflemath/HumanTime/PacketTable.lean)
collects the two possible starts at each remaining size. A run of
length k leaves a smaller problem k levels back in the table. The
theorem `compute_eq` proves that reading its digits gives the exact
moment at every permitted size and base.

[PacketFifty.lean](../../../Shufflemath/HumanTime/PacketFifty.lean)
uses 432 bits per digit. After five passes at a cut of 25, the kernel
checks that the moment is below 1.564 at size 49 and below 1.608 at
size 50. These are upper bounds on a **second moment**, so values
above one are expected. [PacketSwaps.lean](../../../Shufflemath/HumanTime/PacketSwaps.lean)
uses 1.608 for both halves and 471/1,000,000 for the exchange
parameter. The theorems `packet_third` and `packet_tenth` check the
scripts with exact cuts, the total variation targets and the handling
counts. The faster scripts reuse the first-phase bound `packet_front`.

### Group by the number of runs in Python

Let \(E_\ell(X)=\sum_i E(\ell,i)X^i\) be the Eulerian polynomial. For
one color define \(R_{n,h}(X,Y)\) to count pairs of bijections of its
\(n\) names to its \(n\) positions, summed over all compositions of \(n\)
into \(h\) positive run lengths. Count only the descents internal to runs.
Start with \(R_{0,0}=1\), with impossible entries zero. The recurrence is
\[
 R_{n,h}=\sum_{\ell=1}^n \binom n\ell^2 E_\ell(X)E_\ell(Y)
                   R_{n-\ell,h-1}.
\]
Choose the first run's positions independently in the two orders. When
ranked within the chosen sets their orders are arbitrary permutations.
Reranking the remaining positions preserves every internal comparison.
This accounts for each ordered pair once for its prescribed run lengths.

Combine the two colors by multiplying \(R_{t,h}R_{u,k}\). Runs alternate.
For \(|h-k|=1\) the more frequent color must start and end, with
\(\min(h,k)\) downward transitions. Multiply the product by
\((XY)^{\min(h,k)}\). For \(h=k>0\) both starts are possible, so use
\((XY)^h+(XY)^{h-1}\). No other pairs of run counts are possible.
Sum over \(h,k\) to obtain the generating polynomial of \(C_{ij}\).

[The implementation](../../../experiments/human_shuffle/packet_moments.py)
stores the coefficients in \(X\) explicitly and evaluates \(Y\) at
\(2^b\). Each coefficient before packing counts at most \(2^s\)
compositions or words, each with at most \((s!)^2\) choices of orders.
The chosen digit width exceeds the bit length needed for this bound.
All coefficients are nonnegative, so integer arithmetic and extraction
of base-\(2^b\) digits give the exact coefficients, without rounding.

## From one cut to the whole deck

Use the [same proof](../../../Shufflemath/HumanTime/TwoSwaps.lean)
as the Lean theorem for two swaps. Its first-phase inputs are upper
bounds on the two averaged second moments just computed. Order within
a packet is forgotten **in the term with ideal middle shuffles**.
The replacement of the actual middle shuffles is charged separately.

Write \(m=\lceil N/2\rceil,\ n=N-m,\ k=\lfloor m/2\rfloor\)
and \(F=\binom Nm/(\binom mk\binom nk)\). For initial batch length
\(a\), put \(X=F M(m,m-k,a)M(n,k,a)\). For the exchange use
\[
 l=\max\left\{\frac1{n^2},\frac{(n+1)^2}{(n-1)^4},
                       \frac{4(F-1)}{\binom N3}\right\}
\]
rounded upwards. These are the three lower requirements for
[Swap](../../../Shufflemath/HumanTime/SwapNumbers.lean). In each column
the two deviations from half the source sizes sum in absolute value
to at most one, since each deviation is at most half a card.
For middle batches \(b_1,b_2\) and last batches \(c\), the bound is
\[
 \operatorname{jointTV}(m,n,b_1,b_2)+
 \tfrac12\sqrt{(X-1)(l+\nu_c)} .
\]
Here the joint distance is exact and the last operator bound \(\nu_c\)
is the same as in the Lean calculation. The planner uses an upward
rational square root and checks the unrounded target. This argument
works for every balanced split in the search range. It gives an upper
bound only. Failure of this bound cannot rule out a shorter routine.

## Checks

[The tests](../../../tests/test_packet_moments.py) count orders by top
set directly for every cut through size seven and replay independent
forward binary riffles through size six. At sizes 49 and 50 each row
sum must be the Eulerian count times \(t!u!\). Four integer evaluations
compare the two recurrences, including both Commander sizes. These
checks do not certify a polynomial identity. The tests also check
the two older bounds and replay the current shorter schedules in
the Lean catalogue.

~~~bash
PYTHONPATH=. python3 tests/test_packet_moments.py
python3 experiments/human_shuffle_plan.py --profile examples/profiles/reference_constant_time.json \
    --n 100 --epsilon 1/10 --output instructions
~~~
