# What cuts can do that more riffles cannot

**Lean for the fifth cut at 99 and 100 cards, the bound from possible
card names and the allocation bound for ordered draws and full decks.
Paper proofs and exact Python for the other bounds.**
Assume a fixed sequence of counted cuts,
whole-pile moves, stacks and shuffles within a pile of at most \(m\) cards.
The packet tests allow arbitrary laws within each hand. The last needs
independent forward GSR passes. None allows a random choice of cut sizes.
See [code](../../../experiments/human_shuffle/cut_obstructions.py) and
[tests](../../../tests/test_cut_obstructions.py).

For 99 or 100 cards and a limit of 50, the two-swap routine uses the fewest
possible cuts, five, even at TV \(1/3\). For 52 cards the tradeoff matters.
Two cuts can suffice at \(1/10\), but they force extra riffles. On larger
decks one can count the orders unlocked by each cut, including when the
game sees only a few of the cards.

## A description that works in either direction

Represent each pile as a list of packets. Initially the deck is one untouched
packet. A stack concatenates lists. A cut at a junction just separates lists,
and any other cut splits one packet. A shuffle makes its whole pile one
mixed packet. Allow any permutation inside it. Its children after a cut
still count as mixed, even if they never get riffled again.

Record all cuts through untouched packets as gaps in the original deck.
They are fixed because untouched cards move as intact blocks. Subdivide at
those gaps in advance, giving \(p\) initial packets for \(p-1\) cuts. The
remaining changes to packets are splits of mixed packets and joins at a
shuffle. Represent each multiway join by binary joins in the same hand.
If there are \(C\) cuts, \(r\) splits, \(t\) joins and \(q\) final packets,

\[
 r\le C+1-p,\qquad q=p+r-t,\qquad t\le C+1-q.
\]

Every packet that participates in a shuffle fits in a hand.
A larger untouched packet goes straight through, with every card in a
fixed place. Packet sizes, connections and final places are fixed.

For support questions reverse the diagram, exchanging joins and splits.
At a split we can give either child any subset of the right size. Every
actual order is still represented, with original cards and final places
interchanged. Uniform permutations are invariant under inversion. This
argument needs no assumption on the probabilities of reversed operations.

## How many hands must reach each place?

**Lean.** Let \(H=\lceil n/m\rceil\) be the number of hands needed to
hold the deck and \(D=\lceil(1-\epsilon)n/m\rceil\). For a positive hand
limit \(m\) and \(D\ge 2\), every fixed routine reaching full-deck
TV at most \(\epsilon\) needs at least

\[
                   C\ \ge\ 2H+D-3
\]

cuts. This bound allows arbitrary mixing in hand.

**Example.** Suppose there are 500 cards, a hand holds 50 and the
target is 1/3. A position that could only take cards from six fixed
hands would miss at least 200 cards. The chance of seeing one of those
200 in a uniform deck is 40%, already too large. Every position must
therefore be able to receive cards from at least seven hands.
The first five joins cannot do that. At least ten further joins and ten
final packets give \(5+10+10-1=24\) cuts. In particular, an exact
multiple of the hand size in \((1-\epsilon)n\) does not call for an
extra hand. The inequality excluding a small set of names is strict.

**Proof.** Fix the family of outcomes from the packet description. A
position that always receives one of \(b\) specified cards witnesses TV
at least \(1-b/n\). In particular a fixed position is impossible. Every
initial and final packet therefore fits a hand, since an oversize packet
would pass through unchanged.

1. After \(j\) joins, any selection of \(p\) packets draws from at most
   \((p+j)m\) possible card names. This holds initially. Trace a selection
   back over a split by taking the parent if either child was selected.
   The selection does not grow. Tracing it back over a join adds at most
   one packet. Thus the bound also holds when both children of an earlier
   split contribute to the same later packet.
2. Call a packet wide when its possible names exceed \((D-1)m\).
   Every final packet must be wide by the position test, since
   \((D-1)m < (1-\epsilon)n\). No packet can be wide in the first
   \(D-2\) joins, by step 1 with \(p=1\).
3. Count the cards in wide packets. Splitting cannot increase this
   count. Each subsequent join increases it by at most \(m\).
   It must reach \(n\), so there are at least \(H\) further joins.
   At least \(H\) packets remain. Now use \(q+t\le C+1\).

[PacketCover.lean](../../../Shufflemath/HumanTime/PacketCover.lean)
formalizes step 1 as `Supply`, with a multiset containing all the selected
cards in every outcome. `Path.late` counts the joins after the first
\(D-2\). `Script.Plays.cover_cuts_by` combines this with the position test
for any in-hand law. The planner supplies integer witnesses \(H-1\)
and \(D-2\) to `known_cover`. These need only satisfy the two strict
inequalities, so Lean can check them without evaluating a ceiling on reals.

## How many orders can the cuts supply?

Mark \(k\) distinct output places in a fixed order. The target is uniform
on the \((n)_k=n!/(n-k)!\) ordered draws without replacement. Any support
must contain at least \(D=\lceil(1-\epsilon)(n)_k\rceil\) outcomes, by
testing its complement. Assume \(2\le m<n\) and \(\epsilon<1-1/n\).
Otherwise the implementation returns the trivial bound.

Run the diagram backwards from the marks. No marked place can be untouched,
as that gives a deterministic card. At least \(\ell\) cards were touched,
where \(\ell\) is least with \((\ell)_k\ge D\). Indeed the untouched cards
all stay outside the draw. If all cards were touched, \(q\ge\lceil n/m\rceil\).
Otherwise at least one further packet carries untouched cards. Thus

\[
 q-1\ge \min(\lceil n/m\rceil-1,\ \lceil\ell/m\rceil).
\]

A reverse join just unites known sets of marks. A reverse split of size
\(s\le m\) can distribute its marks in at most
\(B=\min(2^k,\binom m{\lfloor m/2\rfloor})\) ways. Either choose which
marks go left, or fill the other positions with distinct placeholders
and choose the entire left child. After \(t\) reverse splits there are at
most \(B^t\) possible allocations.

For a given allocation, \(k_i\) marks reaching a packet of size \(s_i\)
give at most \((s_i)_{k_i}\) possible ordered origins. Ignore untouched
packets, or subdivide them into unmarked pieces of size at most \(m\).
Maximize this product by taking the largest \(k\) factors from the lists
\(s_i,s_i-1,\ldots,1\). Moving one card from a smaller positive packet
to a larger one below capacity replaces a factor by a larger one. Thus
the maximum \(W\) uses \(\lfloor n/m\rfloor\) full lists and the remainder
list. This is the function `terminal_orders`.

Consequently \(W B^t\ge D\). Also a single mark can reach at most \(1+t\)
packets, hence at most \(m(1+t)\) origins. Its marginal requires at least
\((1-\epsilon)n\). Take the larger of these two lower bounds on \(t\)
and add the bound on \(q-1\), since \(C\ge q-1+t\).

For the full deck this gives \(\lceil n/m\rceil-1\) cuts plus at least the
smallest nonnegative integer \(t\) satisfying

\[
 \binom m{\lfloor m/2\rfloor}^{t}
 (m!)^{\lfloor n/m\rfloor}(n\bmod m)! \ge (1-\epsilon)n!.
\]

For 500 cards, hands of 50 and TV \(1/10\), this needs 44 cuts for the
whole deck and 17 for 100 draws. The result applies to any chosen ordered
positions. Charging one stack per cut assumes a final single deck.

### Checking the allocation bound in Lean

[OrderedDraws.lean](../../../Shufflemath/HumanTime/OrderedDraws.lean)
defines `DrawsWithin` by the event test on an ordered tuple of distinct
positions. It uses Mathlib's `Equiv.extendSubtype` to match completions
of different tuples and `Fintype.card_embedding_eq` to count the tuples.
`DrawsWithin.support` applies even if the rest of the deck is predictable.

[OrderBound.lean](../../../Shufflemath/HumanTime/OrderBound.lean) avoids
sorting in the proof. For any positive integer \(d\), put
\(S_d(s)=\prod_{j=1}^s\max(j,d)\). Then

\[
  (s)_a d^s \le d^a S_d(s),\qquad
  W \le \left\lfloor
     \frac{d^k S_d(m)^{\lfloor n/m\rfloor} S_d(n\bmod m)}{d^n}
     \right\rfloor .
\]

The first inequality charges \(d\) for each unused factor. Moving cards
towards a full packet increases the product weakly, giving the second.
Take \(d\) equal to the \(k\)-th largest factor to get equality. Factors
above \(d\) survive, and each remaining selected factor contributes \(d\),
including ties. Lean accepts **any** positive witness. For 100 draws from
500 with hands of 50 choose \(d=41\), giving \(W=((50)_{10})^{10}\).
For the whole deck use \(d=1\).

[Allocation.lean](../../../Shufflemath/HumanTime/Allocation.lean)
partitions outcomes at each reverse split by the marks sent left.
To bound the number of parts by a binomial coefficient, pad each subset
to the left child's size with a prefix of a common list of dummy marks.
There are enough dummies because all remaining marks fit on the right.
Intersecting with the genuine marks recovers the subset. Once the
allocation is fixed, count injections into each original packet.

[DrawCuts.lean](../../../Shufflemath/HumanTime/DrawCuts.lean)
removes the untouched oversize packets, retaining their cost.
`Script.Plays.draw_budget` gives the simultaneous constraints on the
packet count, number of joins, support and reach of a single mark.
`Script.Plays.allocation_cuts_by` tests numerical witnesses against these
constraints for any in-hand law. The planner emits `known_allocation` for
full decks when this improves the other cut tests.

For the 100-draw example, nine setup cuts and eight further joins are
necessary at both \(1/3\) and \(1/10\). At \(1/100\), one place needs
495 possible names, so eight joins with reach at most 450 no longer suffice.
[DrawTimes.lean](../../../Shufflemath/HumanTime/DrawTimes.lean) adds the
independent GSR coin bound of 18 passes, giving 122 and 126 seconds
respectively for the two cut counts. Neither the cut nor the time test
allows privately randomized cut sizes.

## What survives four cuts?

For full-deck TV, enlarge a smaller hand if necessary to
\(M=\max(m,\lceil n/2\rceil)<n\). Write \(b=n-M\), \(d=M-b\),
\(a=\lceil b/2\rceil\). If any one card can reach only one final packet
of size at most \(M\), TV is at least \(b/n\). A fixed place costs even
more. Thus we may suppose all packets fit, \(p,q\ge2\), and every card
can reach more than one packet in either direction.

**Two splits.** Before the first split its packet is a fixed set \(A\).
Every card outside it must enter the second split, or that card has only
one possible terminal packet. With fewer than two splits this is already
impossible. Thus \(b\le |A|\le M\), and the second split carries at most
\(d\) cards of \(A\). In any fixed union of terminal packets the number
from \(A\) lies in an interval of width at most \(d\). All other pieces
have fixed counts. Taking just one child of the second split introduces
at most \(d\) uncertainty, taking both or neither introduces none.

With three cuts, \(p,q\) must both be two since otherwise one direction
has at most one split. Test a terminal packet of size between \(b\) and
\(M\). With four cuts and \(p\) or \(q\) at least three, use the direction
with at most two splits. A union of terminal packets has size between
\(a\) and \(n-a\). Add packets until reaching \(a\), which gives at most
\(a-1+M\le n-a\).

**Two packets at each end, four cuts.** It remains to consider three
splits S and three joins J. There are always at least two live packets.

* If the path returns to two packets before the end, it begins with SJ
  after possibly reversing. The pair either rejoins the children or
  transfers one piece of at most \(d\) cards to the other packet. In the
  remaining two splits, mark the intermediate packet that splits first.
  Its count in a fixed terminal packet varies by at most \(d\). Indeed
  the other intermediate packet either enters the second split whole,
  leaving room for at most \(d\) marked cards, or stays intact to the
  end, fixing the count. This argument works for every possible identity
  set in the intermediate packet. Replace that set by the corresponding
  initial one. They are nested in a fixed direction and differ by at most
  \(d\) cards. The resulting interval has width at most \(2d\).
* Without a return, SSSJJJ fixes all counts. In SSJSJJ there are four
  pure pieces after SS. If the last split acts on a different packet
  from the one just joined, it splits a pure piece. All counts are
  again fixed. Otherwise the middle JS touches at most \(M\) cards,
  so the two pieces it bypasses have total size at least \(b\). At least
  \(a\) cards go from one fixed initial packet to one fixed terminal
  packet. Enlarge both sets to size \(M\). The quota still holds.

For \(k\) marked cards and \(e\) places, the uniform probability of a
count \(j\) is \(\binom kj\binom{n-k}{e-j}/\binom ne\). Take the uniform
mass outside the forced interval or below the quota. For an interval
of width \(w\), `_count_floor` maximizes the mass of \(w+1\) consecutive
counts over all allowed set sizes. Complementing either set reflects
the counts, so each size need only run through half the deck. The adjacent
weight ratio is \((k-j)(e-j)/((j+1)(n-k-e+j+1))\). Hence one mode is
\(\lfloor(k+1)(e+1)/(n+2)\rfloor\) and taking the larger adjacent
weight repeatedly collects the largest possible sum. Take the minimum
over cases, including \(b/n\). At \(m=50\) the four-cut floor is
\(0.381211\ldots\) for 99 cards and \(0.420807\ldots\) for 100.

### What Lean proves

At the two Commander sizes, the argument can use a single terminal
packet in the two-split case. There are at most three of them, so the
largest holds at least a third of the deck. With \(d\le 1\), a window of
three consecutive counts covers both that case and the early return to
two packets. This gives a shorter finite check.

1. [PacketScript.lean](../../../Shufflemath/HumanTime/PacketScript.lean)
   constructs a common description for a family of outcomes. Every strip
   has fixed length. A strip too large to mix has a fixed list of cards.
   Cutting such a strip refines the starting partition. The number of
   initial packets plus the remaining splits is at most one plus the cut count.
2. [PacketPath.lean](../../../Shufflemath/HumanTime/PacketPath.lean)
   reverses splits and joins. [PacketCounts.lean](../../../Shufflemath/HumanTime/PacketCounts.lean)
   bounds the change in a marked count across two outcomes by summing
   positive differences over packets. A join cannot increase that sum.
   [ShortPaths.lean](../../../Shufflemath/HumanTime/ShortPaths.lean)
   classifies the remaining cases above. Its theorem `Wide.five` is independent
   of the probability law and the specific deck sizes.
3. [PacketEnds.lean](../../../Shufflemath/HumanTime/PacketEnds.lean)
   labels packets by fixed card names at the start and fixed positions
   at the end. Swapping these roles transposes the count tests, so
   reversing a path needs no assumption about a reverse shuffle law.

[Sampling.lean](../../../Shufflemath/HumanTime/Sampling.lean)
gets `avg_draw_event` from the existing Tau Ceti subset count via `avg_draw`.
[FewCuts.lean](../../../Shufflemath/HumanTime/FewCuts.lean) proves
`Script.Plays.tv_ge_of_draw_count` for any count predicate and
`tv_ge_of_quota` using Mathlib's `Finset.exists_subsuperset_card_eq`.
[FiveCuts.lean](../../../Shufflemath/HumanTime/FiveCuts.lean) checks the
three tests. The singleton and interval events have uniform probability
at most \(3/5\). For the interval, each individual count has probability
at most \(1/5\), checked using integer binomial coefficients in both
orientations. The remaining case forces at least 25 cards into 50 places.
`commander_quota` gives TV above \(381/1000\) there. Thus
`Script.Plays.five_cuts_by` rules out every four-cut script through that
threshold. [MainResults.fewest_cuts](../../../Shufflemath/MainResults.lean)
pairs this with the two-swap routine for every tolerance from \(1/10\)
through \(381/1000\). The sharper decimal bounds for four cuts remain
paper proofs with exact Python.

## Two cuts with a finite pass budget

Use the [two-cut classification](2026-12-27-two-cuts.md). Disjoint
groups give overlap with uniform at most \(1/n\). Otherwise the first
hand YZ of size \(s=n-x\) gets \(r\) passes. It leaves Z at an end.
The last hand XY of size \(t=n-z\) gets \(u\) passes with X at an end.
Here \(x,z\ge n-m\), \(x+z<n\). Other passes can only shuffle X, Y
or Z separately. No original X card reaches a final Z place. Uniform
satisfies this avoidance event with probability \(Q=\binom sz/\binom nz\).

Given avoidance, read the original card at the extreme Z place and the
final place of the extreme original X card. Under uniform these readings
are independent uniform on \(s\) and \(t\) options. Condition on the
locations of all X cards to see this. Under the script, if there are no
other passes, the readings are independent with laws \(p_i,q_j\) given
by a row and a column of the two GSR position matrices. Reversing the
order conjugates GSR to itself, so either end works.

If there are other passes, choose a uniform Z place and a uniform X card
independently. The extra passes within those packets preserve the uniform
choices, and Y touches neither reading. Thus the same reasoning applies
with averaged rows and columns. Test avoidance and these two readings
jointly. Data processing gives

\[
 \mathrm{TV}\ \ge\ 1-\sum_{i,j}\min(p_iq_j,Q/(st)).
\]

Adding a pass applies a doubly stochastic matrix to one distribution
(the pass matrices are powers of the same matrix). By concavity of the
clipped sum this can only raise overlap. For a budget \(R\), maximize
over \(r+u=R\) with extreme readings and \(r+u=R-1\) with averaged
ones, then over the possible sizes. A size pair with \(Q\) below the
best overlap so far cannot improve it, and \(Q\) decreases in \(z\).

On 52 cards with \(m=50\) and at most six passes this gives TV at least
\(0.444904\ldots\). At either headline target two cuts therefore require
at least seven passes. Three or more cuts still require five passes by
support. The reference price floor is \(\min(2\cdot4+7\cdot3,
3\cdot4+5\cdot3)=27\) seconds. The planner tries up to two extra passes
for hands up to 100 to limit matrix costs.

## Checks

Run `python -m pytest -q tests/test_cut_obstructions.py`. The tests
enumerate physical cuts and ordered stacks up to four cuts with all
possible in-hand permutations on small decks. They also compare terminal
orders to a separate maximization, interval weights to literal sums, and
the endpoint test to exact forward riffle laws.
