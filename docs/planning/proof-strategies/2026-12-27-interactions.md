# A lower bound from collisions between riffle histories

**Paper proof and exact Python.** See [bounds.py](../../../experiments/human_shuffle/bounds.py)
and [exact enumeration tests](../../../tests/test_interaction_masses.py).
The result applies to independent GSR passes and fixed handling.
Random counts, clumping and retries change the noise law.

## Count how much mass can fit

Write \(M=n!\). Any deterministic map from an input distribution with
atom masses \(p_i\) to deck orders gives full-order distance at least

\[
  1-\sum_i\min(p_i,1/M).
\]

Indeed TV is one minus the total overlap with uniform, and combining
atoms cannot increase the sum of their clipped masses. This can improve
the support bound whenever some histories are too likely. It works with
any uniform target, including ordered prefixes with \(M=n!/(n-k)!\).

Take the independent inputs to be **position permutations**. A pass
on \(s\) cards has one identity of weight \(s+1\) and \(2^s-s-1\)
other permutations of weight one, with denominator \(2^s\). A smaller
pile can use a position permutation drawn on the maximum allowed size.
Invert to stable sorting by iid labels, delete the surplus original
indices from the sorted list and invert back. The labels retained are
still iid. This is a deterministic map, also for several passes combined
by using labels with more bits. So it suffices to upper bound overlap
using the maximum size for every independent input.

## Charge the interaction of passes

A pile lives from its creation to the next cut or stack involving it.
Moves preserve it. Passes on that pile commute with everything on
disjoint piles. If \(R>0\) passes use at most \(B\) such lifetimes, we
can combine at least \(t=\lceil R/B\rceil\) consecutive passes in one
lifetime into one random permutation. With \(C\) cuts there are exactly
\(C\) stacks. A cut creates two piles, a stack one. Including the initial
deck gives \(B\le 3C+1\). If the deck exceeds capacity then both the
initial and final deck are unusable, giving \(3C-1\) for \(C\ge1\).
A plan family can have a tighter limit.

For the combined batch, put \(a=2^t\). For each inverse descent count
\(d\) there are \(A(s,d)\) permutations of weight
\(\binom{a+s-1-d}{s}\) by the riffle law, denominator \(a^s\).
For the remaining \(u=R-t\) single passes, histories with exactly \(j\)
identities have multiplicity \(\binom uj(2^s-s-1)^{u-j}\) and weight
\((s+1)^j\), denominator \(2^{su}\). Multiply these two lists and
apply the clipped sum. Without a batch limit take all passes singly.
Increasing R either adds one independent input or convolves the large
batch with one additional independent permutation. The first splits
atoms and the second averages permutations of the probability vector.
Both increase overlap weakly by concavity, justifying binary search.
With only one batch on a smaller pile the floor can never drop below
\(1-s!/n!\).

## Effect on lower bounds

With 100 cards, hand limit 7, TV 1/10, support requires 76 passes and
clipped mass requires **79**. With at least [83 cuts and stacks](2026-12-27-cut-obstructions.md)
this raises the reference-price time lower bound from 560 to **569** seconds.
At hand limit 50 both unrestricted counts are 11. Under a two-batch
limit the clipped test requires 14, still only a necessary condition.
With one batch covering the whole deck it recovers exact one-pile TV.
The planner takes the maximum with its other lower bounds, and applies
the batch limit separately from the support of a single pass.
