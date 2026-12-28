# Ordered draws from an arbitrarily large pile

**Paper proof and exact Python.** With hands of 50 the
[player rule](../../big-piles.md#seven-or-25-draws-from-any-size-pile)
has TV at most 0.099153 for the first seven cards and 0.328978 for
the first 25. The same script serves both. Assume enough space, exact
counts and independent forward binary GSR riffles throughout.

## The rule

For \(n>50\), split into near-halves of sizes \(a,b\), apply the rule
to each, take the top 25 from each and combine them. At \(n=51\)
take 24 from each instead, so each leaves a reserve. Riffle the combined
packet. At \(2\le n\le50\) just riffle the pile. Each packet passed
upward is large enough. Leave all unused cards under the result, and
put the smaller half first when joining packets above the bottom level.
At the bottom level put the larger half first. Either fixed order gives
the same bounds. A single card requires no work.

Let \(H\) count the levels of riffles on the longest branch, including
both ends. It is one plus the number of times one must halve \(n\),
rounding up, to reach at most 50. Use \(14+j\) riffles throughout,
where \(j\ge0\) is least with \(H\le8\cdot4^j\). No choices depend
on the cards or the outcomes of earlier riffles.

## The ideal law

Replace all local shuffles by independent uniform permutations. For
\(d\) ordered draws write \(Q(d)=\sum_w P(w)^2/U(w)\), where \(P\)
is their law and \(U\) is uniform sampling without replacement from
the node's whole population. This is one plus chi-square. At leaves
and for zero draws the moment is 1. Write

\[
 h(a,b;d,i)=\binom ai\binom b{d-i}/\binom{a+b}d .
\]

For children of sizes \(a,b\) contributing \(u,v\) respectively,

\[
 Q(d)=\sum_{i=\max(0,d-v)}^{\min(u,d)}
 \frac{h(u,v;d,i)^2}{h(a,b;d,i)} Q_L(i) Q_R(d-i).
\]

Indeed, condition on the side of each draw. Given the number from the
left, both laws have the same uniform distribution on side words. Given
the word, each child's selected positions are uniform ordered samples
from its packet, independent between the two children. Uniform shuffling
at the child makes those samples equivalent in law to prefixes. The
reference samples from the original populations instead. The side word
can be recovered from the names, so summing the squared likelihoods gives
equality. This also explains how to merge any number of packets by
grouping them two at a time **in the calculation**. A uniform permutation
of the union induces independent uniform relative orders within its parts.

This recurrence avoids storing the distribution of all likelihood ratios
in the [exact TV calculation](2026-12-27-pooled-draws.md). It costs
quadratic work in the draw limit per binary merge, counting rational
operations. Cauchy gives TV at most \(\sqrt{Q(d)-1}/2\).

## One certificate for all deck sizes

The [integer and rational checks](../../../dev/human_shuffle_planner/check_recursive_pools.py)
construct simultaneous bounds \(Q(d)\le B_d\) for \(0\le d\le25\).

* \(B_0=1\). For one draw the two weights in the recursion sum to 1 for
  even \(n\) and \(1+1/(n^2-1)\) for odd \(n\). Follow a branch that
  maximizes the remaining moment. Going upwards, \(n-1\) at least
  doubles at each step and starts at 50 or more. The sum of excesses
  is at most \(S=4/(3\cdot50^2)\). The product is at most
  \(1/(1-S)\le 1+1/1800=B_1\), by expanding the geometric series.
* Use induction on \(d\), then on deck size. For 51 and 52 cards compute
  directly from two leaves. For every larger size the children have sizes
  \(x+a,x+b\) with integer \(x\ge0\) and \((a,b)=(26,27)\) or
  \((27,27)\). Each supplies 25. Multiply the desired recurrence
  inequality by \(D=(x+a)_d(x+b)_d\) with falling factorials. The
  multiplier for \(B_i B_{d-i}\) becomes the polynomial
  \[
  \frac{h(25,25;d,i)^2}{\binom di}
  (2x+a+b)_d (x+a-i)_{d-i}(x+b-d+i)_i.
  \]
  The two endpoint terms are linear in \(B_d\). Subtract their
  coefficients from \(D\), obtaining a polynomial \(T\) whose
  coefficients the checker verifies are all positive. The remaining
  terms form \(F\) using smaller draw counts only. Take \(B_d\) at
  least the largest coefficient ratio \(F_i/T_i\) in both parities
  and at least the two small cases, rounding **up** to a millionth.
  Thus \(B_d T-F\) has nonnegative coefficients and is nonnegative
  for every \(x\ge0\). The children at the two endpoints have fewer
  cards, which closes the induction.

This yields \(B_7=255651/250000\) and \(B_{25}=1321547/1000000\).
For a shorter prefix use projection. If fewer than the requested number
of cards exist, the pile is a single leaf and the ideal error is zero.

## Which finite riffles contribute?

For a local permutation of size \(s\) let \(L\) be its GSR likelihood
ratio against uniform. Its uniform second moment is \(1+\chi_s^2\).
Trace the desired output positions backwards from the root. Reveal the
whole local permutation only at nodes hit by these paths. A node's
selection is determined before its own permutation is revealed. The
drawn names are a function of the transcript, since all other actions
are fixed.

Under either model, conditional on past reveals, the next level consists
of independent permutations of the specified sizes. Hence the transcript
likelihood ratio is the product of the revealed ratios. At each level
the conditional second moment of its new factor is bounded by the product
of the largest \(d\) local second moments there (or all if fewer). Iterate
conditional expectation on the squared running product. This proves the
product bound even though the visited nodes are random. Apply Cauchy and
project to the observed draws. Add this TV error to the ideal one by the
triangle inequality. The physical script still performs **every** shuffle.

For a uniform bound on the local errors, put \(A=2^r\) for \(r\) passes.
From the Eulerian GSR law, with \(E(s,k)\) the Eulerian numbers,

\[
 s!\, A^{2s}(1+\chi_s^2)=
 \sum_k E(s,k)\prod_{i=0}^{s-1}(A+i-k)^2.
\]

For each \(2\le s\le50\) the checker subtracts the right side from
\(s!(A^{2s}+11000 A^{2s-2})\) and verifies every coefficient in
\(A-2^{14}\) is nonnegative. Thus \(\chi_s^2\le11000/4^r\) for **all**
\(r\ge14\). There are at most \(dH\) reveals. Their excesses sum to
at most \(z=8d\cdot11000/4^{14}\). The product bound is at most
\(1/(1-z)\), giving total TV at most
\[
 \tfrac12\left(\sqrt{B_d-1}+\sqrt{z/(1-z)}\right).
\]
The reported decimals use upward rational square roots.

## Particular decks

The [planner](../../../experiments/human_shuffle/draws.py) uses
[exact moments](../../../experiments/human_shuffle/pool_bounds.py)
for the actual sizes instead. It can stop splitting sooner and pool a
wider group of hands directly. These variants use the same recurrence
and reveal argument, with their own checks. The all-size constants above
are for binary splits only. The planner replays every action with the
profile, rejects infeasible layouts, and compares the certified times.
The [ordered-draw lower bound](2026-12-27-pooled-draws.md) applies to
all fixed scripts for the same prefix. The search does not establish
optimality.

Run from the repository root with the project Python environment.

~~~bash
python3 dev/human_shuffle_planner/check_recursive_pools.py
PYTHONPATH=. python3 tests/test_draw_pools.py
python3 -m experiments.human_shuffle.draws --unproved --recursive \
    --profile examples/profiles/reference_constant_time.json --n 2000 --draws 7 --epsilon 1/10
~~~
