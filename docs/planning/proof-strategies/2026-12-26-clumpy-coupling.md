# Clumpy riffles of a full hand: a bound by coupling

**Status: paper proof + Python in doubles with a margin for rounding; no person has reviewed it; not in Lean.**
Code: `experiments/human_shuffle/pair_coupling.c`, `clumpy.py` (`coupled`), `clumpy_plans.py`. Tests: `tests/test_clumpy_riffles.py`.

A pass over n cards is a word w of n letters, P(w) = 1/2 s^(agreements) (1 - s)^(disagreements), s = `stay`. A riffle and its inverse are equally
far from uniform after r passes, so follow the inverse: cards with letter 0 go on top, those with letter 1 below, orders kept.

**Claim.** Let V_r(p, q) bound the distance between the laws after r inverse passes from two decks that differ by exchanging the cards in places
p < q. V_0 = 1 will do. Given V_r, both of these bound the distance for r + 1, so their minimum does:
1. *Same word.* Places p, q go to p', q', and the decks again differ by an exchange: E V_r(p', q').
2. *Exchange.* If the letters at p and q are equal, use the same word. If they differ, let w* be w with these two letters exchanged. The map is
   an involution, so with probability min(P(w), P(w*)) the second deck may use w* for w; on the rest it uses w. With w*, each of the two cards has
   the same letter in both decks. One moves past the B cards of its packet between p and q, the other past the q - p - 1 - B others. So the decks
   differ by q - p - 1 exchanges of neighbours, none if q = p + 1, at the places the code sums over.

The choice may depend on anything that w and w* share.

*Triangle.* The exchange of p, q is that of p, k, then k, q, then p, k. So V_r(p, q) <= V_r(p, k) + V_r(k, q) + min of the two.

*Uniform order.* It is a product of exchanges (i, J_i), J_i uniform on 0..i, so TV_r <= sum over i of the mean of V_r(J_i, i). The card may also
pass its neighbours one by one. The code takes the smaller for each i. For s = 1/2 only neighbours matter, V_r(i, i+1) = 2^-r, and the
bound is at most n (n - 1) / 2^(r+1), the known one.

*Piles.* A plan with imperfect pile shuffles is within the sum of their errors of the plan with perfect ones. Put perfect ones back one at a
time, the last first. When it is the turn of a pile in phase j, all later phases H are perfect already.

*Later phases undo errors* (`clumpy_plans._rules`). Exchange the cards in places x, y of that pile before H. Let E be the event that H brings both
into the same riffled pile. The shuffle there is uniform, so given E the law of H does not change if x and y are exchanged first. Hence the two laws
differ only on the complement, by P(not E) times the distance of two laws of decks that differ by that exchange. In the inverse order H comes first and
the imperfect passes after it, so an exchange of x, y costs at most P(not E) V_r(x, y).
Now build the uniform order of the pile place by place, in any fixed order o_0, o_1, ... of its places: t_k exchanges o_k with o_J, J uniform on 0..k.
Compare t_1 ... t_(k-1) with t_1 ... t_k. On the side of V_r this is the exchange of o_J and o_k. On the side of H it is the exchange of o_k with the
place to which t_1 ... t_(k-1) sends o_J, which is uniform on o_0..o_(k-1) and independent of J. So the averages factor, and the error is at most

    sum over k of k / (k + 1) * (mean of P(not E) for o_k and a random earlier place) * (mean of V_r(o_i, o_k) over i < k).

Places of one block go to the same pile, so P(not E) = 0 there if that pile is riffled. The largest block comes first in the order. P(not E) for two
blocks follows from the table, since two cards in different piles are at independent uniform places after a perfect phase. A pile that rests forgets
nothing itself, but moves on as one block.

*Rounding.* All terms are products and sums of numbers >= 0. The one difference, |P(w) - P(w*)|, is raised by 1e-15 of its terms. A pass adds a
relative error below 1e-12, and at most 1000 passes are followed; `MARGIN` is 1e-8.

**How loose the original insertion bound is.** Passes for 50 cards at 1/100 ; 1/1000: stay 1/2: 16 ; 20. 0.55: 91 ; 115. 0.6: 192 ; 244. 0.7: 549 ; 699. On 5 cards at 0.6 it
says 22 where 11 are enough. The reason: a neighbour pair whose letters differ is thrown about half a deck apart when both cards stick to their
other neighbours, and a distant pair needs several lucky passes to meet again. For 0.55 that turns a rate of 0.55 per pass into 0.91.
A better coupling for this one case is the way to improve every number. Choosing between 1 and 2 word by word instead of pair by pair gains nothing.

## From pair distances to TV using short cycles

The insertion argument above can pay for an expensive exchange when
two cheaper ones would do. Here is a second bound using the very same
matrix V. It applies to any shuffle whose law on positions is independent
of the names of the cards.

Start one deck in order and the other in a uniform random permutation.
The second deck stays uniform. Conditional on the starting permutation,
factor it into exchanges of positions. The triangle inequality charges
at most the sum of V along that path, since the two decks at each
step differ just by the given exchange, regardless of their other cards.
Take expectations. The expected number of cycles of length k in a
uniform permutation is 1/k, by counting the ways to choose the k cards,
put them in cyclic order, and permute the rest. Each such cycle is
uniform on distinct positions. Choose its starting point uniformly.

Let C(h) bound the expected cost of a uniform h-cycle. For two positions
average V over unordered pairs. On three, any two edges realize the
cycle in one of their two orders, so take the two cheapest. For four,
write a, b, c, d for the successive side costs and x, y for the costs of
the diagonals joining vertices 1 and 3, and 2 and 4. Use the cheapest of

* any three consecutive sides,
* x + min(a,b) + min(c,d),
* y + min(a,d) + min(b,c).

For example, multiplying (1234) on the right by (13) gives (14)(23).
Multiplying on the left gives (12)(34). To obtain the mixed choices,
use the diagonal in the middle of the product. In right-to-left
composition, (12)(13)(14) and (34)(13)(23) both give (1432), so
reversing either product gives (1234). Equivalently each star can
realize either orientation by ordering its edges. Average over the
three cyclic orders up to reversal for each four-element set.

A k-cycle is the product of its first h entries as a cycle and the
cycle from entry h through k, with just entry h shared. Both factors
have uniform marginal laws. Consequently, set B(1) = 0 and use

    B(k) = min over 2 <= h <= min(k,4) of C(h) + B(k-h+1).

The resulting bound is the sum of B(k)/k. The code takes the smaller
of this and the insertion bound on each pass. A weighted comparison
through later phases still uses the original insertion argument.
Nested partial sums keep the number of additions along each input
path below 400 for the supported pile sizes up to 63.

On 50 cards at stay 0.55 this changes the bound after 90 passes from
0.010384 to below 0.009892. This saves one pass at 1/100. It leaves
the slow decay of V itself as the main source of slack.
