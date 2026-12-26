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

**How loose.** Passes for 50 cards at 1/100 ; 1/1000: stay 1/2: 16 ; 20. 0.55: 91 ; 115. 0.6: 192 ; 244. 0.7: 549 ; 699. On 5 cards at 0.6 it
says 22 where 11 are enough. The reason: a neighbour pair whose letters differ is thrown about half a deck apart when both cards stick to their
other neighbours, and a distant pair needs several lucky passes to meet again. For 0.55 that turns a rate of 0.55 per pass into 0.91.
A better coupling for this one case is the way to improve every number. Choosing between 1 and 2 word by word instead of pair by pair gains nothing.
