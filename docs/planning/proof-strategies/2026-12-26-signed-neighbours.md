# Signed neighbours: a lead for a larger minimum (task E2)

**Status: dropped 2026-12-26, no bound has moved.** One pair set aside and put back exchanged, with one pass before and one after, leaves 49/64 - 1/4 = 0.516 at 6 passes
and N=52, below the 0.561 that the argument needs at 1/100. So it does not force a seventh pass. Tool: `dev/human_shuffle_planner/signed_neighbours.py`.

Statistic: Z = #(gaps with c directly above c+1) - #(gaps with c+1 directly above c). Uniform has E Z = 0. The bound in use counts surviving
neighbours without signs, so it must beat the natural spread of that count; a signed count need not, which is why more passes might be forced.

**Holds (short argument, and exact on 190 random scripts of 5 and 6 cards).** Follow a gap of the final deck backwards. If its two cards came
from different packets in some riffle, both orders are equally likely, so the gap counts 0 on average. What is left: gaps no riffle made, that is
original neighbours (+1 each) and joints of stacks. With r passes on every card and no stack, E Z = (N - 1) / 2^r.

**Fails.**
1. *A joint is worth at most about 2^-passes, for every script.* Cards held out of the riffles keep their bias: with 4 cards one joint cancels
   everything (cut 0|1|23, riffle 23 six times, stack in reverse order: E Z = -94.5 / 64).
2. *A pair first separated by a riffle counts 0.* False: a card that drops between two cards of one packet separates them and keeps their order.
   Exact counterexamples on 4, 5 and 6 cards.
3. *One pass halves every antisymmetric statistic of two places.* False: the norm is 3/4 at 4 cards and 1 - 2^-(n-2) in every case run up to 26
   cards, worst for the top and bottom card.

**Theorem (paper proof + exact Python, no review; `tests/test_signed_neighbours.py`).** Riffle one pile of n consecutive cards j times. For any
two places at distance d, let g_j(d) = P(the lower card is the next one) - P(it is the previous one). Then |g_j(d)| <= 2^-j, with equality at
d = 1. So a joint of two places of one evenly riffled pile is worth at most one surviving gap.

*Proof.* Write B_m for a fair binomial variable. Follow the two places one pass back. With equal letters the distance becomes 1 + B_{d-1}. With
different letters it becomes d + M in one order and 1 + M in the other, M = B_{n-d-1}. Hence
g_{j+1}(d) = E g_j(1 + B_{d-1}) / 2 + E[g_j(d + M) - g_j(1 + M)] / 4, and g_0(d) = [d = 1].
1. *g_j is nonincreasing:* 1 + B_{d-1} and d + M grow with d, and 1 + M falls. So the largest value is g_j(1) = 2^-j.
2. *s_j(d) = g_j(d) + g_j(n - d) >= 0:* reflecting the binomials gives s_{j+1}(d) = (E s_j(1 + B_{d-1}) + E s_j(1 + B_{n-d-1})) / 4.
3. By 1 and 2 the least value is g_j(n - 1) >= -g_j(1) = -2^-j. QED

**Open.** (a) Done, above. (b) Scripts that hold cards out: they pay cuts and stacks for it, and the pairs and places involved are few or known, so weights on Z that depend
on the script may remove them. Not worked out. (c) From E Z to TV: Z is unbounded, so its tail under the script's law must be controlled.
Both are needed before L can move.
