# Signed neighbours: a lead for a larger minimum (task E2)

**Status: open. No bound has moved.** Tool: `dev/human_shuffle_planner/signed_neighbours.py`.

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

**Survives (floating point only).** For one pile of 6, 26 or 52 cards and 1 to 14 passes, the bias of *any* two places is at most 2^-j after j
passes, with equality for neighbours. So a joint of two places of one evenly riffled pile is worth at most one surviving gap.

**Open.** (a) Prove that bound; it needs a class of statistics that contains the neighbour statistic and is halved, not all of them.
(b) Scripts that hold cards out: they pay cuts and stacks for it, and the pairs and places involved are few or known, so weights on Z that depend
on the script may remove them. Not worked out. (c) From E Z to TV: Z is unbounded, so its tail under the script's law must be controlled.
All three are needed before L can move.
