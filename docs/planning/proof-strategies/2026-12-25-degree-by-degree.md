# Degree by degree: the plans may need a quarter to a third fewer riffles

A lead with numbers, **not a bound**. No planned time uses it yet.

## What the numbers say

The two-sided certificate wants every phase nearly ideal, 8 to 13 passes per pile. An L2 distance splits over the irreducibles of S_N.
Those of degree 1 and 2 (first row N-1, N-2) all occur in the ordered pairs of cards, so their share of a whole plan can be computed from
the two-card kernel (`dev/human_shuffle_planner/few_card_distance.py`, floating point). Two piles of 50, half of each exchanged:

| passes per pile and phase | passes | half the L2 distance, degrees 1 and 2 | the planner's plan now |
|---|---|---|---|
| 5,5,5,5 | 40 | 6.3e-3 | 60 passes at 1/100 |
| 7,9,7 | 46 | 6.2e-3 | 60 |
| 6,7,7,6 | 52 | 8.0e-4 | 80 passes at 1/1000 |
| 7,8,8,7 | 60 | 2.1e-4 | 80 |

If degrees 3 and up can be shown to be small for such plans, N=100 falls from 202 to about 150 to 160 s and from 271 to about 190 s. It is not known
yet whether they are, and an L2 distance can be large where the TV is not. Decks of more piles have not been computed.

Why it looks possible: one pile of 50 cards after r passes, L2 share by degree, and the operator norm.

| r | degree 1 | 2, order free | 2, order matters | 3 and more | norm, degree 1 | norm, degree 3 and more, at most (*) |
|---|---|---|---|---|---|---|
| 5 | 0.42 | 0.75 | 9.4 | 3180 | 0.089 | 0.42 |
| 6 | 0.10 | 0.053 | 2.4 | 7.4 | 0.046 | 0.020 |
| 7 | 0.026 | 3.4e-3 | 0.62 | 0.24 | 0.023 | 3.6e-3 |
| 8 | 6.5e-3 | 2.2e-4 | 0.16 | 0.013 | 0.012 | 8.4e-4 |

(*) sqrt(share / smallest dimension). The sign and its product with degree 1 have smaller dimensions; `operator_error` bounds them on their own.
From 6 passes on, the statistics of three and more cards are the best mixed ones, though they hold most of the L2 distance. The present certificate
charges them the full distance (L1) or lets an error use up both routes beside it (L2, section 3b of the 12-24 note).

## A certificate to try

Let H be the product of the S_s of the piles and P_D the projection of L2(S_N) on the irreducibles of H with degree k_u in pile u, D = (k_u).
A phase A commutes with every P_D, and its norm there is at most nu(D) = prod nu(k_u). With S = sum nu(D) P_D, A = S^1/2 C S^1/2 and |C| <= 1. So a
plan is a product of contractions and of blocks S^1/2 T S^1/2, one per route, as in the ideal chain with S in place of the projection e.

1. On an irreducible of degree J, |S^1/2 T S'^1/2|_HS^2 = Tr(S T S' T^-1). Let q_J be the trace on J-tuples without the lower degrees. As in
   the ideal case the share of degree J after R routes is at most C(N, J) q_J^R. Degrees 1 and 2 need the exact product as above.
2. Dominate P_D by "freeze k_u random cards of pile u and make the rest uniform": F_k has eigenvalue f/d_mu on degree k (d_mu the dimension of mu,
   f that of mu without its first row), so nu P_k <= nu max(d_mu / f) F_k. For fixed frozen cards the route is an ideal route of a finer
   table, the frozen cards being piles of one card, and its traces are known.
3. The weights are the difficulty: sqrt(share * C(s, k)) for degree k, about 50 for pairs and 370 for triples at 6 passes. Removing the lower degrees needs
   the trace itself, not an upper bound, because the inversion alternates in sign.

First test: two piles of 50, J = 3 and 4, 6 passes. If q_J < 1e-3 there, go on to all J and then to ten piles. If not, sharpen step 2
for J = 3 with the exact three-card kernel.

## Freezing random cards (2026-12-26)

Step 2 loses because nu P_k <= w F_k makes F_k act on the lower degrees too: for pairs w is about 54 at 6 passes. Allow weights of either sign instead.
F_k (freeze k random cards of the pile, make the rest uniform) is 0 above degree k and nearly a scalar on each degree. So sum_k w_k F_k, solved from the top
degree down, has smallest eigenvalue nu(k) on degree k; the spread inside a degree is below 1% at 7 passes. The trace is linear in w and is computed for fixed
frozen sets, so nothing is lost there, and the lower degrees can be removed exactly. `dev/human_shuffle_planner/frozen_trace.py` does J <= 8 for
two piles of 50, half exchanged. Share of degree J, bounded by C(N, J) times the product of the clean traces of the routes; 4 eps^2 = 4e-4 at 1/100:

| passes | J=1, 2 exact | 3 | 4 | 5 | 6 | 7 | 8 | half the root |
|---|---|---|---|---|---|---|---|---|
| **8,12,8 (56)** | 5.4e-5 | 6.5e-5 | 4.1e-5 | 3.4e-6 | 9.2e-7 | 1.0e-7 | 1.7e-8 | **6.4e-3** |
| 8,11,8 (54) | 5.9e-5 | 3.6e-4 | 4.5e-4 | 5.9e-5 | 3.2e-5 | 5.4e-6 | 1.4e-6 | 1.6e-2 |
| 7,13,7 (54) | 5.4e-5 | 4.4e-4 | 2.9e-4 | 6.3e-5 | 2.5e-5 | 6.6e-6 | 1.6e-6 | 1.5e-2 |

**The passes belong in the middle phase.** Even splits hid this: 9,9,9 has 1.4e-2 in degrees 3 to 8. With 8,12,8 the planner's 60 passes at 1/100 would become 56,
202 -> about 190 s. Evidence: floating point only. The norms are computed from the one- and two-card kernels and the total chi^2 (degree 3 and 4: rest of the
chi^2 over the smallest dimension). Check: without frozen cards q_2 = 1/98^2, the known value. Four phases have not paid so far: 7,10,10,7 (68 passes) gives 2.7e-2 with rough norms.

**Missing before this is a bound:**
1. Degrees above 4 inside a pile. With only share / dimension as norm, ten cards in one cell would already cost about 1e-2, too much. Needed: the share of each
   degree k of r riffles, or a norm bound falling like 2^(-r k / 2).
2. Statistics of more than 8 cards, all J up to 100. With item 1 the traces should keep falling; not computed.
3. The argument written out with proof, brute force on small piles, and exact or padded arithmetic.

**Room for more.** The bound charges the norm of the first and last phase in every direction, but Tr(A* A T M T^-1) with M central only sees the average of A* A over
conjugation by S_25 x S_25 in each pile. For J = 2 at 7,9,7 the exact end phases lower the clean trace of a route from 1.1e-2 to 3.0e-3, and then only the middle
phase counts (9,9,9 gives the same). So 7,11,7 or 7,10,7 (50 or 48 passes) may do. Not computed for J >= 3.

What degrees 1 and 2 alone allow: about 150 to 160 s at 1/100 and 190 s at 1/1000, against L = 59. So X <= 3 at 1/1000 needs a larger L as well.
