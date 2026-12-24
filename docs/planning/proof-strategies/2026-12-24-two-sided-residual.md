# Two-sided residual: errors are damped from both sides, and mostly cancel

**Author:** Claude Opus 5.6, 2026-12-24. **Status:** paper proof, exact Python
(`experiments/human_shuffle/two_sided.py`), brute-force checks
(`tests/test_two_sided_residual.py`). Section 1 is in Lean for a plan split in two
(`plan_near`, `Shufflemath/HumanTime/Damping.lean`), and so is the first half of
section 2, one ideal phase before (`slices_near`, `slices_var`, `Slices.lean`). The second
half, two ideal phases on one side, and section 3 are not. No outside
review; a separate Claude agent checked it on 2026-12-24 (see the ledger).
Replaces the flat residual and the 2026-12-23 damped residual.

## Setting

A_0 T A_1 T ... T A_R acts on laws from the left to the right. A_j riffles pile
i r_ij times, T is a fixed route with cell sizes m_ij. Let e make every pile
uniform and A_j = e + N_j. Then e and T preserve the uniform law U, each row of
N_j sums to 0, and U N_j = 0. ||.|| below is half the L1 norm, maximised over
starting decks for kernels. c_k bounds the TV of e(Te)^k; c_0 = 1.

Expanding the product over the set S of phases that contribute N_j:

    A_0 T ... T A_R - e(Te)^R = sum over nonempty S of (product with N_j, j in S).

## 1. Contraction from both sides

Let g ideal phases separate an error from its neighbour or from an end of the
plan, and put gamma_0 = 1, gamma_g = min(1, 2 c_{g-1}).

- *After an error.* A zero-mass signed measure v satisfies
  ||v T(eT)^g|| <= gamma_g ||v||: any two starts of e(Te)^{g-1} end within
  2c_{g-1}.
- *Before the first error.* With mu the law after g ideal phases,
  mu N_j = (mu - U) N_j, and ||mu - U|| <= c_{g-1}. So
  ||mu N_j ...|| <= 2 c_{g-1} ||N_j ...||.

A term with S = {j_1 < ... < j_m} and gaps g_0, ..., g_m is therefore at most
2^{m-1} prod gamma_{g_i} prod ||N_{j_i}||. All 2^{R+1} - 1 terms are summed by a
short transfer recursion. Two points used silently above:

- e is idempotent, so the ideal phase next to an error can be split in two. A gap of g
  still gives gamma_g when one copy is used for the averaging in section 2.
- If two neighbouring errors both cancel across one gap, both first-order parts X_i go at
  once: X_1 M = 0 = M X_2 gives (N_1 - X_1) M (N_2 - X_2) = N_1 M N_2.

## 2. The leading error mostly cancels

The a-shuffle likelihood ratio (a = 2^r) is prod_{i<s} (1 + (s-1-d-i)/a), d the
number of descents. Its part of first order in 1/a is exactly

    x = (s/a) ((s-1)/2 - d) = (s/2a) sum_i sign(pos(i+1) - pos(i)).

So x is a sum of signs of *pairs of cards that were adjacent in the pile*.

**One ideal phase before.** Then the pile is made of slices m_1, ..., m_p, each
uniformly ordered given its contents. Pairs inside a slice average to 0. Only the
p-1 junctions survive, as the average sign of (a,b) over a in slice j, b in
slice j+1. In a uniform order these averages have variance
(m_j + m_{j+1} + 1)/(3 m_j m_{j+1}) and neighbouring covariance -1/(3 m_{j+1}),
so the total variance is

    V = (1/3) ( 1/m_1 + 1/m_p + sum_j 1/(m_j m_{j+1}) ).

Different piles are independent given the contents, so the first-order part has
norm at most (1/2) sqrt( sum_i (s_i/2a_i)^2 V_i ). For s = 50 in ten slices of 5,
sqrt(V) = 0.50, against sqrt(51/3) = 4.1 without the ideal phase.

**Two ideal phases on one side, equal piles, constant table.** Then the
first-order part vanishes. *After:* T sends the pair (a,b) to piles (x,y) with
weight antisymmetric in x,y, and all other cards symmetric in x,y. The next route
treats x and y alike, so the two signs cancel. *Before:* the slices at a junction
come from two piles u, u+1 whose contents are exchangeable, so P(a then b) =
P(b then a).

**The general rule (`_kill_depth`), equal piles, any tables.** Let the route after the error deal equal
slices inside groups of piles, and give the piles of each group places 1..w. The first-order part is a sum
over pairs x < y of places of mu_xy (card a in place x, b in y, less the reverse). Let s exchange x and y in
every group. In the error's group s flips the sign of mu_xy; the other groups are uniform slices, so
there s changes nothing. Hence mu_xy s = -mu_xy. Ideal phases commute with s. For the next route T:

- if T has the same rows after the exchange, s T = T on contents, so mu T = mu s T = -mu T = 0;
- if the columns of T with rows exchanged are its columns in another order s', then s T = T s', so
  (mu T) s' = -mu T, and the next route is asked the same question with s'.

The number of routes until every pair is gone is the depth k; k ideal phases after the error then
remove it. Before the error, read the routes backwards with transposed tables: a route whose
columns agree makes the law invariant under the exchange, and the pair sign averages to 0. The two
cases above are k = 2. A split pair gives k = 3: in `5e5` the cross step e carries the exchange of
two places over to all groups and the next 5 does not see it. Checked by enumerating all decks of
8 cards in 4 piles, both directions, with equality of the claimed and the true depth
(`test_first_order_error_cancels_across_split_pairs`).

**The second order, behind one ideal phase.** With c = (s-1)/2 - d the likelihood ratio is
1 + (s/a) c + C(s,2) (c^2 - E c^2) / a^2 + z, and z is of order a^-3. Averaging over the order inside each slice leaves
g = E[c^2 | contents]. Write c^2 as a constant plus half the sum of sign_i sign_j over pairs of gaps i < j. If gap i lies
inside a slice and shares no place with gap j, exchanging its two places flips the product, so its average is 0. If both lie
inside one slice, the average does not depend on the contents. So only pairs with a junction count, where the other gap is a
junction too or shares a place with it. Var g is then a finite sum: take two copies with the same contents and independent orders;
a product of two terms has at most four signs, so each connected part has at most five places, and all orders are enumerated.
For s = 50 the standard deviation of c^2 falls from 6.0 to 0.13 with ten slices of 5, to 0.04 with five of 10 and to 0.012 with
two of 25. (`descent_square_variance`, exact; equal to enumeration of all orders on seven small slicings.)
The first-order part is odd under reversing all values and the second is even, so they are orthogonal. z is not
averaged. With l_i, q_i, z_i the three L2 norms in pile i, w_i = sqrt(l_i^2 + q_i^2) + z_i bounds the averaged error of a pile, so

    ||N_j|| <= (1/2) sqrt( prod(1 + w_i^2) - 1 )                                    behind one ideal phase,
    ||N_j|| <= (1/2) sqrt( prod(1 + w_i^2) - 1 - sum w_i^2 + sum (q_i + z_i)^2 )     if the first order cancels, too.

Only an ideal phase *before* the error does this: the descents are counted along the pile as it was before the riffles, and
a phase after it does not mix those places. So the first phase of a plan keeps the bound below.

What remains otherwise is N_j minus its first-order part, computed exactly in L2. The code uses the
smaller of that and ||N_j||; in the second case nothing is subtracted.

## 3. Piles are independent, so errors add in chi^2

||N_j|| <= (1/2) sqrt( prod_i (1 + chi2_i) - 1 ): the square root of a sum, not a
sum. The remainder after removing first-order parts x_i is, exactly,
prod(1+chi2_i) - 1 - 2 sum E[L_i x_i] + sum E[x_i^2].
The piles' averaged errors of section 2 are independent as well, and the parts beyond one pile are at most prod(1+w_i^2) - 1 - sum w_i^2.

## 3b. The same terms in L2

Everything here is a product in the group algebra of S_N, so a term can be measured irreducible by
irreducible: ||x||_2^2 = sum d_lam ||x_lam||_HS^2, and ||a b c||_HS <= ||a||_op ||b||_HS ||c||_op. The L1 norm of
a density is at most its L2 norm, so for a term with errors in S

    TV part <= (half the L2 norm of the ideal stretches between the errors) * prod_{j in S} ||N_j||_op.

- *Stretches.* Routes are permutations, so norms ignore them. An error uses up the routes on both of its
  sides; between errors i < j the ideal piece is e (T e)^(j-i-2). The stretches are contractions on each
  other, so in each irreducible one gives its Hilbert-Schmidt norm and the others their operator norm.
  That is what the trace certificate already bounds for a word (`RoutingBound.l2`); only the
  exact degrees 1 and 2 become products over stretches. No cap at 1 is allowed here.
- *Errors.* A_j is a tensor product over piles, and N_j lives where some pile is nontrivial. All other
  factors have norm <= 1, so ||N_j||_op is the largest ||Q_r - e||_op of a single pile.
- *One pile, s >= 9 cards (`operator_error`).* Degree 1: the one-card matrix less 1/s, exactly, by powers of
  its one-pass matrix. The sign and the sign times degree 1: exchange the coin letters of two
  neighbours. If the letters differ, the sign flips and the followed card stays, so only words with equal
  letters in every couple count, and each entry is at most a^(-(s-3)/2). All other irreducibles have
  dimension >= s(s-3)/2 (Rasala 1977; also checked here for 9 to 50 cards by the hook lengths of every
  partition, `test_smallest_dimensions`; a profile with a larger cap relies on the citation), and d_mu ||.||_HS^2 adds up to chi^2.

The L1 bound of a phase grows like sqrt(p) s^(3/2) / a, this one is about 3/a for s = 50 whatever p is. Each
term takes the smaller one. Tests: the operator on all of S_3, S_4, S_5, the two-card chain of 10 cards, and
each of the 15 terms of a four-phase plan on all 8! decks.

**What limits it now.** An error in the middle uses up both adjacent routes and so breaks split pairs;
the middle phases still rest on section 2.

**Tried and dropped: L2 alone, with errors expanded over the piles they touch.** Write N_j as a sum over the
set W of piles in error; the routes beside it then only lose the piles of W, and their traces are
computable. It does not help. The norm of such a partial route is close to 1 in every low degree (one card in a
pile of W still shows which slice it came from), so it contracts nothing, and the other routes must pay
for all degrees. Prototype, 10 piles of 50, FFF, 10 passes everywhere: the single error in phase 1 alone gives
1.9e7, from degree 45; errors in all phases give 1e57. More routes do not cure it. Any improvement for
the middle has to use that the error touches few *cards*, not only few piles.

## 4. A resting pile

Two piles, M (the cap) and b = N - M <= M/2, with route table ((M-b, b), (b, 0)). Let
e' make only the big pile uniform. After a route the small pile is one slice of the
big pile, so its order is uniform given the contents, and on the next route it moves
as a whole into the big pile. Hence `e'(Te')^R = e(Te)^R` for R >= 1, and sections 1
and 3 hold with e' in place of e, with errors from the big pile only. In section 2 the
slice from the small pile may still be in its starting order at phase 1; it is
counted as b slices of one card, which is exact for a fixed order. The ideal chain is
the exact overlap chain on b-subsets.

The same holds beside several big piles, if the small pile swaps as a whole with a slice of one of
them (`_resting_table`): the argument only uses that the small pile is one slice of a uniform pile and
moves back as a block. The trace certificate then bounds the ideal chain. That chain is slow, so
this pays only for a remainder of one or two cards (N=101: 473 to 374 s at 1/100). Checked against
all 7! decks for piles 3, 3, 1 (`test_resting_pile_beside_two_piles`).

## Result

| Instance | before | now |
|---|---|---|
| N=500, 1/1000 | 4672 | **3688** |
| N=500, 1/100 | 3435 | **2814** |
| N=99, 1/1000 | 445 | **346** |
| N=52, 1/1000 | 418 | **283** |

Brute force on six small tables (equal and unequal piles) finds no violation.

## Lean shape

Sections 1 and 3 are statements about arbitrary finite kernels: a list of pairs
(real, ideal), a contraction coefficient for the ideal suffix, and U-invariance.
Section 2 needs only the a-shuffle likelihood already in the library.
