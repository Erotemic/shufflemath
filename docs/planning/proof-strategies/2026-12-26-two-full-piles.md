# Two full piles: a certificate by degree

Status: **paper proof + Python in which every number is an upper bound** (fractions, or floating point with a proved error bound, see Rounding); not in Lean, not reviewed by a person.
Code: `dev/human_shuffle_planner/two_full_piles.py` (3 minutes), plans in `experiments/human_shuffle/full_piles.py`.

| Deck | passes of pile 1 / pile 2 by phase | passes | TV at most | time |
|---|---|---|---|---|
| N=100, 1/100 | 7/7, 11/10, 7/7 | 49 | 9.75e-3 | 169 s |
| N=100, 1/1000 | 7/7, 10/10, 10/10, 7/7 | 68 | 7.61e-4 | 235 s |
| N=99, 1/100 | 7/7, 11/10, 7/7 | 49 | 9.58e-3 | 169 s |
| N=99, 1/1000 | 7/7, 10/10, 10/10, 7/7 | 68 | 7.29e-4 | 235 s |

Piles of s_1 and s_2 cards (50 + 50 or 50 + 49). A plan is A_0 T A_1 T ... T A_R: A_j riffles both piles, T exchanges the lower halves; T = T^-1.
H = S_s1 x S_s2, and Y = H n THT is the product of the symmetric groups of the four cells (half piles).

## Proof

TV <= 1/2 |P - 1|_2, and |P - 1|^2 = sum over the irreducibles V_lambda of S_N other than the trivial one of d_lambda |lambda(plan)|_HS^2. Degree J = N - lambda_1.

1. **Degrees 1 and 2** occur in the functions of an ordered pair of places, so the kernels of one and two cards give their share exactly.
2. **Norms.** On an irreducible of H of degrees (k_1, k_2) the operator of a phase has norm at most nu(k_1) nu(k_2), nu(0) = 1. nu(1) is the norm of the one-card kernel, nu(2)
   is sqrt(share / dimension) on each of the two irreducibles, and for k >= 3 nu(k) = sqrt(chi_m / dmin(k)), m = ceil(k/2) (lemma in the
   [12-25 note](2026-12-25-degree-by-degree.md)); for k >= 2 this bounds the HS norm on the irreducible too. Let h(k) bound the squared HS norm: h(0) = 1, h(1) the squared HS norm
   of the centred one-card kernel, h(k) = nu(k)^2 for k >= 2. Let S be the operator nu(k_1) nu(k_2) on each isotypic part. It commutes with C[H], so A = S^a C S^(1-a) with |C| <= 1.
3. **Routes.** Put half of every inner S on each side and leave the end phases whole. On V_lambda

       |lambda(plan)|_HS^2 <= t_1 t_2 ... t_R,  t_1 = Tr(A_0* A_0 T S_1 T), t_i = Tr(S_(i-1) T S_i T), t_R = Tr(A_R A_R* T S_(R-1) T),

   since |X_1 ... X_R|_HS is at most the product of the HS norms.
4. **End phases.** T S_1 T is central in C[THT], so it commutes with Y, and A_0* A_0 may be averaged over conjugation by Y. Take a component of a pile of degree k, restricted to its
   two cells. By Schur the average is B x identity on (multiplicity space) x (rho x sigma), and Tr(B) d_rho d_sigma <= h(k). So the average is at most

       M_0 D,   M_0 >= h(k) central in C[H],   D = 1 / (d_rho d_sigma) on each pair of cells, central in C[Y];

   the two commute, so any larger M_0 and D will do. This is where the plans gain over charging nu(k)^2 in every direction.
5. **Degrees 3 to 8.** For J + i <= N the functions of J places hold V_lambda of degree i exactly C(J, i) f^mu times (mu is lambda without its first row). So
   removing lower degrees from the traces on J places by binomial inversion leaves q_J = sum over degree J of f^mu t_lambda. With d_lambda <= C(N, J) f^mu
   the share of degree J is at most C(N, J) q_J(1) ... q_J(R).
   *Weights.* S, M_0 and D are replaced by larger sums of w_k F_k, F_k = "freeze k random cards of the pile (cell), mix the rest". F_k vanishes above degree k, and its
   eigenvalue on a shape is the number of ways to remove a horizontal strip of s - k boxes, weighted by dimension, over the dimension. The weights are solved from degree 8 down
   (either sign). Higher degrees inside a pile do not occur in V_lambda of degree at most 8. For D use the least dimension of each degree.
   *Traces.* A trace on J places is a sum over x and y of M(x -> y) M'(y -> x); y_i lies in the cell of x_i. For a central M the entry depends only on the numbers of cards that stay, that
   move, and of new places used in the pile. For M_0 D (x -> u by D, u -> y by M_0) it does not, but only its sum over all x, y with given numbers is needed. Let L be the frozen places of D and K
   those of M_0 in one cell. A card in L stays under D; a card in K stays under M_0. Sort the places by membership in K and L, choose x and y by class, and count the u with u_i = y_i where u_i is
   in K: a product of falling factorials, with inclusion and exclusion over the cards whose place is in both x and y but not their own (`cellmoves`).
6. **Degrees above 8, together.** Now the weights must work in every degree: w_k = bound(k) C(s, k) for k > 14, not negative and enough, since F_k has eigenvalue f^nu / d >= 1 / C(s, k)
   on degree k; below that they are solved. The trace on all functions of the deck is

       T = N! x (value of M_0 D T M_1 T at the identity) = N! sum over y in Y of (M_0 D)(y) M_1'(y^-1).

   On Y, F_k of a pile is a sum of products of the F_i of its cells, and class functions of a cell pair up by orthogonality of characters. So T is a product of 26 x 26 matrices whose entries are
   sums over the 1958 irreducibles of S_25, with the exact 1 / d_rho from D. sum d_lambda t_lambda = T and t_lambda <= T / d_lambda, hence

       share of degrees > 8 <= T_left * max(T_right / d_min, e).

   With four phases S_1 and S_2 go whole to the first and the last route, squared, and the middle has norm at most 1. d_min is the least dimension over
   shapes with rows and columns of at most N - 9 boxes: by conjugation let the first row be the longest line and use `log_min_dims`. For shapes with a longer column use |X_1 X_2|_HS <= |X_1|_HS |X_2|;
   they restrict to H with k_1 + k_2 >= N - 10, where e = max nu(k_1) nu(k_2) bounds |X_2|^2 and is negligible.

## Rounding

- *Kernels of one and two cards*: products of nonnegative matrices in doubles. Each entry has a relative error of at most (number of terms) x 2^-53 for any order of summation, so r passes of s cards
  are off by at most r (6000 + s^2) units and the plan by about 1e-11, relative. Centring and averaging over the two orders are projections, so a norm is off by at most this times the norm
  of the kernel, about 1. This assumes that the BLAS multiplies by the definition (OpenBLAS does; no Strassen).
- *nu(1)*: t^2 - A^T A is shown positive definite in fractions. Roots and all other bounds are fractions rounded up.
- *Weights*: rounded to 45 digits, then checked in fractions against every shape.
- *Traces on 0 to 8 cards*: quad precision where every operation carries an error bound (`E` in the C++ file); integers are checked to stay below 2^113. The errors are below 2e-23, the values above 5e-12.
- *Trace on the whole deck*: fractions.
- *Least dimension*: logarithms in doubles, lowered by 1e-6; about a thousand operations on numbers below 400, so the error is below 1e-9.

## Checks

- `two_full_piles.py --check`: the traces on 0 to 3 cards and on all orders of 3 + 3 cards against explicit matrices, with random weights in every M and D.
  Then nine plans on 3+3, 4+3 and 4+4 cards against the law of all orders: the share of degrees 1 and 2 is below and the bound above the true value each time. (The bound is 2 to 165 times the true
  value there, so this tests validity on small decks, not sharpness.)
- With ideal end phases and D = 1, T = 6.3137, the known value.
- The lemma behind nu: `tests/test_degree_norms.py`, exact.

Not done: riffles that fail.

## What is left on the table

Did not fit, N=100: 48 passes as 7, 10, 7 (1.37e-2) or 6, 12, 6 (2.97e-2); 67 as 7, 10, 10 with 7/6 at the end (1.23e-3); 66 (1.60e-3 at best). J = 3 and 4 decide.
Degrees 1 and 2 alone would allow about 46 and 52 passes, so three-card patterns are now the place to gain at 1/1000: their exact share instead of a bound.
History: with nu(k)^2 for the end phases the plans were 8, 12, 8 and 8, 10, 11, 8 (56 and 74 passes). Averaging over the cells without M_0 is worse than that, since it charges h(1) to components
with rho and sigma trivial and k >= 2.
