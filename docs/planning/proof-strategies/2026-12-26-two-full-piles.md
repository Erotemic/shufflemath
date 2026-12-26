# Two full piles: a certificate by degree

Status: **paper proof + Python in floating point** (doubles, quad precision for the traces); not in Lean, not reviewed by a person.
Code: `dev/human_shuffle_planner/two_full_piles.py`, plans in `experiments/human_shuffle/full_piles.py`.

| Deck | passes per pile and phase | passes | TV at most | before |
|---|---|---|---|---|
| N=100, 1/100 | 8, 12, 8 | 56 | 6.46e-3 | 60 |
| N=100, 1/1000 | 8, 10, 11, 8 | 74 | 8.82e-4 | 80 |
| N=99, 1/100 | 8, 12, 8 | 56 | 6.36e-3 | |
| N=99, 1/1000 | 8, 10, 11, 8 | 74 | 8.22e-4 | |

Piles of s_1 and s_2 cards (50 + 50 or 50 + 49). A plan is A_0 T A_1 T ... T A_R: A_j riffles both piles, T exchanges the lower halves; T = T^-1. H = S_s1 x S_s2.

## Proof

TV <= 1/2 |P - 1|_2, and |P - 1|^2 = sum over the irreducibles V_lambda of S_N other than the trivial one of d_lambda |lambda(plan)|_HS^2. Degree J = N - lambda_1.

1. **Degrees 1 and 2** occur in the functions of an ordered pair of places, so the kernels of one and two cards give their share exactly.
2. **Norms.** On an irreducible of H of degrees (k_1, k_2) the operator of a phase has norm at most nu(k_1) nu(k_2), nu(0) = 1. nu(1) is the norm of the one-card kernel, nu(2)
   is sqrt(share / dimension) on each of the two irreducibles, and for k >= 3 nu(k) = sqrt(chi_m / dmin(k)), m = ceil(k/2) (lemma in the
   [12-25 note](2026-12-25-degree-by-degree.md)). Let S be the operator nu(k_1) nu(k_2) on each isotypic part. It commutes with C[H], so A = S^a C S^(1-a) with |C| <= 1.
3. **Routes.** Put S_0 and S_R whole on the outside and half of every inner S on each side. On V_lambda

       |lambda(plan)|_HS^2 <= t_1 t_2 ... t_R,  t_1 = Tr(S_0^2 T S_1 T), t_i = Tr(S_(i-1) T S_i T), t_R = Tr(S_R^2 T S_(R-1) T),

   since |X_1 ... X_R|_HS is at most the product of the HS norms.
4. **Degrees 3 to 22.** For J + i <= N the functions of J places hold V_lambda of degree i exactly C(J, i) f^mu times (mu is lambda without its first row). So
   removing lower degrees from the traces on J places by binomial inversion leaves q_J = sum over degree J of f^mu t_lambda. With d_lambda <= C(N, J) f^mu
   the share of degree J is at most C(N, J) q_J(1) ... q_J(R).
   *The traces.* S is replaced by M_1 x M_2 >= S with M = sum_k w_k F_k, F_k = "freeze k random cards of the pile, mix the rest". F_k vanishes above degree k, and its
   eigenvalue on a shape is the number of ways to remove a horizontal strip of s - k boxes, weighted by dimension. The weights are solved from degree 22 down
   (either sign), so that M >= nu on every shape of degree at most 22; higher degrees inside a pile do not occur in V_lambda of degree at most 22.
   A trace on J places is a sum over x and y of M(x -> y) M'(y -> x). Then y_i lies in the cell of x_i. M(x -> y) depends only on the numbers of cards that stay, that move, and of new places used
   in the pile, so the sum runs over three numbers for each of the four cells.
5. **Degrees above 22, together.** Now w_k = nu(k) C(s, k) >= 0 for all k. This M is at least S: on degree k F_k has eigenvalue f^nu / d >= 1 / C(s, k).
   The trace on all functions of the deck is T = N! times the value of M_1 T M_2 T at the identity, a sum over the four numbers of cards that stay. Hence
   sum d_lambda t_lambda <= T and t_lambda <= T / d_lambda, and

       share of degrees > 22 <= T_left * max(T_right / d_min, e).

   With four phases S_1 and S_2 go whole to the first and the last route, squared, and the middle has norm at most 1. d_min is the least dimension over
   shapes with rows and columns of at most N - 23 boxes: by conjugation let the first row be the longest line and use `log_min_dims`. Shapes with a longer column restrict to H with
   k_1 + k_2 >= N - 24, where e = max nu(k_1) nu(k_2) is below 1e-100.

## Checks

- `two_full_piles.py --check`: nine plans on 3+3, 4+3 and 4+4 cards against the law of all orders. The share of degrees 1 and 2 is below and the bound above the true value each time.
  On these small decks item 5 is most of the bound; items 1 to 4 alone also cover the rest of the true value.
- Without frozen cards q_2 = 1/98^2 and T = 6.3137, the known values. Three programs for the traces agree (J <= 8 brute sums, J <= 15, this one).
- The lemma behind nu: `tests/test_degree_norms.py`, exact.

Not done: error analysis of the floating point (the TV is rounded up in the third digit), exact arithmetic, riffles that fail.

## What is left on the table

55 passes at 1/100 just miss (degrees 1 to 8 alone give 1.05e-2). Item 3 charges the end phases their norm in every direction; for J = 2 the exact end phase is up to 3.6 times
better, see the 12-25 note. Degrees 1 and 2 alone would allow about 46 and 52 passes.

### End phases averaged over the slices: the short version fails (2026-12-26)

X <= 3 at 1/100 needs 177 s, that is 51 passes; 7,11,7 has 50.

**True and useful.** In t_1 = Tr(A_0* A_0 T S_1 T) the factor T S_1 T commutes with Y = S_25^4, so A_0* A_0 may be averaged over conjugation by Y. On a component of the pile of degree k
whose restriction to the two slices has degrees (i, j), i + j <= k, the average has norm at most

    b(k; i, j) = h(k) / (d_25(i) d_25(j)),   h(k) the squared HS norm of the riffles on the irreducible, d_25(i) the least dimension of degree i of S_25,

because each eigenvalue occurs at least d(i) d(j) times. At i + j = k this gains the dimension.

**Tried.** Forget k: b <= e + max_(k >= max(1, i+j)) b(k; i, j), an operator of the slices alone, with weights on random frozen cards of each slice. Valid (five small plans against the law of all
orders), but worse than item 4 at N=100, floating point, shares for J = 3, 4, 5:

| passes | this | item 4 |
|---|---|---|
| 8,12,8 | 2.1e-4, 1.4e-3, 6.8e-3 | 6.6e-5, 4.1e-5, 3.7e-6 |
| 7,12,7 | 3.2e-3, 2.1e-2, 1.1e-1 | about 1.9e-3, 2.3e-3, 7.7e-4 |

The reason: components with i = j = 0 and k >= 2 (which cards lie in the top slice, order free) are charged h(1) instead of h(k), and there are many. Do not repeat this.

**What it takes.** The product M_0 D_1 D_2: M_0 for h(k) on the pile, D for 1/d_25(i) on each slice; they commute. Its kernel x -> u -> y (u after D) does not depend on the numbers
(c, m, e) alone, as the frozen sets K (pile) and L (slice) meet the places of x and y in a pattern. But only its sum over all x, y with given (c, m, e) is needed.
Sort the places of a slice by membership in K and L. A card in K and L stays. A card in L only goes to a place outside K. A card outside L goes to K without L or to a place
outside K. Counting such maps is a product of falling factorials, with inclusion and exclusion over loops. Not coded; whether 50 passes then fit is not known.
