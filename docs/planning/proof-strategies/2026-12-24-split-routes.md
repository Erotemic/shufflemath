# Split routes: a full deal in two cheap steps

Status: paper proof + Python (`experiments/human_shuffle/plancherel.py`), not Lean, not
independently reviewed. Tests: `tests/test_plancherel_routing_bound.py`, `test_split_*`.

## Idea

Put the p = a b piles on a grid. Instead of dealing every pile to every pile (p^2 packets),
deal inside groups of a piles, riffle, then deal across the groups: p (a + b) packets. In the
notation of the words, `4d` is a swap inside groups of 4 neighbours followed by the swap across
those groups. The earlier certificate counted such swaps in degrees 1 and 2 only. This note
bounds all degrees of the pair.

## The trace

Let E make every pile uniform and M = E A E B E, with tables A (first step) and B. Mark J cards.
States are the piles x of the marked cards, with weight w(x) = prod_i (n_i)_{x_i}, where x_i is the
number of marked cards in pile i. One step has

    P_A(x -> z) = prod_{i,m} (A_im)_{k_im} / prod_i (n_i)_{x_i},   k_im cards going from i to m.

**On a grid, first and last pile determine the middle one**: A keeps the group and B keeps the
place in the group. So P(x -> y) = P_A(x -> z) P_B(z -> y) for one z, a product and not a sum, and

    T_J = sum_{x,y} w(x)/w(y) P(x -> y)^2 = sum over paths of cells_A^2 cells_B^2 / (S M^2 L),

with S, M, L the weights w at the start, the middle and the end. (For J = N there is one count
of cards per cell, and T_N = N! prod A! prod B! / prod(n_i!)^3.)

## The bound

1. 1/(S L) <= (u/S^2 + 1/(u L^2)) / 2; the best u gives T_J <= sqrt(X Y) with X = sum cells^2/(S^2 M^2)
   and Y the same with L, which is X for the reversed deal.
2. In X, sum over the last pile first. A middle pile with r cards gives a number
   psi(r) = r! [z^r] prod_e cell(B_me) / (n)_r^2, so X only has the counts k_im of the first step:
   X = J! [z^J] prod over groups of sum_k prod C(A_im,k)^2 k! z^k prod_i 1/((n_i)_{r_i})^2 prod_m psi(c_m),
   r the row sums and c the column sums of k.
3. Row and column weights are separated in two ways, and the smaller result is used for each J:
   * Cauchy-Schwarz: rows with weight squared times columns with weight squared. Tight for small
     J. For J > n it is off by powers of e^n, since one full pile then counts with 1/S^4.
   * 1/((n)_r)^2 <= sum_l c_l t_l^r with c_l, t_l > 0 (`exponentials`; about ten terms, within 20% for
     n = 50). For fixed l in every row the columns are independent, so the sum over k is a product
     over columns; then add up the choices of l. The upper bound holds by a last scaling, however
     good the fit.

## From traces to distance

The rest is as in 2026-12-22-plancherel-routing-certificate.md. With H_lam = ||M_lam||_HS^2,
sum_lam d_lam H_lam = T_N, and h_k <= (T_J - 1)/paths(N,J,k), less the exact degrees 1 and 2. A
word is cut into blocks F^r and split pairs. In degree k one block gives its Hilbert-Schmidt norm
and every other one its operator norm, which is at most min(1, h_k, T_N/d_k)^(1/2) per
factor. Routes outside a block are contractions. Degrees 1 and 2 are exact for the whole word.

## Numbers

| Deck | word | ideal chain within | word before | within |
|---|---|---|---|---|
| N=1000, 20 piles | 4d4d4d | 1.75e-4 | FFF | 2.38e-3 |
| N=500, 10 piles | FF2b | 5.8e-4 | 2FFF | 7.3e-4 |

Three split pairs at N=1000 need 3 more riffle phases than FFF and still save 1788 s at 1/100. For N=500 a
full route costs only 441 s, so the extra phases eat most of the gain. For N=503, 11 is prime; 12
piles of 42 allow a grid, but riffling a twelfth pile costs more than the grid saves.

## Numerical care

Doubles hold the group sums. Coefficients are scaled so that the first and last are 1, and
weights c_l (down to 1e-138) are spread over the columns, because their product underflows: the
first version did underflow and gave T_N = 10^75 where 10^93.6 is exact. `test_split_trace_of_all_cards`
guards against this.
