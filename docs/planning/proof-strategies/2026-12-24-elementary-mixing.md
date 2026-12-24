# Mixing of a route between p piles, without representation theory

Author: Claude Opus 5.6, 2026-12-24. Project status: **NOT COMPLETE**.
Status of this note: the simpler version for 200 and 500 cards (below) is proved in Lean, see the table at
the end. The general version is a paper proof, checked numerically, not reviewed by anyone else.
Purpose: a proof of `Mixes` (`Shufflemath/HumanTime/Layout.lean`) that Lean can follow. It
replaces sections 2 to 4 of `2026-12-22-plancherel-routing-certificate.md`.

Checker (floating point): `python3 dev/human_shuffle_planner/elementary_mixing_bound.py`.

| Deck, piles, routes | TV of the ideal chain, this note | Use |
|---|---|---|
| N=200, p=4, 3 routes | 5.1e-4 (existing certificate 2.3e-4) | enough for 1/100, tight for 1/1000 |
| N=200, p=4, 4 routes | 1.9e-5 | |
| N=500, p=10 and N=1000, p=20 | **fails**: step 4 is too weak at the highest degrees | see "Many blocks", which repairs it |

## Setting

G = S_N, functions on G with the uniform inner product. E makes every pile uniform, K moves
positions by the route, A = E K E. All three commute with renaming cards (left translation).
V_k is spanned by functions of the positions of k named cards, W_k = V_k minus V_(k-1).
A and A* keep each W_k. A kills degrees above N - n for the largest pile n, because a
function of the pile contents is a polynomial in the piles of the other cards.
All norms below are squared. T_J is the Hilbert-Schmidt norm of A on functions of J named
cards (`trace_upper`), and T_N = 1/pi.

## Steps

1. **Correlation.** Let g be a function of the positions of k cards whose mean over each card,
   the others fixed, is 0. Put it on card sets S and S' with |S - S'| = j. Then the
   correlation of the two copies is at most 1 / C(N-k, j) in absolute value.
   *Proof.* Fix the positions of S. Sum g over the j free cards of S', which avoid the
   positions y of S - S'. Sum over one free card at a time: over all places not taken by the
   other cards of S' the sum is 0, so the sum over places outside y is minus the sum over
   places in y. After j steps the free cards fill y, in some order. That gives (-1)^j times a
   sum of j! terms, each at most |g|^2 on average, over (N-k)(N-k-1)...(N-k-j+1) choices.
2. **Rank.** A Gram matrix with unit diagonal has rank at least n^2 / sum of its squared
   entries. So the copies of g on the k-subsets of J cards span at least
   r(J,k) = C(J,k) / sum_j C(k,j) C(J-k,j) / C(N-k,j)^2 dimensions.
3. **Low degrees.** Let c_k be the largest eigenvalue of A*A on W_k and M its eigenspace. M is
   closed under renaming, so it contains such a g and all its copies. They are functions of
   J cards, so c_k r(J,k) <= T_J - 1, for every J >= k.
4. **High degrees.** Choose q <= k, and fix k - q cards of g at places where g is not 0. What is
   left is a function of q cards on N - k + q places with the same property. Copies among the
   cards that are not fixed give dim M >= C(n,q) / sum_j C(q,j) / C(n-q,j), n = N - k + q, for
   n >= 2q. Also c_k dim M <= 1/pi.
5. **Size.** f -> (mean of f given the places of S), over all k-sets S, is one to one on W_k and
   commutes with A*A. So the Hilbert-Schmidt norm s_k of A on W_k is at most
   C(N,k) (T_k - 1), with T_2 - 2 T_1 + 1 in place of T_2 - 1 for k = 2. It is also at most 1/pi.
6. **Sum.** 4 TV^2 <= sum over k >= 1 of s_k c_k^(R-1).

## Evidence

- Steps 1 and 2: brute force over all decks for N <= 7, k <= 3, with random g.
- The whole bound against the exact law for two piles (N=20, 40, 100, 200; 2 to 4 routes):
  never below the exact chi-square value, and within 2% of it for N >= 100.
- Not checked separately: step 4, and the four-pile numbers against an exact law.
- The 5.1e-4 uses exact values of degrees 1 to 6 (`h_exact`). Lean needs degrees 1 and 2 exactly;
  how much of 3 to 6 it needs is open.

## Simpler version for Lean, 200 cards

Take a route whose table is symmetric (13 where row and column are in the same half). Then A
is self-adjoint and 4 TV^2 <= sum of a^(2R) dim M over the eigenspaces M of A with
eigenvalue a other than the constants. No split by degree is needed:

- M is closed under renaming cards, so it is spanned by its clean members (`clean_span`), and
  dim M <= sum over card sets S of dim (M and clean S).
- If M has a clean member for k cards, `copies_dim` with F empty gives
  a^2 C(J,k) / overlap(N,J,k) <= T_J - 1, and with F not empty a^2 dim(n,q) <= T_N = 1/pi.
- The sum over all M of a^2 dim (M and clean S) is at most T_k - 1, and of a^2 dim M at most T_N.

This uses only the numbers T_J. In floating point it gives TV <= 2.3e-3 for 3 routes and
4.4e-5 for 4 routes at N=200 (Cauchy-Schwarz bound of T_J, J <= 120). So 3 routes should do for
1/100 and 1/1000 needs a fourth, unless degrees 2 to 4 are done exactly.

## Lean status

| Step | Where | State |
|---|---|---|
| 1 correlation, among cards that are not fixed | `Clean.lean`, `clean_corr` | done |
| 2 rank | `Clean.lean`, `rank_bound` | done |
| clean members span | `Clean.lean`, `clean_span` | done |
| 2 and 4, dimensions, with fixed cards | `Copies.lean`, `copies_dim` | done |
| eigenvalues of clean statistics of few cards | `Modes.lean`, `Fair.eigen_low`, `overlap_le'` in `Blocks.lean` | done |
| sum over eigenspaces, distance after n steps | `Modes.lean`, `Fair.modes_le`, `Fair.far_le` | done |
| squared norms on the basis of statistics of J cards bound the trace | `Modes.lean`, `sum_sq_eigen_le` | done |
| T_J as a finite sum | `Colours.lean`, `trace_colours`, `count_colours` | done |
| ideal phase as a group average; `Mixes` from powers of a round | `Rounds.lean`, `mixes_of_round` | done |
| value of T_J for a symmetric table, piles of any sizes | `Words.lean`, `Tables.lean` | done |
| the numbers for 200 cards | `FourPiles.lean`, `rates` | done |
| dimensions from many blocks | `Blocks.lean`, `copies_space`, `dim_ge`, `Fair.eigen_top` | done |
| `Mixes` for p piles of any sizes, from numbers | `PilePlans.lean`, `Rates.mixes` | done |
| the dimension table, computed by the kernel | `BlockTable.lean`, `grows`, `run_all` | done |
| the numbers for 500 and 1000 cards | `FiveHundred.lean`, `Thousand.lean`, `rates` | done |

The sum T_J has 1/(rows * columns) in it. Bounding that by the mean of the two squares, and using
the symmetry of the table, splits the sum by rows: T_J <= J! [z^J] g(z)^4 for four piles.

## Many blocks, for statistics of nearly all cards

One block is too little for large decks: at degree 450 of 500 it gives fewer dimensions than
1/pi = 10^52 needs. More blocks help (`Blocks.lean`):

- Let V be the statistics of an eigenspace that are orthogonal to all statistics of fewer than k
  cards. A member of V that is symmetric in more than N - k cards is 0.
- Members of V see only the piles of the cards. Take a deck where one is not 0. Among any m cards at
  least m/p share a pile there; averaging over their orders keeps the value at this deck. So the
  space has a nonzero member symmetric in f >= m/p of the m cards, and a clean one (`exists_free`).
- These f cards and q = min(f, m - f) others form a block. The members that are clean on the block
  are closed under renaming the rest, so the argument repeats there. Copies of a whole space of
  clean statistics multiply its dimension by C(f+q, q) / (q + 1) (`copies_space`).
- Always peel off the largest free set. Later blocks then never have a larger one, so the bound
  depends on the number m of cards and on the largest free set c still allowed: dim V >= D(m, c), if
  D(m, c) (q + 1) <= C(f+q, q) D(m - f - q, f) for all allowed f <= c (`Grows`, `dim_ge`).
- Work inside J < N cards: the space V ∩ locals J has the same properties, its trace T_J is much
  smaller, and free sets still have at most N - k cards (N - k, not J - k) (`Fair.eigen_top`).

The best D is a minimum over f, and D(m, c) = min(D(m, c - 1), gain(c) + D(m - 2c, c)) for m >= 2c:
column c needs only column c - 1 and itself. So the kernel computes it with two packed numbers in hand,
about 250000 entries for N=1000 in about a minute (`BlockTable.lean`).

`dev/human_shuffle_planner/pile_numbers.py` finds the numbers; Lean checks them.

| Deck | full trace | squared eigenvalues of high degree | TV of the ideal chain |
|---|---|---|---|
| N=200 | 10^6.8 | 10^-30.5 | 2.31e-3 after 3 routes, 4.4e-5 after 4 |
| N=500 | 10^52.3 | 10^-49.2 | 3.33e-3 after 3 routes, 2.7e-5 after 4 |
| N=1000 | 10^204.1 | 10^-36.4 | 2.04e-4 after 7 routes |

For N=1000, 6 routes need 10^-40.8 or so. The worst degrees are the highest, near 950 = N - 50. There a
member averaged over all piles at once is symmetric in 20 sets of 50 cards, and ten pairs of them
should give 10^273 dimensions instead of 10^233 (not proved).
