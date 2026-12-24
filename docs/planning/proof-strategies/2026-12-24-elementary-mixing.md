# Mixing of a route between p piles, without representation theory

Author: Claude Opus 5.6, 2026-12-24. Project status: **NOT COMPLETE**.
Status of this note: paper proof, checked numerically, not reviewed by anyone else. In Lean:
steps 1 and 2 (`Shufflemath/HumanTime/Clean.lean`; step 1 by a shorter induction, exchanging one card
at a time).
Purpose: a proof of `Mixes` (`Shufflemath/HumanTime/Layout.lean`) that Lean can follow. It
replaces sections 2 to 4 of `2026-12-22-plancherel-routing-certificate.md`.

Checker (floating point): `python3 dev/human_shuffle_planner/elementary_mixing_bound.py`.

| Deck, piles, routes | TV of the ideal chain, this note | Use |
|---|---|---|
| N=200, p=4, 3 routes | 5.1e-4 (existing certificate 2.3e-4) | enough for 1/100, tight for 1/1000 |
| N=200, p=4, 4 routes | 1.9e-5 | |
| N=500, p=10 and N=1000, p=20 | **fails**: step 4 is too weak at the highest degrees | open |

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

## Order of work in Lean

Steps 1 and 2 first: they are self-contained and carry the new idea. Then 3 and 5 (eigenspaces of
A*A closed under renaming), then T_J as a finite sum, then 4. For N=500 and 1000 a better
version of step 4 has to be found first: at degree 450 of 500 it gives fewer dimensions
than 1/pi = 10^52 needs.
