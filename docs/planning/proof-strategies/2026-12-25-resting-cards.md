# One big pile and one or two resting cards: a certificate by degree

Status: **paper proof + Python in doubles (padded)**, `experiments/human_shuffle/resting.py`; not in Lean, not reviewed by a person.
52 cards: 86 s instead of 104 s at 1/100, 106 s instead of 139 s at 1/1000 (reference prices).

A pile of s cards, b <= 2 cards resting, n = s + b. A plan is A_0 T A_1 T ... T A_R: A_j riffles the pile r_j times, T swaps the
resting cards with the bottom b of the pile. Write A_j = e + E_j with e the uniform average over S_s. All act on L2(S_n), and
e E_j = E_j e = 0, because a riffle law has total mass 1.

## Proof

TV <= 1/2 |P - 1|_2 with P the likelihood ratio, and |P - 1|^2 = sum over the irreducibles V_lambda other than the trivial one of
d_lambda |lambda(plan)|_HS^2. The degree of lambda is J = n - lambda_1.

1. **Degree 1.** V_(n-1,1) occurs once in the functions of one card's place, beside the constants. So its share is (n-1) |K - 1/n|_HS^2 with K
   the one-card kernel of the whole plan, an n x n product.
2. **What e leaves.** e projects on the vectors fixed by S_s. By branching V_lambda has some only if lambda_1 >= s, that is J <= b. For b = 2 and J = 2
   the space is one-dimensional: (n-2,2) and (n-2,1,1) each lose their two boxes outside the first row in one way.
   For b = 1 there is nothing in degree 2.
3. **Degree >= 2.** Expand the last phase, then the one before, and so on, until e is chosen for the first time:

       plan = sum_k (A_0 T ... A_{k-1} T) e (T E_{k+1} ... T E_R)  +  E_0 T E_1 ... T E_R.

   In degree 2 e = v v^t with a unit vector v, so the k-th term has rank one and its HS norm is |A_0 T ... T v| |v^t T E_{k+1} ... T E_R|. V_(n-2,2) and
   V_(n-2,1,1) occur once each in the functions of an ordered pair of places, in the even and the odd ones. There v is the function that is constant
   on the orbits of S_s and sums to 0 over either place. The norms are found by applying the plan to v, one pass at a time.
   In degree >= 3 the sum over k is 0.
4. **The last term.** L2(S_n) is n!/s! copies of the regular representation of S_s. With chi2(r) the chi^2 of r riffles of s cards and nu(r) >=
   the operator norm of E (`operator_error`, proved in the [12-24 note](2026-12-24-two-sided-residual.md)),

       |E_0 T ... T E_R|^2 <= n!/s! * min_i chi2(r_i) prod_{j != i} nu(r_j)^2,

   as T is a permutation. This is over all degrees together.
5. With S1 from 1, B the root of sum_lambda d_lambda (sum over k of the norms)^2 over the two irreducibles of 3, and H the bound of 4:
   **TV <= 1/2 sqrt(S1 + (B + sqrt H)^2)**.

Riffles that fail change only the law of a phase, so everything holds with the kernels and chi^2 of the faulty pile.

## Numbers and checks

| | passes per phase | S1 | B^2 | H | TV at most | time |
|---|---|---|---|---|---|---|
| N=52, 1/100 | 6, 12, 6 | 2.3e-4 | 5.8e-7 | 1.2e-4 | 9.5e-3 | 86 s |
| N=52, 1/1000 | 6, 9, 8, 6 | 2.1e-6 | 4.9e-10 | 1.1e-6 | 9.1e-4 | 106 s |

(The planner prints 6, 11, 7 at 1/100, the same time.) `tests/test_resting_cards.py` enumerates the full law on seven small plans of 5 to 7 cards, with and without failures:
TV and L2 are below the bound and degree 1 is equal. It caught phases taken in the wrong order once; that matters for plans that are not
symmetric. `dev/human_shuffle_planner/resting_cards_l2.py` finds degrees 1 and 2 from dense two-card matrices with numpy: S1 agrees.

Doubles: every number is a sum of products of a few passes' worth of dot products of nonnegative kernels with bounded vectors, so relative errors stay near
1e-13. The result is padded by 1e-9, relative and absolute. Exact arithmetic is possible (all entries are dyadic) but slow.

## What is left

- **One more pass — blocked 2026-12-25, floating point only.** With nu the true norm on degree 2 instead of `operator_error`, 23 and 28 passes
  suffice: 83 s and 103 s. The candidate quantity is computable without numpy: the even kernel of `one_pass` is the law on unordered pairs and is
  stochastic (its row sums are exactly 1), so `|centred even^r|^2_HS = |even^r|^2_HS - 1` exactly, and binary products of the 1225 x 1225 matrix
  take minutes in pure Python. At s = 50, r = 6 that norm is 4.6551e-2, against the 9.19e-2 `operator_error` charges degree 2; both target plans
  then pass (TV 8.4e-3 and 9.6e-4 against 1e-2 and 1e-3). **What is missing is the link.** Nothing proves that a norm on the two-card space bounds
  the operator norms of E_r on the degree-2 sectors V_(48,2) and V_(48,1,1) of the regular representation of S_s, which is what nu must bound. The
  two-card space of two fixed cards is riffle-invariant, but its S_s-content is not the regular representation's, and containment fails on
  dimensions (2450 against 1175^2 + 1176^2). `resting_cards_l2.py`'s o2 assumes the same link. To unblock: prove the link — an intertwiner from
  the degree-2 isotypic of L2(S_s) to the two-card space that contracts E_r's sector matrix to the pair kernel — or find a counterexample and
  retract the 23/28-pass numbers.
- **Lean.** Item 4 needs nu, which rests on dimensions of irreducibles. `Squares.lean` and the vectors of item 3 are elementary.
- **Only n = cap + 1 and cap + 2.** With three resting cards e no longer vanishes in degree 3, and v becomes a function of three cards.

## Why it does not carry over to 100 cards as it is

With two piles of 50 the ideal projection survives in every degree up to 50, so item 2 fails. Bounding the paths
that mix ideal and real phases one by one was tried on 2026-12-25. Even when each path is measured where it touches the fewest cards, the sum is
about 10^13 at J = 20 for 60 passes, where 4e-4 is needed. The factor C(s, k) for freezing k cards costs too much once k
exceeds two or three. Do not repeat that; it needs a different idea for the middle degrees.
