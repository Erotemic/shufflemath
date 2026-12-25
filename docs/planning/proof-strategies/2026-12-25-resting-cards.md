# 52 cards with about a quarter fewer riffles

**A lead: a short argument plus floating point. Not a bound yet**, and no planned time uses it.

The plan is the planner's own: one pile of s = 50, b = 2 cards resting, and each route swaps the
resting cards with the bottom two of the pile. N = s + b.

## Numbers

`python dev/human_shuffle_planner/resting_cards_l2.py 50 2` (needs numpy) gives bounds on TV:

| threshold | passes per phase | total | TV at most | planner's plan now |
|---|---|---|---|---|
| 1/100 | 6, 11, 6 | 23 | 8.4e-3 | 10, 10, 10 = 30 passes, 104 s |
| 1/100 | 6, 6, 6, 6 | 24 | 8.3e-3 | |
| 1/1000 | 6, 8, 8, 6 | 28 | 9.6e-4 | 9, 11, 11, 9 = 40 passes, 139 s |

At 3 s a pass the first row would take 83 s instead of 104 s, so X = 2.8 instead of 3.5.
The last would take 103 s instead of 139 s, so X = 3.4 instead of 4.6. The search found nothing with 27 passes (3 routes).

## Argument

Split the L2 distance from uniform over the irreducibles of S_N by degree J = N - (first row).

1. **Degrees 1 and 2** all occur in the ordered pairs of cards. Multiply out the two-card kernels of the whole plan.
2. **Degree 3 and more.** The projection "the pile is perfectly mixed" vanishes there: it maps onto the vectors fixed by
   S_s, and by branching these occur only in degree J <= b = 2. So a phase of r passes acts as its error E_r alone.
3. L2(S_N) restricted to S_s is N!/s! copies of the regular representation. Hence, with chi2(r) the exact chi^2 of r
   riffles of s cards and nu(r) the operator norm of r riffles minus uniform, for passes r_0, ..., r_R

       share(J >= 3) <= N!/s! * min_i [ chi2(r_i) * prod_{j != i} nu(r_j)^2 ].

   Routes are permutations, so they have norm 1.
4. TV <= 1/2 sqrt(share 1 + share 2 + share(J >= 3)).

## What is left to do

1. **Make nu a proved bound.** The script takes the largest of the norms on degrees 1 and 2 and
   sqrt(rest / (s (s-1) (s-5) / 6)). The last needs every other irreducible of S_50 to have at least that dimension. The conjugates
   (sign, sign times degree 1 or 2) do not, and must be bounded on their own, as `operator_error` in `two_sided.py`
   does for the first two. Using `operator_error` as it stands is already proved and may be good enough: try it first.
2. **Make degrees 1 and 2 exact or padded.** The kernels are integers over 2^(s r). The repo runs without numpy,
   so use the block structure (one-card kernel times resting card) or a proved error margin.
3. **Test** steps 1 to 4 against the exact distance on small decks (s = 4, 5 and b = 1, 2).
4. Put it in the planner as a second certificate for layouts with one large pile, and regenerate the table.

## Why it does not carry over to 100 cards as it is

With two piles of 50 the ideal projection survives in every degree up to 50, so step 2 fails. Bounding the paths
that mix ideal and real phases one by one was tried on 2026-12-25. Even when each path is measured where it touches the fewest cards, the sum is
about 10^13 at J = 20 for 60 passes, where 4e-4 is needed. The factor C(s, k) for freezing k cards costs too much once k
exceeds two or three. Do not repeat that; it needs a different idea for the middle degrees.
