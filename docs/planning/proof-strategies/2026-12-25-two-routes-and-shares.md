# Two routes are enough, and a lower bound for a fixed threshold

Evidence: Lean (`FewCards.lean`, `Descents.lean`, `ManyHands.lean`, `ShareBound.lean`, `Factor.lean`). Constant prices.

## Result

For every number p of hands, eps = 2^-k with k >= 1, and constant prices, every large enough deck that needs exactly p hands has a
plan that takes at most X times the time of any legal script that is as close to uniform:

| hands | any X above | theorem |
|---|---|---|
| 1 | (3/2) / (1 - 3 eps / 2) | `one_hand_factor` |
| p >= 2 | (9/2) p / ((p - 1)(1 - 3 eps / 2)) | `many_hands_factor` |

So X does not grow with p: for small eps it is a little over 9 for two hands and tends to 4.5. Before, the plan had p^2 + 2 routes, a factor of about
2 (p^2 + 3), and the lower bound was void for large decks at a fixed eps (below).

"Large enough" is still astronomical (`enough p k`).

## Upper bound: a round shrinks statistics of k cards by q^(-ceil(k/2))

p piles, q cards from each pile to each other one. Let f be clean on the k cards S (mean 0 over the place of each) and depend only on piles.
Want E f after an ideal phase and the route. Take out one card c. Given where the others go, it goes from pile x to pile i with weight
T(i, x) - (cards already there). Subtract alpha n_i - (others in pile i): being clean kills that part. What is left is

* a fixed error of the table, at most g. One card used, one factor (g + K) p / (pq) gained;
* "card d is in the same place as c", for each other card d. Multiplying by it spoils f for d only. Two cards used, one factor gained.

So at least ceil(k/2) factors in all (`draw_le`, `clean_eigen`). Exact rationals for p = 2, 3 and k <= 6 show that this is the true order.
There are at most N^k sets of k cards and N = p^2 q, so the fourth powers of the eigenvalues add up to O(1/q) (`even_fourth`): two routes
do. One route does not: there k = 2 alone gives a constant.

## Riffles: (3/2) log2 n for one pile

The share of an order after r riffles is prod_j (1 + (n - 1 - d - j) / 2^r) / n!, with d its descents. To first order that is
1 + (n / 2^r)((n - 1)/2 - d). Exchanging two neighbouring places turns their descent over and leaves the descents further off alone, so
those are uncorrelated and d is off its mean by at most about sqrt(3 n / 4) in mean square. Hence n^3 <= t^2 4^r gives distance at most 2 t
(`rifflePassTV_le_cube`), the order of Bayer and Diaconis, where the birthday bound needs n^2 of the order of t 2^r.

## Lower bound: an event of mass eps holds its share, not everything

`gaps_ge` bounds every scale k of the weight 2^k (mu - k) of the pairs still together by the worst case, and loses eps L^2 / 2. For fixed eps
that exceeds L on large decks. Instead write the final law as a part below uniform, where about one pair is together, and an excess theta of
mass at most eps (`excess`). The excess weighs pairs by W = sum of 2^min(k, nu). `Marked.coins` is an exponential moment of W, so
E[theta W] <= (3/2)(eps (n - 1) + 2^nu) (`share_le`). This gives `gaps_ge_share`:

    gaps + L cuts >= (n - 1)((1 - 3 eps / 2) L - 2),   L = floor(log2(n - 1)).

`gaps_ge` is still the better one for small eps, up to 1.5 passes a card.

## Leads

* The planner could use the same argument with its scales chosen by computer. In floating point the gap count rises from 4294 to 4365 at
  N = 500 and from 9534 to 9716 at N = 1000 for eps = 1/100, and hardly at 1/1000 or below N = 200.
* A number of hands that grows with the deck needs another plan: `enough p k` is far above p cap for a fixed cap.
