# Joint resource lower bounds: component confinement via pulled-back active sets — verified and tight; a forcing theorem; handling forced but unpriced (2026-12-17)

Research increment for **operator direction 3** (GPT feedback, 2026-12-17):
scalar domination does NOT exhaust information bounds on *cost* — different
projections constrain different physical resources. The concrete route: pull
every local riffle's active positions back through the deterministic routing
into a common coordinate system; the hypergraph of active-position sets and its
connected components bound the generated support; then ask how many
cuts/transfers/recombinations are *necessarily* required. Tool:
`dev/human_shuffle_planner/joint_resource_probe.py` (pure Python, exact
rational arithmetic; ~40 s). This note verifies the confinement mechanism
(exactly, and **tight**), states the forcing theorem, censuses the (3,3)
fixed-table trade-off, and opens the handling-pricing problem that a joint
bound beating 228 s must solve.

## The mechanism: pulled-back active sets and the confinement theorem

The deterministic routing is a position map `T` (old position -> new position);
routing is deterministic even though the cards inside are random. A riffle at
macro `k` acts on a position block `B` of the then-current layout; pulled back
through the routing maps, its **active set in initial coordinates** is
`rho_k^{-1}(B)` — deterministic, because the block *membership* is determined
by the route history alone. Routing also **preserves pile count** (the route
table is `len(layout) x len(layout)`, `actions.py:180-192`), and pile count
changes only via `cut` (+1) and `stack` (-1).

**Confinement theorem.** For any fixed schedule (randomness only from riffles)
and any fixed time `m`, let the hypergraph on initial positions have one edge
per riffle active set, with connected components `C_1..C_k` of sizes
`n_1..n_k`. Then

```
|supp(deck_law_m)| <= prod_j n_j!        and        TV(deck_law_m) >= 1 - prod_j n_j! / N!
```

*Proof sketch.* At time `m` the blocks partition the cards, and each block's
membership is deterministic. A block's active set is one hyperedge, so it lies
inside one component; hence the cards of component `j` occupy exactly the
positions of the blocks whose active sets lie in `C_j`, which partition `C_j`
— `n_j` positions. Component `j`'s cards arrange within those positions in at
most `n_j!` ways, independently across components. (Equivalently: every riffle
acts inside one block, hence one component, so `|supp| <= prod_blocks (riffle
support) <= prod_j n_j!`.) Schedule-general: it uses only that routing is a
deterministic position map and riffles act within blocks. Scope: the ideal
macro grammar (`riffle` within piles + deterministic `route_fixed`); the same
argument extends to standalone `cut`/`stack`/`move` since they are also
deterministic position operations.

## Verification: confinement is real and tight (part A)

Exact deck-law enumeration, four fixed-table plans, 4 macros each:

| plan (N=6) | table | components | bound | support trajectory | TV trajectory | handling/route |
|---|---|---|---|---|---|---|
| block swap (3,3) | `[[0,3],[3,0]]` | [3,3] | **36** | 25 -> **36 = 3!·3!** (saturates) | 0.9653 -> **0.9500 = 1−36/720 exactly** | 2.0 s (0c/0s/2m) |
| split swap (3,3) | `[[1,2],[2,1]]` | [6] | 720 | 25 -> 289 -> 684 -> **720 (full)** | 0.9653 -> 0.7025 -> 0.4790 -> 0.3616 | 12.0 s (2c/2s/4m) |
| cyclic (2,2,2) | `[[0,1,1],[1,0,1],[1,1,0]]` | [6] | 720 | 8 -> 64 -> 360 -> 704 | 0.9889 -> 0.9162 -> 0.7669 -> 0.6880 | 18.0 s (3c/3s/6m) |
| partial block (2,2,2) | `[[0,0,2],[1,1,0],[1,1,0]]` | [6] | 720 | 8 -> 32 -> 128 -> 384 | 0.9889 -> 0.9556 -> 0.8415 -> 0.6583 | 13.0 s (2c/2s/5m) |

The block-swap bound is **tight on both sides**: support saturates at exactly
36 = 3!·3! and TV equals the floor 1 − 36/720 = 0.95 exactly, forever. The
connected plans confirm the other half of the story: **connectivity is not
mixing** — split swap reaches FULL support 720 by macro 4 yet TV is still
0.36, exactly the support-vs-mass gap (q = 0.0756/macro pair coalescence in
the incumbent) that the knapsack's free-composition assumption ignores.

Two probe bugs were found and fixed before these numbers were trusted: cuts
were priced at the riffle rate (3 s instead of 2 s — the profile tuple was
unpacked as `(cut, stack, move)` but passed as `(riffle, cut, stack)`), and
`active_sets` kept the original pile sizes across macros, which is fiction for
non-size-preserving tables (fixed by tracking evolving column-sum sizes and
asserting table validity per macro).

## Fixed-table census: (3,3) (part B)

A fixed table can only be iterated legally when its **column sums equal its row
sums** (a route sends column-sum-many cards to each destination, so the next
layout has those sizes; re-applying the table then requires matching row
sums). Of the 14 legal (3,3) tables (rows sum to 3, both columns nonzero):

* **4 are size-preserving (iterable):**
  * `[[0,3],[3,0]]` block swap and `[[3,0],[0,3]]` identity — 2.0 s/route,
    **NEVER connect**: components stay [3,3], `|supp| <= 36`, `TV >= 0.95`
    forever;
  * `[[1,2],[2,1]]` and `[[2,1],[1,2]]` split swaps — 12.0 s/route, **connect
    after 2 macros** (macro-1 edges {0,1,2},{3,4,5}; after the route, macro-2
    edges {0,3,4},{1,2,5} link everything).
* **10 are one-shot only** (7.0 s each, 1c/1s/3m): they map sizes (3,3) ->
  (1,5)/(2,4)/(4,2)/(5,1) and cannot be re-applied verbatim; some produce
  size-1 piles that cannot even be riffled. They are steps in size-changing
  schedules, not fixed-table protocols.

**Connectivity premium:** 12 − 2 = 10 s/route at (3,3). The cheapest handling
(block swap, 2 s) is exactly the non-mixing one; connecting costs 6× more.

## Forcing theorem: feasible ⇒ connected

**Theorem.** If a schedule reaches `TV <= eps` at some time and
`eps < 1 − 1/N`, then its pulled-back active-set hypergraph is fully connected
(one component).

*Proof.* If the components are proper (k >= 2), then `prod n_j!` is maximized
over proper partitions of `N` at `(N−1, 1)`, giving `(N−1)!` — merging two
parts strictly increases the product since `(a+b)! >= (a+b)·a!·b!` (the
binomial `C(a+b,a) >= a+b`). So the confinement cap is `<= (N−1)! = N!/N`.
Feasibility requires `|supp| >= (1−eps)·N!` (since `TV >= 1 − supp/N!`), and
`(1−eps)·N! > N!/N` exactly when `eps < 1 − 1/N`. Contradiction. At
`N = 500, eps = 1/1000`: `0.999 > 0.998`. ∎

So every feasible schedule must recombine: some riffle-able block must hold
cards from different routing components. This is the resource the knapsack
never prices.

## The joint bound program: T >= 228 + H, and H is forced

The certified 228 s (`bounds.profile_time_lower_bound`) is the minimum tick
cost of any multiset of **riffles only** (`bounds.py:158-162`: per-pass actions
`(cost 3, support 2^s − s)`, sizes 2..50) whose support product reaches
`(1−eps)·500!` — and `bounds.py:83-85` states outright that "physical
legality, layout, and final handling are ignored". Two facts make the
handling additive and disjoint:

1. **Riffle time >= 228 s for every feasible schedule.** `|supp_final| <=
   prod(riffle supports)` (each riffle multiplies the deck support by at most
   its own law's support), so the schedule's riffle sub-multiset must reach
   the target product; the DP minimum over such multisets is 228 s. Handling
   actions carry support multiplier 1 and cannot lower it.
2. **Handling time >= H > 0 is forced**, independently:
   * **All cards must be riffled.** A card that is never in a riffle-able
     block has a deterministic trajectory, so the deck law lives on the
     `499!` arrangements fixing its position: `TV >= 1 − 1/500 = 0.998 > eps`.
   * **The initial single 500-pile can only be split by cuts.** `oracle.py:304`
     starts from one pile of `N`; a pile `> max_riffle_cards = 50` can be
     neither riffled nor routed (route legality checks input sizes,
     `actions.py:193-197`), so only `cut` acts on it.
   * **Forced splitting (cut-tree lemma).** Only `cut` splits a pile of size
     > cap (a route requires all input piles <= cap, `actions.py:193-197`; a
     stack only merges), and riffles are free for a cut count. Let `g(m)` be
     the minimum cuts to get every card of an m-pile into a <= cap pile at
     some point. Then `g(m) = 0` for `m <= cap`, and for `m > cap` the first
     cut splits into two piles that then evolve independently (stacks never
     help — verified), so `g(m) = min_k [1 + g(k) + g(m−k)]`. Induction with
     ceiling superadditivity gives `g(m) = ceil(m/cap) − 1`: cutting off a
     cap-chunk yields `g(m) <= 1 + g(m−cap) = ceil(m/cap) − 1`, while any
     split yields `1 + g(k) + g(m−k) >= ceil(k/cap) + ceil((m−k)/cap) − 1 >=
     ceil(m/cap) − 1`. So covering the single 500-pile costs **>=
     ceil(500/50) − 1 = 9 cuts = 18 s**, disjoint from the 228 s of riffles.
     Part (D) verifies `g = ceil(n/cap) − 1` by relaxed BFS (any covered-card
     split + free immediate riffles, a valid lower bound on the grammar's)
     for every `n <= 12, cap <= 5`, with and without zero-cost stacks — all
     34 cases match, stacks never help. Every feasible schedule riffles all
     500 cards (a never-riffled card fixes its position: TV >= 0.998 > eps),
     so it pays these 9 cuts. Lean targets: the stack-monotonicity step and
     the induction; the certain floor without them is just >= 1 cut (the
     500-pile can be neither riffled nor routed).

Since riffle time and handling time are disjoint action types,

```
T >= 228 + 18 = 246 s      (candidate; paper argument, Lean pending)
```

at `N = 500, eps = 1/1000`, reference profile, cap 50. This would improve the
certified lower bound from 228 s to a candidate 246 s. The merge/connectivity
handling is *additional* (after the 9 splits, recombining to connect 10
components costs >= 9 merge events, each >= 2 cuts + 1 stack = 6 s for
50-card piles, or batched routes ~60 s), suggesting the true `H` is closer to
50-70 s and `T` closer to 280-300 s — but the exact minimum handling is a
genuine integer program (cut into pieces, riffle, recombine to connect, under
the 50-card cap), **open**. And connectivity is still not mixing: the real gap
to the 230496 s proven upper bound remains a **TV-decay rate lower bound per
action** (open).

## What this does and does not establish

*Verified (exact rational arithmetic, machine-checked enumeration):* the
confinement theorem on four plans, with the block-swap bound tight on both
sides (support 36 = cap, TV 0.95 = floor exactly); the (3,3) fixed-table
census (only 4 of 14 tables iterable; connectivity premium 10 s/route;
never-connecting tables have TV >= 0.95 forever).
*Paper theorems (clean, not yet Lean):* the confinement theorem in general;
the forcing theorem (feasible ⇒ connected for eps < 1 − 1/N); the 9-cut /
18 s handling lower bound (the cut-tree lemma: DP induction
`g(m) = ceil(m/cap) − 1` via ceiling superadditivity, and relaxed-BFS
verification on all `n <= 12, cap <= 5` with and without stacks; the
stack-monotonicity step is the Lean target).
*Candidate, not certified:* `T >= 246 s` (228 + 18). The certified bound
remains **228 s** until the handling argument is formalized. The certified
interval is unchanged: **[228, 230496] s proven, 121476 s conjectural**.
*Open:* the exact minimum handling `H` (integer program); the TV-decay rate
lower bound (the real gap); Lean formalization of confinement + forcing.

## Next steps

1. **Lean:** formalize the confinement theorem and the forcing theorem
   (candidate `T >= 246` becomes certified 246 once the cut-tree lemma is in).
2. **Solve the handling integer program** at (N=500, p=10, cap 50): minimum
   cuts+stacks+routes to make all cards riffle-able AND connect the
   hypergraph. Small-case validation first (single-pile start, N <= 12) to
   test the Phi bound and the merge pricing.
3. **TV-decay rate lower bound** per action — the mechanism that would close
   the conjectural gap, still open.
4. Queued from the a-shuffle increment: bivariate power-sum two-card
   evaluator (K2 at a = 65536), then the §D2 pair-survival DP at
   (n=500, p=10, r=16).

All numbers are synthetic-model computations on the ideal model; none is a
human-time claim or a Lean-certified theorem.