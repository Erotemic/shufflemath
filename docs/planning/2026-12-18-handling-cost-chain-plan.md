# The chain cover+connect plan: H_conn ≤ 56 s at production, exact small-case minima, and the open handling IP (2026-12-18)

Operator direction 2 (GPT feedback): *"pull every local riffle's active
positions back through deterministic routing into a common coordinate system;
hypergraph of active-position sets; connected components bound the generated
subgroup; **then turn into a physical handling cost bound**; develop a joint
resource relaxation."*  The 2026-12-17 note
(`2026-12-17-joint-resource-bound-probe.md`) left the recombination cost as a
paper conjecture — *"9 merge events × 6 s = 54 s, or batched routes ~60 s ⇒
true H closer to 50–70 s."*  This probe
(`dev/human_shuffle_planner/handling_cost_probe.py`, exact rational
arithmetic, interpreter-verified against `experiments.human_shuffle.actions`)
makes the question concrete and answers part of it **exactly**.

## (A) The chain plan at production scale — interpreter-verified

At (N = 500, cap = 50, reference profile: cut = 2 s, stack = 2 s, move = 1 s,
riffle = 3 s) the **chain cover+connect plan** is:

1. **cover** — 9 prefix cuts peeling 50-card chunks off the remainder pile →
   ten 50-chunks;
2. **internal riffles** — one riffle per whole chunk (created *before* the link
   cuts, so every chunk is internally connected and its pieces stay connected
   when split);
3. **link cuts** — one halving cut per chunk (`k = len//2`, lo = `c[:k]`,
   hi = `c[k:]`);
4. **chain stacks** — 9 stacks `hi_i + lo_{i+1}`, each of size ≤ cap;
5. **chain riffles** — one riffle per merged chain pile.

The interpreter reports **handling = 56 s** (19 cuts + 9 stacks = 28 ops × 2
s), **riffle time = 57 s** (19 riffles × 3 s), **total = 113 s**.  The
pulled-back active-set hypergraph (10 chunk-clique edges + 9 chain-link edges =
19 edges) is **connected** — verified by union-find over all 500 cards — and
the final layout is 11 piles (9 chain piles of 50 + `lo_1` + `hi_G` of 25
each).  So the forced cover+connect handling satisfies

```
H_conn <= 56 s   (cover 18 s + link 38 s).
```

**This refutes the 2026-12-17 note's "connect ≥ 9 merge events × 6 s = 54 s"
conjecture as a lower bound.**  The chain connects in 38 s of link handling
(10 link cuts + 9 stacks), because **each chunk's single halving cut serves
TWO links** — the note's per-merge pricing "2 cuts + 1 stack = 6 s"
double-counts cuts.  Leftover piles need no riffles (they stay connected via
the internal chunk edges).

## (B) Exact small-case minima — the chain is optimal for equal chunks

A **grammar-exact BFS** over states `(canonical multiset of ORDERED piles,
component partition)` computes the true minimum handling to make the
hypergraph connected.  Actions, each 2 s (plain BFS by op count is exact):
**prefix cut** `P → (P[:k], P[k:])` (the grammar's cut — *not* any split);
**stack** of any two piles in **both merge orders** (`A+B` and `B+A`, so every
grammar-reachable pile ordering is explored); and **immediate free riffles** of
every pile of size 2..cap after each action.  Moves and routes are dominated
(a route's pile effect is its cut/stack suboperations plus move overhead).

Justification of the reductions: no action depends on a pile's index beyond
its identity, and stack takes explicit indices, so pile-list order is
irrelevant (canonicalize by sorting); a route's pile effect equals its
cut/stack suboperations plus move overhead, so min over cut/stack strategies ≤
min over all strategies; immediate free riffles are WLOG (riffles are
knapsack-side and component merges are monotone).  Therefore this BFS gives
the **true** `H_conn` for the cut/stack grammar.

| n | cap | exact | chain | 6G−4 | verdict |
|---|---|---|---|---|---|
| 6 | 3 | 8 s | 8 s | 8 | equal chunks — chain optimal |
| 7 | 3 | 12 s | n/a | 14 | below — remainder chunk is a single card |
| 8 | 3 | 12 s | 14 s | 14 | below — a chunk < cap skips its link cut |
| 8 | 4 | 8 s | 8 s | 8 | equal chunks — chain optimal |
| 9 | 3 | 14 s | 14 s | 14 | equal chunks — chain optimal |
| 10 | 5 | 8 s | 8 s | 8 | equal chunks — chain optimal |
| 12 | 4 | 14 s | 14 s | 14 | equal chunks — chain optimal |

(`G = ceil(n/cap)`; the chain builder requires every chunk ≥ 2, hence n/a for
(7,3), whose cover leaves a single-card remainder.)

**Pattern.**  For **equal chunks** (`n % cap == 0`) the exact minimum *equals*
the equal-chunk chain cost `6G − 4` in every tested case — (6,3), (8,4),
(9,3), (10,5), (12,4) — so the chain is **optimal** when chunks are equal,
which is exactly the production shape (500 = 10 × 50).  For **unequal chunks**
the minimum comes in *below* the formula: a chunk smaller than cap needs **no
link cut** (it can be stacked whole with a fragment), so (7,3) = 12 < 14 and
(8,3) = 12 < 14.  This is strong evidence — not a proof — that the chain is
optimal at production scale too.

## (C) Route comparison — the chain wins, and cheap routes never connect

* **Banded route** (each 50-chunk sends 25 cards to itself and 25 to its
  neighbour): it **needs the internal chunk-clique riffles first** — without
  them the route's spanning edges send *disjoint* halves of neighbouring
  chunks to a shared pile, share no cards, and leave **10 components** (caught
  by an assertion failure before the fix).  With the internal riffles it
  connects in one route, but route handling is **60 s** (10 cuts + 10 stacks +
  20 moves), i.e. **78 s total with cover** — worse than the chain's 56 s.
* **Cyclic route** (50 cards to the next pile): handling only **10 s**, but it
  **never connects** — each output pile is one relabelled chunk, so riffles
  stay inside chunks and components stay 10.

So among the routing strategies the chain is the best cover+connect at
production scale, and the cheapest routes are exactly the ones that fail to
connect.

## (D) The open handling integer program

The exact production minimum `H_conn(500, 50)` — the **handling integer
program** — remains **open** (the state space is astronomical).  Per-operation
charging fails: **one stack can merge several components at once** when piles
already span components (the *"caterpillar"*), so "9 stacks" is not a
per-operation bound.  What is now pinned:

```
18 s <= H_conn(500, 50) <= 56 s
   lower: cover (cut-tree lemma; arithmetic core Lean-certified in
          HumanTimeCutTree.lean, grammar level pending)
   upper: chain plan (interpreter-verified here)
```

## Consequences for the certified bounds

**None yet — the certified interval is unchanged: [228, 230496] s proven,
121476 s conjectural** at (N = 500, ε = 1/1000, reference profile).  The
candidate joint bound `T ≥ 228 + 18 = 246 s` stays a **candidate**: certifying
it needs the grammar-level cut-tree step (stack monotonicity) plus the
confinement theorem, on top of `HumanTimeForcing.lean` and
`HumanTimeCutTree.lean`.  A closed **connect** lower bound near 56 s would
upgrade the candidate to `T ≥ 228 + 56 = 284 s`; the exact small-case evidence
(chain optimal for equal chunks) suggests the true `H_conn` may be near 56 s,
but that is evidence about the optimum, never a certificate.

## Method notes recorded for future probes

* **The relaxed BFS (any proper split) is loose for connect**, unlike the
  cover DP where the relaxed BFS was tight (34/34).  A trace showed its
  "(6,3) = 6 s" solution requires the non-prefix cut `[0,2,3]|[1,4,5]` of a
  pile ordered `[0,1,2,3,4,5]` — unreachable in the grammar.  The exact
  prefix-cut BFS (ordered piles, both stack orders) is the correct tool; it
  reproduces the true minima (6,3) = 8, …, (12,4) = 14 within a 4M-state
  budget.
* **Immediate free riffles are WLOG** for connectivity: riffles are
  knapsack-side (they only merge components) and component merges are
  monotone, so riffing every 2..cap pile right after each action never hurts.
* **Banded routes need internal cliques**: a route that sends disjoint halves
  to shared piles creates spanning edges that share no cards; without
  pre-existing chunk-clique edges the hypergraph stays disconnected.
* Probe layout mirroring: `_Builder` mirrors the interpreter's layout so each
  logical op names its piles by card set (indices shift after every cut/stack);
  `verify_plan` re-interprets the action list and extracts riffle active sets
  from the execution trace for the union-find.

## Next steps

1. **Handling integer program** at (500, 50): close the gap
   `18 ≤ H_conn ≤ 56`.  The equal-chunk small-case optimality is the guiding
   conjecture; a caterpillar-resistant charging scheme is the obstacle.
2. **Lean:** the grammar-level cut-tree step (stack monotonicity) and the
   confinement theorem (pulled-back active sets → component cap).  Together
   with the existing modules they certify the candidate 246 s.
3. **TV-decay rate lower bound** per action — still the open mechanism for the
   conjectural 121476 s gap.

All numbers are synthetic-model computations; none is a human-time claim or a
Lean-certified theorem.