# The stack-monotonicity step: the cover potential, the conditional cut-tree bound, and the one open exchange argument (2026-12-18)

> **Status (2026-12-18, post-audit): DEPRIORITIZED.** The independent
> acceptance audit (`reviews/2026-12-18-acceptance-audit.md`) deprioritizes
> further `chunkCount`-type Lean arithmetic and lower-bound increments worth
> ~+18 s on 228 s while the upper bound is off by ~1000x.  This note is kept
> as the complete design record — the cover potential, the conditional
> cut-tree theorem, and the precisely isolated open exchange step — to be
> revisited if the P3 per-card-incidence lower-bound formalization needs the
> forced-handling term, or if the lower-bound side becomes the binding
> constraint.  No Lean module was written against this design; none is owed.

The flagged Lean target for certifying the 18 s cover term of the candidate
`T >= 246 s` is the **grammar-level cut-tree step** — "stacks never help":
the minimum number of cuts to *cover* an `m`-pile (every card has been in a
pile of size `<= cap` at some point) is `g(m) = ceil(m/cap) - 1`, achieved by
pure cutting.  The arithmetic core (the DP and its closed form) is already
Lean-certified in `Shufflemath/HumanTimeCutTree.lean`; this note works out the
grammar step on paper so the Lean module states exactly what is proved.  The
outcome: a clean **conditional** cut-tree lower bound plus a precise statement
of the single remaining open piece.

## The cover potential

Write `g cap m = chunkCount cap m - 1 = ceil(m/cap) - 1` and, for a
configuration `C` (a multiset of pile sizes), the **cover potential**

```
Phi(C) = sum over piles p in C of  g(cap, |p|).
```

Three monotonicity properties, all confirmed exactly (and all pure ceiling
arithmetic):

1. **A cut lowers `Phi` by at most 1.**  Splitting a pile of size `m` into
   `(k, m-k)` changes `Phi` by `g(k) + g(m-k) - g(m) >= -1`, i.e.
   `chunkCount k + chunkCount (m-k) >= chunkCount m` — exactly the
   superadditivity lemma `chunkCount_add_le` already in
   `HumanTimeCutTree.lean`.  (A cut never *raises* `Phi`.)
2. **A stack never lowers `Phi`.**  Merging piles `a, b` changes `Phi` by
   `g(a+b) - g(a) - g(b) >= 0`, i.e. `g` is **superadditive**
   (`chunkCount(a+b) >= chunkCount a + chunkCount b - 1`, the anti-subadditive
   ceiling inequality).  Verified for all `a, b <= 40`, `cap in {2,3,4,5,50}`.
3. **Riffle / move leave `Phi` unchanged; a route leaves it unchanged** (a
   route requires every input pile `<= cap`, so every pile it touches has
   `g = 0`).

## The conditional cut-tree lower bound

**Theorem (conditional).**  Any schedule that starts from the single pile
`[N]` and **ends with every pile `<= cap`** uses at least
`g(N) = ceil(N/cap) - 1` cuts.

*Proof.*  `Phi` starts at `g(N)` (one pile of size `N`) and ends at `0` (every
pile `<= cap`, so every `g = 0`).  By (1) each cut lowers `Phi` by at most 1;
by (2) stacks never lower it; by (3) riffles/moves/routes leave it fixed.  So
`Phi` can fall from `g(N)` to `0` only through at least `g(N)` cuts.  ∎

**Corollary (no stacks).**  In a schedule with **no stacks**, covering is
equivalent to ending with every pile `<= cap`: piles only split, so a card that
reaches a `<= cap` pile stays in `<= cap` piles forever, and at the moment the
last card is covered no `> cap` pile can exist (else its cards were never in a
`<= cap` pile — their pile lineage only shrinks).  Hence a stackless covering
schedule uses `>= g(N)` cuts.

## The one open piece: the exchange (stack-monotonicity) argument

A general covering schedule **may use stacks**, and then the moment the last
card is covered need **not** have `Phi = 0`: a stack can trap already-covered
cards inside a `> cap` pile.  Concrete example (`cap = 3`, `N = 8`, `g(8) = 2`):

```
[8] --cut--> [4,4] --cut--> [1,3,4] --stack(1,3)--> [4,4] --cut--> [1,3,4]
```

Every card is covered (the `1`- and `3`-piles at various times), the schedule
uses 3 cuts, but at the cover-completion moment the configuration is
`[1,3,4]` with `Phi = g(4) = 1 > 0` — the stack trapped the covered cards of
the first `4`.  So the conditional theorem does not apply directly, and the
naive bound "`#cuts >= Phi_initial - min Phi`" is loose here (`2 - 1 = 1 < 2`).

The missing step is therefore precisely:

> **Exchange / stack-monotonicity.**  Any covering schedule can be rearranged
> to end with every pile `<= cap` **without increasing the cut count** —
> equivalently, stacks never help cover, so `min-cover-cuts = g(N)`.

The intuition is that a stack never *newly* covers a card: merging piles of
sizes `a, b` yields `a + b >= a, b`, so if `a + b <= cap` both input piles were
already `<= cap` (their cards already covered), and if `a + b > cap` the merged
pile's cards are covered exactly when they were before.  Making this rigorous
(remove/relocate the stacks that trap covered cards) is the open work; it is
the genuine content of "stacks never help."

## Empirical confirmation

`min-cover-cuts([N]) = g(N)` holds exactly: the relaxed any-split BFS of the
2026-12-17 probe verified it for every `n <= 12, cap <= 5` with and without
zero-cost stacks (34/34), and a direct exact BFS re-run here reproduces
`min_cover_cuts = g(N)` for `(6,3), (7,3), (8,3), (9,3), (10,3), (8,4),
(10,5)` (the `(12,4)` case exceeded the state budget — unresolved, not
evidence).  Since the any-split relaxation lower-bounds the grammar's minimum
and pure prefix-cutting attains `g(N)`, the grammar's minimum cover cut count
is `g(N)` in every case where the BFS completed.

## Consequences and next steps

- The **conditional theorem + the no-stack corollary** give `>= g(N)` cuts for
  every stackless covering schedule; the **exchange step** extends this to all
  covering schedules and certifies the 18 s term (hence the candidate
  `T >= 246 s`).
- **Lean now (clean):** the potential `Phi`, the per-step lemmas (cut `>= -1`
  via `chunkCount_add_le`; stack `>= 0` via superadditivity of `g`), and the
  conditional cut-tree lower bound.
- **Lean (open, harder):** the exchange step.  Together with
  `HumanTimeForcing.lean` and `HumanTimeCutTree.lean` this is what would move
  the candidate `246 s` to certified.
- Certified interval **unchanged** throughout: `[228, 230496] s` proven,
  `121476 s` conjectural.  This note changes no bound; it isolates exactly
  what remains between the current modules and the candidate.