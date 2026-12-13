import Shufflemath.FiniteDeck.GeneralSearch

/-!
# Executable driver: repaired general search on the two-pile six-card instance

Operator review 2026-12-11 §3: "Demonstrate an executable selected result on
a genuinely nontrivial manageable non-Commander domain."

Run with:

    lake env lean dev/two_pile_search_driver.lean

Expected output (runtime ~70s):

* `3066` — the proven-reduced domain length (511 zero-free sequences × 6
  telescoped riffle vectors; `twoPile_reduced_length`);
* `some (8, 14, 12, 34)` — the `gBest` selection over the reduced domain:
  8 exchanges, riffle counts r = (14, 12), declared cost 34, which is the
  oracle optimum for the (maxLen, maxK, maxR) = (8, 1, 14) cutoff;
* `some (388586611 / 391820820480)` — the selected candidate's own certified
  histogram budget, ≈ 9.917e-4 < 1/1000.

The theorem `twoPile_selected` in `Shufflemath/FiniteDeck/GeneralSearch.lean`
then lifts this executable result to optimality over the full
19,660,725-candidate domain (via `twoPile_reduce`) and to physical-kernel
soundness (TV < 1/1000 from every start deck).
-/

open Shufflemath Shufflemath.FiniteDeck
open Shufflemath.FiniteDeck.GeneralOptimizer

#eval twoPileReduced.length

#eval (gBest genBetter (genFeasible twoPileGenConfig twoPileT0 8 1 14 (1 / 1000))
        twoPileReduced).map
    (fun c => (c.seq.length, c.r 0, c.r 1, genCost c))

#eval (gBest genBetter (genFeasible twoPileGenConfig twoPileT0 8 1 14 (1 / 1000))
        twoPileReduced).map
    (fun c => genCertifiedBudget twoPileGenConfig twoPileT0 c)