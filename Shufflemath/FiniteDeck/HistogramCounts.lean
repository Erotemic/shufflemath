module

public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.FixedPairExchange
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.BigOperators
public import Shufflemath.BernoulliLaplaceGeneral
public import Mathlib.Data.Fintype.Prod

-- Only what the results use; the full file is `Earlier/FiniteDeck/HistogramCounts.lean`.

@[expose] public section

namespace Shufflemath.FiniteDeck

open Classical

/-!
# B2 — histogram factorial probabilities (general `p`, `c`)

The general histogram fiber count.  For a reachable histogram `H` (with
representative `A0`), the fiber `F_H := {B : Allocation N p n // signedHist color B = H}`
has constant-sized fibers under the **relabeling map** `g ↦ relabel g A0` from the
color-preserving decks, whose number is `∏ j, r_j!` (color-preserving decks).

The fiber over `B` is exactly the decks taking every cell `cellSet color A0 z`
onto `cellSet color B z`, whose count is `∏ z, H_z!` (via `multiPile_card` on the
cell partition reindexed through `Fintype.equivFin`).  Summing the fiber identity
over `F_H` gives

```
card F_H · ∏ z, H_z! = ∏ j, r_j!
```

and, with `card Allocation · ∏ i, n_i! = N!` from B1, the stationary margin
formula `π(H) = (∏ i, n_i!) · (∏ j, r_j!) / (N! · ∏ z, H_z!)`.

The cell machinery reuses `cellSet`, `cellEquiv`, `sigmaEquiv` and the
elementary image criterion (`cell_image_iff`).
-/

variable {N p c : Nat} {n : Fin p → Nat} {color : Fin N → Fin c}

/-! ## The relabeling map and its fiber card -/

/-- Fiber-card sum: the carrier is the sum of its constant-fiber cardinalities. -/
theorem card_as_fiber_sum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y) : Fintype.card X = ∑ y : Y, Fintype.card {x : X // f x = y} := by
  classical
  let e : X ≃ Σ y : Y, {x : X // f x = y} :=
    { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
      invFun := fun z => z.2.val
      left_inv := fun x => rfl
      right_inv := fun ⟨y, x, hx⟩ => by
        subst y
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]

end Shufflemath.FiniteDeck
