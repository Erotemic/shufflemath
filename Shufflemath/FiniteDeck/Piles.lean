module

public import Shufflemath.FiniteDeck.Fiber
public import Mathlib.Data.Fintype.Basic

-- Only what the results use; the full file is `Earlier/FiniteDeck/Piles.lean`.

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

-- `open Classical` is required at section level (before the `Fintype` on the
-- `∀ p : Fin k` subtype is needed): the per-pile image-membership predicate is
-- not constructively decidable, so the `Fintype (MultiFiber …)` instance only
-- synthesizes under classical logic (the `twoPile_card` / general-`k` route).
open Classical

/-!
# G5: multi-pile algebra — the pile-partition type definitions

Generalizes the two-pile fiber theory (G2) from a left/right split to an
arbitrary number `k` of piles.  A **pile partition** is a family
`posPile : Fin k → Finset (Fin N)` of pairwise-disjoint position sets covering
the deck; a **card allocation** `cardPile : Fin k → Finset (Fin N)` is the
analogous partition of the card universe.  A deck `d` **realizes** the
allocation when each pile's positions map onto the corresponding card pile.

This file establishes the reusable multi-pile type (`MultiFiber`) together
with the **two-pile instantiation** (`twoPilePos`, `twoPileCard`), whose pile
`0` / pile `1` are exactly the G2 left and right piles.  The two-pile/two-color
reduction (a two-pile allocation's fiber equals the G2 `FibType`) and the
general-`k` product-factorial fiber count are the next increments; this
increment fixes the shared type definitions they build on.
-/

/-- A deck `d` **realizes** the card allocation `cardPile` relative to the
    positional partition `posPile` when every pile's positions map onto the
    corresponding card pile. -/
def realizesAllocation (N k : Nat)
    (posPile cardPile : Fin k → Finset (Fin N)) (d : Deck N) : Prop :=
  ∀ p, (posPile p).image (fun q => d q) = cardPile p

/-- The **fiber** over a card allocation: all decks realizing it. -/
abbrev MultiFiber (N k : Nat) (posPile cardPile : Fin k → Finset (Fin N)) : Type :=
  {d : Deck N // realizesAllocation N k posPile cardPile d}

variable (N m : Nat) (hm : m ≤ N)

/- A `Fin 2` element is either `0` or `1`. -/

end FiniteDeck
end Shufflemath
