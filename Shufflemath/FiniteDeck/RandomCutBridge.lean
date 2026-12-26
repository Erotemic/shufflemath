module

public import Shufflemath.FiniteDeck.BoundaryFiber
public import Shufflemath.FiniteDeck.EulerianBridge
public import Mathlib.Data.Finset.Sum
public import Shufflemath.Gate6K1Capstone
public import Shufflemath.FiniteDeck.BLRefinement
public import Shufflemath.FiniteDeck.FiberResetKernel

-- Only what the results use; the full file is `Earlier/FiniteDeck/RandomCutBridge.lean`.

@[expose] public section

set_option linter.style.haveILetI false

namespace Shufflemath
namespace FiniteDeck

open Finset Classical

/-!
# The §4.4/§3.4 distribution bridge (random-size cut)

This module assembles the remaining L5 leg of the 66-riffle random-size-cut
certificate: the projected pre-error bound
`TV((preCutLaw d).map membership, marginalLaw membership) ≤ 99 / (4·2^16)`.

The construction routes the deck-level membership marginal through the
allocation carrier (`obsAlloc`) and the fixed-cut allocation maps
(`plainCutAllocMap`/`tieCutAllocMap` from `TwoPileComposition`), so that the
allocation-valued bound of `TwoPileComposition` (`twoPile_cutAlloc_tv_le_union_wK_biased`)
is exactly the projected pre-error bound, with the id-uniform law identified as
the ideal reference via the two-pile fiber orbit (`fiberOrbit_equiv`).

**Section 1**: pair-source map composition and the actual/ideal per-pile marginal rewrites.
**Section 2**: the ideal embedded pair law is the conditional deck fiber.
**Section 3**: the two allocation-valued mixture laws and their uniform reference.

All real distribution equalities are generic in `N`, `m`, `a`; the 99-card
specialization is deliberately kept in `RandomCutSchedule`.
-/

/-! ### 2. The ideal embedded pair law is the conditional deck fiber -/

/-- The two-pile block 0 is exactly the left positions (symbolically, even at empty piles). -/
theorem twoPilePartition_zero_eq_leftPositions (N m : Nat) (hm : m ≤ N) :
    twoPilePartition N m 0 = leftPositions N m hm := by
  ext x
  constructor
  · intro hx
    exact (memLeftPositions_val N m hm x).mpr ((twoPilePartition_mem_zero N m hm x).mp hx)
  · intro hx
    exact (twoPilePartition_mem_zero N m hm x).mpr ((memLeftPositions_val N m hm x).mp hx)

end FiniteDeck
end Shufflemath
