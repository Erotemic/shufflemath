module

public import Mathlib
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Lattice.Basic
public import Shufflemath.FiberDisintegration
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Shufflemath.BernoulliLaplaceFiber
public import Mathlib.Data.Fin.Embedding
public import Shufflemath.PhysicalExchangeReduction
public import Shufflemath.FiniteDeck.ActionConvolution
public import Shufflemath.GSRPermutationLaw
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Shufflemath.FiniteDeck.Gate6TieRank
public import Shufflemath.FiniteDeck.WithinPileOrbit

-- Only what the results use; the full file is `Earlier/Gate6K1Capstone.lean`.

@[expose]
public section

namespace Shufflemath

variable (d : Equiv.Perm (Fin 99))

abbrev Deck (N : Nat := 99) := FiniteDeck.Deck N

/-! ## Gate-6 K1 — the **correct-order** capstone (promoted real module)

    The Gate-6 K1 headline states that the pushforward of the *state-independent*
    perfect full-round law by the deterministic deck action equals the A3
    exchange-then-local-reset kernel applied to the point mass at `d`.

    **Order matters (2026-12-30).**  `conv μ W` applies `μ` first, then `W`
    (`convAsApply` + `act_composition`), so the physical **swap-then-local** round
    is `conv swapLaw rho99Ideal` — *not* `conv rho99Ideal swapLaw` (which is
    local-then-swap and gives a false-looking fiber-symmetric residual).  In the
    correct order the ideal side carries the specific-deck exchange law all the way
    through, so the capstone is a direct consequence of `k1a_riffle_half` +
    `k1_swapMembership_eq_exchangeMembership` — **no 99! enumeration, no K1b
    counting, no recursion-limit bump.**  See
    `docs/planning/proof-strategies/2026-12-30-k1-correct-order-crack.md`.
-/

-- ------------------------------------------------------------------
-- Bookkeeping lemmas (promoted from the development probe `_ProbeGate6K1`;
-- identical content, now importing the real `K1Wall` module).
-- ------------------------------------------------------------------

-- ------------------------------------------------------------------
-- The correct-order capstone
-- ------------------------------------------------------------------

-- The permutation-action kernel of the ideal riffle, at a deck `p`, is exactly
-- the uniform fiber at `membership p` — `k1a_riffle_half` restated at the kernel
-- level (each side is a kernel row, so `apply_pointMass` cancels the point mass).

-- **Linearity of the ideal riffle.**  Applying the ideal within-pile riffle to any
-- deck-law `μ` gives the uniform fiber of `μ`'s *membership* distribution: the
-- riffle preserves the membership (it only reorders within piles) and uniformizes
-- within each fiber, so `apply μ (PAK rho99Ideal) = apply (μ.map membership) localLift`.

-- The correct-order perfect full round: swap first, then within-pile ideal riffle.

end Shufflemath
