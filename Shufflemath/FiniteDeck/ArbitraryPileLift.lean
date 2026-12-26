module

public import Shufflemath.FiniteDeck.PhysicalFixedPair
public import Shufflemath.FiniteDeck.IdealResetBridge

-- Only what the results use; the full file is `Earlier/FiniteDeck/ArbitraryPileLift.lean`.

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

variable {N p c : Nat} {n : Fin p → Nat}

/-!
# Arbitrary-pile histogram lift (finish guide §3)

The fixed-pair quotient development lands the commuting square
`fixedPairQuotient_uniform_fiber_lift`: pushing the allocation-uniform law
through the signed-histogram observation and applying the raw fixed-pair kernel
is the same as applying the histogram quotient and then the uniform fiber lift.
This module assembles that one-step law into an arbitrary exchange list and
lifts the resulting histogram-TV identity to a genuine deck-level certificate
over the block layout:

* `PairExchange` packages a legal fixed-pair step `(i, j, k)` for arbitrary pile
  capacities — including `k = 0`, repeated destinations across the list, and the
  empty list;
* `PairExchange.fiberLaw_compList` is the list-level lift
  `U E_1 … E_t = Q_1 … Q_t U` (pure associativity on top of the one-step law,
  the same shape as `HeteroStep.obsAlloc_compList`);
* `ownerColor_fiberSet_singleton` identifies the allocation fiber of the
  original-owner coloring as a singleton by a direct cell contradiction — no
  color-orbit theorem, no new combinatorial orbit argument;
* `allocTV_eq_histTV` says that from the original-owner start the exact
  allocation TV equals the histogram TV (via `FiberDisintegration.tv_fiber_lift`,
  which cancels the lift on both sides);
* `fiberUniform_run_tv_eq` generalizes to an arbitrary initial histogram that is
  *given* as a uniform conditional lift (the guide's "require a uniform
  conditional lift as the input");
* `arbitraryPile_deck_certificate` combines the terminal certificate
  (`physicalPrefix_tv_le_telescopeBound_add_marginal`) with the observation
  square (`physicalFixedPairKernel_obsAlloc_square`) and the uniform pushforward
  (`uniformDeck_pushforward_eq_uniformAlloc`) to give the deck-level bound
  `histTV + Σ_i C(n_i, 2) / 2^{t_i}` — the conservative general budget computed
  at the original capacities.
-/

namespace PairExchange

end PairExchange

/-- The uniform pushforward of an observation is its fiber marginal. -/
theorem marginalLaw_eq_uniform_pushforward {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β] (observe : β → α) :
    FiberDisintegration.marginalLaw observe = (GSR.uniformDist β).map observe := by
  ext x
  change Dist.mass (FiberDisintegration.marginalLaw observe) x
    = Dist.mass ((GSR.uniformDist β).map observe) x
  rw [FiberDisintegration.marginalLaw_mass, ReversibleQuotient.uniformPushforward_mass]

end FiniteDeck
end Shufflemath
