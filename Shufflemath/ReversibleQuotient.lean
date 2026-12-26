module

public import Shufflemath.FiberDisintegration

-- Only what the results use; the full file is `Earlier/ReversibleQuotient.lean`.

@[expose] public section

namespace Shufflemath.ReversibleQuotient

/-! ## Reversible-quotient theory, abstractly.

For a symmetric stationary fiber-preserving kernel `K` and a strongly lumpable
observation `f`, this module proves:

* the block-mass identity `blockMass_eq` (the stationary joint edge law
  pushed through the observation factors as the quotient joint edge law),
* the resulting detailed-balance law `reversible_quotient`,
* the uniform pushforward mass formula `uniformPushforward_mass`,
* the fiber-weight balance `fiber_weight_balance`,
* the uniform-fiber lift `fiberLaw_comp_eq_quotient_fiberLaw`: the lifted
  kernel `comp U K` and the quotient-pushed kernel `comp Q U` coincide.

Nothing here mentions allocations, decks, or counts — only abstract `α`/`β`,
`Dist` and kernel algebra. -/

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]

/-- The mass of a pushforward at `y` is the sum of the source masses over the
fiber of `y`. -/
theorem map_mass_on_fiber (mu : Dist β) (f : β → α) (y : α) :
    Dist.mass (mu.map f) y =
      ∑ x ∈ (Finset.univ.filter (fun x : β => f x = y)), Dist.mass mu x := by
  classical
  rw [Dist.map_mass_eq_univ_fiber, Finset.sum_filter]

/-- The uniform pushforward mass at a fiber: the mass equals the fiber
cardinality over the total microscopic card. -/
theorem uniformPushforward_mass [Nonempty β] (f : β → α) (y : α) :
    Dist.mass ((GSR.uniformDist β).map f) y =
      ((FiberDisintegration.fiberSet f y).card : Rat) / (Fintype.card β : Rat) := by
  classical
  rw [map_mass_on_fiber]
  simp only [GSR.mass_uniformDist, FiberDisintegration.fiberSet]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end Shufflemath.ReversibleQuotient
