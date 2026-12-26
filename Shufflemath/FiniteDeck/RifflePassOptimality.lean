module

public import Shufflemath.FiniteDeck.WordRiffleEuler
public import Mathlib
public import Mathlib.Data.Fin.Embedding

-- Only what the results use; the full file is `Earlier/FiniteDeck/RifflePassOptimality.lean`.

@[expose] public section

/-!
# Kernel-verified pass-count optimality for the single-pile riffle

`WordRiffleEuler` identifies the `t`-pass riffle law with the GSR(`2^t`) rank
permutation law and pins its exact TV as the executable scalar
`localTVNum s (2^t) / localTVDen s (2^t)`.  This module turns that scalar into
**minimality statements about pass counts**, with two structural ingredients and
three headline instances.

The structural ingredients are deck-size-free and noise-law-free:

1. **Haar stationarity** (`conv_uniformDist_right`): the uniform law is a fixed
   point of right convolution, `conv U W = U`, for *any* law `W`.  (Left
   translation by a fixed permutation moves the uniform fiber onto itself, so
   the convolution mass redistributes to uniform again.)
2. **Contraction at the uniform target** (`tv_conv_right_uniform_le`): one more
   riffle cannot increase the TV distance to uniform, `tv (conv P W) U ≤ tv P U`,
   for any preceding law `P` and any noise `W`.  Proof: rewrite the target as
   `conv U W` (stationarity), express both sides as `FiniteKernel.apply` of the
   permutation-action kernel (`convAsApply`), and apply the unconditional
   kernel contraction `Dist.kernel_contraction`.

Inducting on the pass count gives **antitonicity**
(`tv_powConv_singleRiffleLaw_antitone_of_le`): more riffles never hurt.  Then
the minimality predicate `riffleMinPasses s t eps` ("`t` passes achieve TV
`≤ eps` and no smaller count does") needs only the two boundary scalars:
`riffleMinPasses_of_boundary` propagates the failure at `t - 1` to every
smaller pass count by antitonicity.

The three instances are fully kernel-verified — the reach side uses the pins of
`ExactTV` (`localTVNum_6_256`, `localTVNum_6_2048`, `localTVNum_4_2048`) and
the boundary side the new `a = 128` / `a = 1024` pins:

- 6 cards, `eps = 1/100`: **8 passes minimal** (TV(8) = 0.00778, TV(7) = 0.01556);
- 6 cards, `eps = 1/1000`: **11 passes minimal** (TV(11) = 0.000972, TV(10) = 0.001945);
- 4 cards, `eps = 1/1000`: **11 passes minimal** (TV(11) = 0.00057, TV(10) = 0.00114).

These match the oracle-verified pass counts of the planner ledger, now as
Lean theorems about the convolution law rather than Python computations.
-/

namespace Shufflemath.FiniteDeck

variable (s : Nat)

/-! ### The executable pass-count TV and minimality -/

/-- The exact TV of the `t`-pass riffle law as an executable rational scalar:
`localTVNum s (2^t) / localTVDen s (2^t)`. -/
def rifflePassTV (s t : Nat) : Rat := (localTVNum s (2 ^ t) : Rat) / localTVDen s (2 ^ t)

theorem rifflePassTV_eq_tv (hn : 0 < s) (t : Nat) :
    rifflePassTV s t =
      Dist.tv (powConv (singleRiffleLaw s) t) (GSR.uniformDist (Equiv.Perm (Fin s))) :=
  (tv_powConv_singleRiffleLaw_eq_localTV s hn t).symm

end Shufflemath.FiniteDeck
