module

public import Shufflemath.FiniteDeck.LocalEmbed
public import Shufflemath.FiniteDeck.PositionAction
public import Shufflemath.GSRPermutationLaw
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Shufflemath.FiniteDeck.Gate6TieRank
public import Mathlib.Data.Fintype.Prod

-- Only what the results use; the full file is `Earlier/FiniteDeck/EmbedRowBound.lean`.

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

open Shufflemath
open Shufflemath.PermutationLaw

/-- The per-pile ideal noise law: the uniform per-pile law pushed through the embedding. -/
noncomputable def pileIdealNoise (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) : Shufflemath.Dist (Deck N) :=
  (GSR.uniformDist (Equiv.Perm (Fin (n i)))).map (fun q => embedOneDeck N p n hsum i q)

/-- The per-pile ideal row kernel: the ideal reset through the same action. -/
noncomputable def pileIdealKernel (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) : Shufflemath.FiniteKernel (Deck N) (Deck N) :=
  permutationActionKernel (pileIdealNoise N p n hsum i)

end FiniteDeck
end Shufflemath
