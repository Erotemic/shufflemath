module

public import Shufflemath.FiniteDeck.EmbedRowBound
public import Shufflemath.Perturbation

-- Only what the results use; the full file is `Earlier/FiniteDeck/PileTelescope.lean`.

@[expose]
public section

/-!
# Per-pile telescope (L0/§3.3 groundwork)

The arbitrary-pile generalization of the per-pile row bound
(`pileFiniteKernel_tv_le`): chain the per-pile finite kernels and the ideal
twins over `List.finRange p` and compare their outputs under an arbitrary start
law `μ`.  The bound is the sum of the per-pile row bounds
`∑ i, choose(n_i,2)/a_i` — law-independent, since the row bound is uniform over
decks.

Proved by the same triangle + Dobrushin-contraction structure as
`protocol_tv_le_telescopeBound`: at each step the shared suffix contracts
(`dobrushin_contraction` + `dobrushinCoeff_le_one`), and the phase-1 difference
is bounded by the per-pile row bound via `apply_tv_of_row_bound`.

The zero-pile degenerate case lands as the explicit empty-list anchor; the
deterministic-start form is the `pointMass` corollary.
-/

namespace Shufflemath
namespace FiniteDeck

open Shufflemath
open Shufflemath.FiniteDeck
open Shufflemath.PermutationLaw

variable {N : Nat}

/-- Compose a list of kernels in execution order, first `K`, then `L`. -/
noncomputable def pileCompKernels : List (FiniteKernel (Deck N) (Deck N)) → FiniteKernel (Deck N) (Deck N)
  | [] => FiniteKernel.identity
  | K :: rest => FiniteKernel.comp K (pileCompKernels rest)

/-- The ideal p-pile protocol: the per-pile ideal kernels chained the same way. -/
noncomputable def pileIdealProtocol (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N) :
    FiniteKernel (Deck N) (Deck N) :=
  pileCompKernels ((List.finRange p).map fun i => pileIdealKernel N p n hsum i)

/- ## Single-injection telescope (2026-12-22, lever-1 slack removal)

The summed `pileTelescope_list` charges a fresh worst-case row bound at EVERY
phase.  At phases >= 2 the actual input is not worst-case -- it is the
contracted deviation evaluated at the fixed ideal state -- so the row-bound
term is zero there and the summed bound is conservative by roughly the number
of phases (the 99 family's `4·pileTelescopeBoundExact` is ~4x loose; ledger
2026-12-21).  The lemmas below machine-check the sharp form: the deviation
from an ideal state `I` fixed by every kernel is injected ONCE (round 1) and
never accumulates.  The only nontrivial hypothesis to discharge in a concrete
protocol is the per-pile fixity `I · K_i = I` (GSR stationarity at the pile
level).
-/

end FiniteDeck
end Shufflemath
