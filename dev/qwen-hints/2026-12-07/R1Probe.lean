/-
  Typed R1 probe (WO3 / subtask 3.5): mirrors ConsumerDraft.lean `cut_singleton`
  against the production export surface.  Compiles via
  `lake env lean dev/qwen-hints/2026-12-07/R1Probe.lean`, proving that
  `fiber_cut_reset` and the R1 kernel names (`fiberLawKernel`,
  `cutPickSwapKernel`, `sourceIdealResetKernel`, `cutPickExchKernel`, `CutPick`)
  are real production exports, not drafts.  Not imported into the library and
  never used as an axiom source.
-/
import Shufflemath

open Shufflemath Shufflemath.FiniteDeck

namespace OperatorR1Probe

/-- The R1 singleton cancellation at the production interface: `(U;D);H = Q;U`.
This is exactly `ConsumerDraft.lean`'s `cut_singleton`, discharged by the
production theorem `fiber_cut_reset`. -/
theorem cut_singleton {N p : Nat} (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (c : CutPick P) :
    FiniteKernel.comp (FiniteKernel.comp (fiberLawKernel P hP) (cutPickSwapKernel P hP c))
      (sourceIdealResetKernel P hP) =
    FiniteKernel.comp (cutPickExchKernel P hP c) (fiberLawKernel P hP) := by
  exact fiber_cut_reset P hP c

end OperatorR1Probe