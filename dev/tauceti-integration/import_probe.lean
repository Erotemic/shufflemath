/-
Isolated Tau Ceti import probe (final-acceptance verification contract item 3).

Compile from the repository root with:

    lake env lean dev/tauceti-integration/import_probe.lean

This checks, against the pinned dependency graph (TauCeti
6a08df592dbe16c29dca320a9e3ee2425e573d66, official repository only), that the
Tau Ceti declarations production code actually depends on resolve with the
expected shapes.  Every declaration checked below is referenced by
`Shufflemath/TauCetiBridge.lean`; a failure here means a dependency upgrade
broke the interoperability layer before any build does.

The `#check` lines print the resolved types (diagnostic); any unresolved or
mis-shaped declaration is an error with a non-zero exit code.  This file is an
opt-in verification probe, not a Lake target and not imported by production
code.
-/
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.Kernel.Invariance
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

open MeasureTheory ProbabilityTheory

-- Kernel construction from exact distributions (bridge `toKernel`).
#check @ProbabilityTheory.Kernel.ofPMF
#check @ProbabilityTheory.Kernel.ofPMF_apply

-- Invariance / detailed-balance criteria (bridge `isInvariant_toKernel_iff`,
-- `isReversible_toKernel_iff`).
#check @ProbabilityTheory.Kernel.Invariant
#check @ProbabilityTheory.Kernel.IsReversible
#check @ProbabilityTheory.Kernel.invariant_ofPMF_toMeasure_iff
#check @ProbabilityTheory.Kernel.isReversible_ofPMF_toMeasure_iff

-- TV-distance convention bridge (bridge `dist_tv_eq_tvDist_div_two`).
#check @MeasureTheory.tvDist_eq_tsum_abs_singleton
