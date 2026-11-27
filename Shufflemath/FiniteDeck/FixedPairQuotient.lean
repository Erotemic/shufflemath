module

public import Shufflemath.FiniteDeck.FixedPairExchange

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open Classical

variable {N p c : Nat} {n : Fin p → Nat}

/-!
# Fixed-pair histogram quotient (canonical assembly)

This small module assembles the A1/A2 public results for the fixed-pair
`k`-subset exchange as a genuine histogram quotient, re-using the landed
`FixedPairExchange.lean` development (never re-proving the reverse witness, the
stationarity sum, symmetry in pile indices, or cardinal arithmetic).

**A1** packages the already-proved microscopic state symmetry (`fixedPairKernel_symmetric`,
extracted from the stationarity proof) and the allocation-uniform stationarity as
distribution equalities.  **A2** assembles the normalized reachable histogram
quotient (`fixedPairHistKernel`), the commuting square, the all-step projection,
the weighted detailed balance, and the uniform-fiber lift — the exact pattern of
`HistogramKernel.histStationary_reversible` / `histStationary_uniform_fiber_lift`
for the swap kernel, generalized to the fixed-pair allocation-independent
choice type.  Every statement connects the genuine fixed-pair kernel, the same
`histObserve` / `histStationary`, and the fiber law; no statement settles for
conditional lumpability or reversibility.
-/

/-- The pinned normalized fixed-pair kernel — the allocation-independent
`k`-subset exchange kernel, exported as a stable `FiniteKernel` value (this is
`fun A => fixedPairKernel A i j k hij hki hkj` as a standalone kernel). -/
noncomputable def fixedPairKernelK (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (hki : k ≤ n i) (hkj : k ≤ n j) :
    FiniteKernel (Allocation N p n) (Allocation N p n) :=
  fun A => fixedPairKernel A i j k hij hki hkj

/-- **A1 — distribution-equality packaging of the allocation-uniform stationarity**
(no new sum, no new counting lemma): the uniform allocation law is fixed by one
application of the fixed-pair kernel as a distribution equality. -/
theorem fixedPairKernel_distributionStationary (hsum : (∑ i, n i) = N)
    (i j : Fin p) (k : Nat) (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j) :
    FiniteKernel.apply (uniformAlloc hsum) (fixedPairKernelK i j k hij hki hkj) =
      uniformAlloc hsum := by
  ext A
  exact fixedPairKernel_uniformStationary hsum i j k hij hki hkj A

/-- **A1 — the weighted detailed balance of the uniform allocation law** under the
fixed-pair kernel, packaged as a `DetailedBalance` statement (the microscopic
balance that `fixedPairKernel_uniformStationary` already proves pointwise, now as
a single reusable law via the extracted symmetry `fixedPairKernel_symmetric` and
the constant uniform masses). -/
theorem fixedPairKernel_weightedDetailedBalance (hsum : (∑ i, n i) = N)
    (i j : Fin p) (k : Nat) (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j) :
    DetailedBalance (uniformAlloc hsum) (fixedPairKernelK i j k hij hki hkj) := by
  classical
  letI : Nonempty (Allocation N p n) := nonemptyOfSumCapacities N p n hsum
  intro A B
  have hmx : Dist.mass (uniformAlloc hsum) A = (Fintype.card (Allocation N p n) : Rat)⁻¹ := by
    change Dist.mass (GSR.uniformDist (Allocation N p n)) A = _
    exact GSR.mass_uniformDist A
  have hmy : Dist.mass (uniformAlloc hsum) B = (Fintype.card (Allocation N p n) : Rat)⁻¹ := by
    change Dist.mass (GSR.uniformDist (Allocation N p n)) B = _
    exact GSR.mass_uniformDist B
  change Dist.mass (uniformAlloc hsum) A * Dist.mass (fixedPairKernel A i j k hij hki hkj) B =
    Dist.mass (uniformAlloc hsum) B * Dist.mass (fixedPairKernel B i j k hij hki hkj) A
  rw [hmx, hmy, fixedPairKernel_symmetric A B i j k hij hki hkj]

/-- **A2 — the normalized histogram quotient kernel**: the reachable-quotient of
the fixed-pair kernel over the signed-histogram observation — the genuine
histogram-level fixed-pair exchange kernel over the same `ReachObs (signedHist color)`
as `histSwapKernel` / `histStationary`. -/
noncomputable def fixedPairQuotient (color : Fin N → Fin c) (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j) :
    FiniteKernel
      (@GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color))
      (@GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color)) :=
  fixedPairHistKernel i j k hij hki hkj color

/-- **A2 — the row identity**: the quotient row at the observation of `A` is the
raw kernel's pushforward through the observation (`quotient_at` + strong
lumpability). -/
theorem fixedPairQuotient_at (color : Fin N → Fin c) (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j) (A : Allocation N p n) :
    fixedPairQuotient color i j k hij hki hkj (histObserve N p c n color A) =
      (fixedPairKernel A i j k hij hki hkj).map (histObserve N p c n color) :=
  fixedPairHistKernel_at i j k hij hki hkj color A

/-- **A2 — the commuting square**: pushing the raw fixed-pair kernel through the
histogram observation equals the quotient kernel applied after the observation. -/
theorem fixedPairQuotient_comp_square (color : Fin N → Fin c) (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j) :
    FiniteKernel.comp (fixedPairKernelK i j k hij hki hkj)
        (FiniteKernel.deterministic (histObserve N p c n color)) =
      FiniteKernel.comp (FiniteKernel.deterministic (histObserve N p c n color))
        (fixedPairQuotient color i j k hij hki hkj) :=
  fixedPairHist_comp_square i j k hij hki hkj color

/-- **A2 — one-step quotient stationarity**: `histStationary` is stationary under
the quotient kernel. -/
theorem fixedPairQuotient_stationary (hsum : (∑ i, n i) = N)
    (color : Fin N → Fin c) (i j : Fin p) (k : Nat) (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j) :
    Stationary (histStationary N p c n hsum color) (fixedPairQuotient color i j k hij hki hkj) := by
  exact fixedPairHistKernel_stationary hsum i j k hij hki hkj color

/-- **A2 — the all-step projection**: the histogram law after `t` steps of the raw
fixed-pair kernel is the `t`-step run of the quotient kernel from the projected start. -/
theorem fixedPairQuotient_run_observation (t : Nat) (μ : Dist (Allocation N p n))
    (color : Fin N → Fin c) (i j : Fin p) (k : Nat) (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j) :
    (FiniteKernel.run (fixedPairKernelK i j k hij hki hkj) t μ).map (histObserve N p c n color) =
      FiniteKernel.run (fixedPairQuotient color i j k hij hki hkj) t (μ.map (histObserve N p c n color)) :=
  fixedPairHist_run_observation t μ i j k hij hki hkj color

/-- **A2 — t-step quotient stationarity**: `histStationary` is stationary under any
number of quotient-kernel applications. -/
theorem fixedPairQuotient_run_stationary (hsum : (∑ i, n i) = N)
    (color : Fin N → Fin c) (i j : Fin p) (k : Nat) (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j)
    (t : Nat) :
    FiniteKernel.run (fixedPairQuotient color i j k hij hki hkj) t
        (histStationary N p c n hsum color) =
      histStationary N p c n hsum color :=
  fixedPairHistKernel_run_stationary hsum t i j k hij hki hkj color

/-- **A2 — the weighted detailed balance of the quotient** (`π(y) Q(y,z) = π(z) Q(z,y)`),
the M2 detailed-balance law for the reachable histogram quotient. -/
theorem fixedPairQuotient_reversible (hsum : (∑ i, n i) = N)
    (color : Fin N → Fin c) (i j : Fin p) (k : Nat) (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j)
    (y z : @GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color)) :
    Dist.mass (histStationary N p c n hsum color) y * Dist.mass (fixedPairQuotient color i j k hij hki hkj y) z =
      Dist.mass (histStationary N p c n hsum color) z * Dist.mass (fixedPairQuotient color i j k hij hki hkj z) y :=
  fixedPairHistKernel_reversible hsum i j k hij hki hkj color y z

/-- **A2 — the uniform-fiber lift** (M2 intertwining): starting from any macrostate,
lifting to the fiber-uniform micro law and applying the raw fixed-pair kernel is
exactly the quotient law followed by the fiber-uniform lift. -/
theorem fixedPairQuotient_uniform_fiber_lift (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (hki : k ≤ n i) (hkj : k ≤ n j) (color : Fin N → Fin c)
    [FI : Fintype (@GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color))]
    [DEQ : DecidableEq (@GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color))]
    [DL : DecidableEq (Allocation N p n)]
    [NE : Nonempty (Allocation N p n)] :
    FiniteKernel.comp
        (FiberDisintegration.fiberLaw (histObserve N p c n color) (GenericQuotient.observe_surjective (signedHist color)))
        (fixedPairKernelK i j k hij hki hkj) =
      FiniteKernel.comp
        (fixedPairQuotient color i j k hij hki hkj)
        (FiberDisintegration.fiberLaw (histObserve N p c n color) (GenericQuotient.observe_surjective (signedHist color))) :=
  fixedPairHistKernel_uniform_fiber_lift i j k hij hki hkj color

end FiniteDeck
end Shufflemath
