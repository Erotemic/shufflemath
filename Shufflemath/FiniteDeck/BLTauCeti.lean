module

public import Shufflemath.FiniteDeck.ProjectedModes
public import Shufflemath.TauCetiBridge
public import TauCeti.Probability.Kernel.Matrix.Spectral
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open BernoulliLaplaceGeneral TauCetiBridge
open ProbabilityTheory Matrix

/-!
# Tau Ceti consumption for the Bernoulli--Laplace exchange (guide §2.3)

The macro Bernoulli--Laplace exchange chain is a finite Markov chain on the
macrostate interval `BLState N m r`, satisfying exact rational detailed
balance with respect to the hypergeometric stationary law
(`blDetailedBalance`).  This module is the production consumption of that
fact at the Tau Ceti layer:

1. the discrete measurable-space structure on `BLState N m r` (every set is
   measurable — finite state space), plus the `DecidableEq`/`Countable`
   instances the bridge needs;
2. `blIsReversible_toKernel` — the specialization of
   `TauCetiBridge.isReversible_toKernel_iff` to `blDetailedBalance`: the
   bridged exchange kernel is reversible for the bridged stationary measure;
3. `blExists_orthonormal_eigenbasis` — the instantiation of Tau Ceti's
   `Kernel.exists_orthonormal_eigenbasis` (the symmetrized-matrix spectral
   theorem) for the exchange chain: real eigenvalues in `[-1, 1]` indexed by
   states, eigenfunctions orthonormal in the stationary-weighted real form,
   the transition-matrix eigen-equation, the `t`-step kernel expansion, and
   the constant eigenfunction at eigenvalue `1`.

The rational eigen-ladder (`blEigenvalue`), its strict `k = 1` decrease,
pairwise orthogonality, and the `d + 1`-mode eigenbasis
(`Shufflemath.FiniteDeck.ProjectedModes`) are the exact-rational side that
the finite spectral radius and TV bounds (guide §2.3, next step) are built
on; the upstream real decomposition here is the production consumer the
completion contract asks for.
-/

section Instances

variable (N m r : Nat)

/-- The discrete measurable space on the macrostate interval: every set is
measurable (the state space is finite). -/
instance instMeasurableSpaceBLState : MeasurableSpace (BLState N m r) := ⊤

instance instMeasurableSingletonClassBLState :
    MeasurableSingletonClass (BLState N m r) :=
  ⟨fun _ => trivial⟩

instance instDecidableEqBLState : DecidableEq (BLState N m r) := inferInstance

instance instCountableBLState : Countable (BLState N m r) := inferInstance

/-- Every bridged exact kernel is a Markov kernel: `toKernel K` unfolds to
Tau Ceti's `Kernel.ofPMF (fun x => toPMF (K x))`, whose rows are PMF masses,
so Tau Ceti's `IsMarkovKernel (ofPMF p)` instance applies through the
defining equation. -/
noncomputable instance instIsMarkovKernel_toKernel {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (K : FiniteKernel α β) : IsMarkovKernel (toKernel K) := by
  show IsMarkovKernel (Kernel.ofPMF (fun x => toPMF (K x)))
  infer_instance

end Instances

section Spectral

variable {p : ExchangeAdmissible}

/-- The bridged stationary measure charges every macrostate: the
hypergeometric masses are strictly positive (`blStationary_pos`), and the
singleton real mass is exactly the rational mass. -/
theorem blStationaryMeasure_singleton_pos (x : BLState p.N p.m p.r) :
    0 < toMeasure (blStationaryDist p) {x} := by
  have hmass : 0 < (Dist.mass (blStationaryDist p) x : ℝ) := by
    rw [mass_blStationaryDist]
    exact_mod_cast blStationary_pos p x
  have hsing : toMeasure (blStationaryDist p) {x}
      = ENNReal.ofReal (Dist.mass (blStationaryDist p) x : ℝ) := by
    show (toPMF (blStationaryDist p)).toMeasure {x} = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), toPMF_apply]
  rw [hsing]
  exact ENNReal.ofReal_pos.mpr hmass

/-- **Reversibility through the bridge** (guide §2.3): the Tau Ceti kernel
obtained from the macro BL exchange is reversible with respect to the
bridged hypergeometric measure.  This is the specialization of
`isReversible_toKernel_iff` to `blDetailedBalance` — the exact rational
detailed balance casts to the real bridge statement entrywise. -/
theorem blIsReversible_toKernel :
    (toKernel (blExchangeKernel p)).IsReversible (toMeasure (blStationaryDist p)) :=
  Iff.mpr (isReversible_toKernel_iff (blStationaryDist p) (blExchangeKernel p))
    (fun x y => by exact_mod_cast blDetailedBalance p x y)

/-- Transition-matrix entries of the bridged exchange kernel: the real
singleton masses of the `toKernel` rows are exactly the rational exchange
masses. -/
theorem blTransitionMatrix_apply (x y : BLState p.N p.m p.r) :
    (toKernel (blExchangeKernel p)).transitionMatrix x y
      = (Dist.mass (blExchangeKernel p x) y : ℝ) := by
  rw [Kernel.transitionMatrix_apply, toKernel_real_singleton]

/-- **Spectral decomposition of the macro BL exchange** (guide §2.3):
the instantiation of Tau Ceti's `Kernel.exists_orthonormal_eigenbasis`
(the symmetrized-matrix spectral theorem) for the Bernoulli--Laplace
exchange chain.  Real eigenvalues `l j ∈ [-1, 1]` indexed by macrostates,
eigenfunctions orthonormal in the stationary-weighted real form
`∑_x f i x · f j x · π {x}`, the transition-matrix eigen-equation, the
`t`-step kernel expansion
`((toKernel P) ^ t x).real {y} = π {y} · ∑_j l j ^ t · f j x · f j y`,
and the constant eigenfunction at eigenvalue `1`. -/
theorem blExists_orthonormal_eigenbasis :
    ∃ (l : BLState p.N p.m p.r → ℝ) (f : BLState p.N p.m p.r → BLState p.N p.m p.r → ℝ),
      (∀ j, l j ∈ Set.Icc (-1 : ℝ) 1)
        ∧ (∀ i j, ∑ x, f i x * f j x * (toMeasure (blStationaryDist p)).real {x}
              = if i = j then 1 else 0)
        ∧ (∀ j, (toKernel (blExchangeKernel p)).transitionMatrix *ᵥ f j = l j • f j)
        ∧ (∀ (t : ℕ) (x y : BLState p.N p.m p.r),
            (((toKernel (blExchangeKernel p)) ^ t) x).real {y}
              = (toMeasure (blStationaryDist p)).real {y}
                * ∑ j, l j ^ t * f j x * f j y)
        ∧ (∃ j₀, l j₀ = 1 ∧ f j₀ = 1) :=
  Kernel.exists_orthonormal_eigenbasis (toKernel (blExchangeKernel p))
    (toMeasure (blStationaryDist p)) blIsReversible_toKernel
    blStationaryMeasure_singleton_pos

end Spectral

end FiniteDeck
end Shufflemath