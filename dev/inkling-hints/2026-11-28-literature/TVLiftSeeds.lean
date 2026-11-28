module

public import Shufflemath.TotalVariation
public import Shufflemath.FiberDisintegration
public import Shufflemath.UniformFiber

@[expose] public section

namespace Shufflemath.LiteratureSeeds

-- UNCOMPILED proof candidates. Work at abstract finite types.
open FiniteKernel FiberDisintegration

variable {X Y : Type*} [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y]

/-- A stochastic lift with an exact deterministic readout is a TV isometry. -/
theorem tv_lift_isometry_seed (L : FiniteKernel X Y) (obs : Y → X)
    (hrec : comp L (deterministic obs) = identity) (μ ν : Dist X) :
    Dist.tv (apply μ L) (apply ν L) = Dist.tv μ ν := by
  apply le_antisymm (Dist.kernel_contraction L μ ν)
  have h := Dist.kernel_contraction (deterministic obs) (apply μ L) (apply ν L)
  simpa only [apply_comp, hrec, apply_id_left] using h

/-- This closes the exact macro/micro TV equality for any finite observation. -/
theorem tv_fiber_lift_seed [Nonempty Y] (obs : Y → X)
    (hs : Function.Surjective obs) (μ ν : Dist X) :
    Dist.tv (apply μ (fiberLaw obs hs)) (apply ν (fiberLaw obs hs)) = Dist.tv μ ν :=
  tv_lift_isometry_seed _ obs (fiberLaw_recovers obs hs) μ ν

/-- For a uniform lift, compare directly with the full uniform target. -/
theorem tv_fiber_uniform_seed [Nonempty Y] (obs : Y → X)
    (hs : Function.Surjective obs) (μ : Dist X) :
    Dist.tv (apply μ (fiberLaw obs hs)) (GSR.uniformDist Y) =
      Dist.tv μ (marginalLaw obs) := by
  rw [← marginal_comp_fiber_eq_uniform obs hs]
  exact tv_fiber_lift_seed obs hs μ _

/-- Generic uniform pushforward count: reuse for label and cut fibers. -/
theorem mapUniformFiberMass_seed [Nonempty X] (f : X → Y) (y : Y) :
    Dist.mass ((GSR.uniformDist X).map f) y =
      (Fintype.card {x : X // f x = y} : Rat) / (Fintype.card X : Rat) := by
  classical
  rw [Dist.map_mass_eq_univ_fiber]
  simp only [GSR.mass_uniformDist]
  rw [sum_if_constant]
  simp only [Fintype.card_subtype, div_eq_mul_inv]

/-- A normalized mass constant on one fiber must be its uniform conditional. -/
theorem constant_fiber_mass_seed [Nonempty Y] (obs : Y → X)
    (hs : Function.Surjective obs) (x : X) (μ : Dist Y) (c : Rat)
    (hm : ∀ y, Dist.mass μ y = if obs y = x then c else 0) :
    μ = fiberLaw obs hs x := by
  classical
  have hsum := Dist.sum_mass μ
  rw [Finset.sum_congr rfl (fun y _ => hm y), sum_if_constant] at hsum
  have hmul : ((fiberSet obs x).card : Rat) * c = 1 := by
    simpa only [fiberSet] using hsum
  have hne : ((fiberSet obs x).card : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (fiber_card_pos obs hs x)
  have hc : c = ((fiberSet obs x).card : Rat)⁻¹ := by
    calc
      c = ((fiberSet obs x).card : Rat)⁻¹ * (((fiberSet obs x).card : Rat) * c) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = ((fiberSet obs x).card : Rat)⁻¹ := by rw [hmul, mul_one]
  ext y
  change Dist.mass μ y = Dist.mass (fiberLaw obs hs x) y
  rw [hm, hc, fiberLaw_mass]

end Shufflemath.LiteratureSeeds
