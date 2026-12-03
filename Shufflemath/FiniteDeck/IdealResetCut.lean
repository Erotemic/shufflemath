module

public import Shufflemath.FiniteDeck.Redistribution
public import Shufflemath.FiniteDeck.DeterministicFixedCut
public import Shufflemath.FiniteDeck.FiberResetKernel
public import Shufflemath.FiberDisintegration
public import Shufflemath.GSR
public import Shufflemath.ReversibleQuotient
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

variable {N p q : Nat}

/-!
# The ideal reset-before-cut law — idempotency + stationarity

Deck-level facts behind the R1 "ideal reset-before-cut" semantics for the
deterministic fixed-size cut (task 3.2):

1. **Allocation-preservation** — applying the ideal reset and then observing
   the allocation is the same as observing the start law: the reset leaves
   the observed allocation unchanged.
2. **Idempotency** — applying the ideal reset twice is applying it once.
3. **Uniform-stationarity** — the uniform deck law is fixed by the ideal
   reset: `apply uniformDist sourceIdealResetKernel = uniformDist`.
4. **The composition** — uniform deck → deterministic fixed-size cut →
   ideal reset = uniform deck law (the strongest form of the R1
   reset-before-cut identity).

All proofs are exact kernel/fiber identities — no new axioms, no counting.
-/

/-! ## 1. Allocation preservation of the ideal reset -/

/-- The mass of the ideal-reset law at a deck is the inverse fiber size of
the deck's observed allocation times the marginal mass of that allocation. -/
theorem apply_sourceIdealResetKernel_mass_eq_fiberCard_inv_mul_marginal (μ : Dist (Deck N))
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P) (b : Deck N) :
    Dist.mass (FiniteKernel.apply μ (sourceIdealResetKernel P hP)) b =
      ((FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP b)).card : Rat)⁻¹ *
        Dist.mass (μ.map (obsAlloc P hP)) (obsAlloc P hP b) := by
  classical
  rw [FiniteKernel.apply_mass]
  simp only [sourceIdealResetKernel, FiberDisintegration.fiberLaw_mass]
  -- summand: μ.mass e * (if obsAlloc b = obsAlloc e then Cf(obsAlloc e)⁻¹ else 0)
  have key : ∀ e : Deck N,
      μ.mass e * (if obsAlloc P hP b = obsAlloc P hP e then
        ((FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP e)).card : Rat)⁻¹
      else 0) =
      ((FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP b)).card : Rat)⁻¹ *
        (μ.mass e * (if obsAlloc P hP b = obsAlloc P hP e then 1 else 0)) := by
    intro e
    by_cases hbe : obsAlloc P hP b = obsAlloc P hP e
    · have hcf : (FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP e)).card =
          (FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP b)).card := by
        rw [hbe]
      simp [hbe, hcf]
      ring
    · simp [hbe]
  rw [Finset.sum_congr rfl (fun e _ => key e), ← Finset.mul_sum]
  -- Cf(b)⁻¹ * ∑ e, μ.mass e * (if obsAlloc b = obsAlloc e then 1 else 0)
  have hmarginal : (∑ e : Deck N, μ.mass e * (if obsAlloc P hP b = obsAlloc P hP e then 1 else 0)) =
      Dist.mass (μ.map (obsAlloc P hP)) (obsAlloc P hP b) := by
    rw [Dist.map_mass_eq_univ_fiber]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hbe : obsAlloc P hP b = obsAlloc P hP e
    · rw [ite_eq_left hbe, ite_eq_left hbe.symm, mul_one]
    · rw [ite_eq_right hbe, ite_eq_right (Ne.symm hbe)]
      simp
  rw [hmarginal]

/-- Applying the ideal reset and then observing the allocation is the same
as the observation of the start law: the ideal reset refills the fiber of
the observed allocation, leaving the allocation unchanged. -/
theorem apply_sourceIdealResetKernel_map_obsAlloc (μ : Dist (Deck N))
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (z : Allocation N p (fun i => (P i).card)) :
    Dist.mass ((FiniteKernel.apply μ (sourceIdealResetKernel P hP)).map (obsAlloc P hP)) z =
      Dist.mass (μ.map (obsAlloc P hP)) z := by
  classical
  have hmap : Dist.mass ((FiniteKernel.apply μ (sourceIdealResetKernel P hP)).map (obsAlloc P hP)) z =
      (∑ b : Deck N, (if obsAlloc P hP b = z then Dist.mass (FiniteKernel.apply μ (sourceIdealResetKernel P hP)) b else 0)) :=
      Dist.map_mass_eq_univ_fiber _ _ _
  rw [hmap]
  simp_rw [apply_sourceIdealResetKernel_mass_eq_fiberCard_inv_mul_marginal]
  -- summands: if obsAlloc b = z then Cf(obsAlloc b)⁻¹ * marginal (obsAlloc b) else 0
  have h2 : ∀ b : Deck N, (if obsAlloc P hP b = z then
      ((FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP b)).card : Rat)⁻¹ *
        Dist.mass (μ.map (obsAlloc P hP)) (obsAlloc P hP b) else 0) =
    (if obsAlloc P hP b = z then
      ((FiberDisintegration.fiberSet (obsAlloc P hP) z).card : Rat)⁻¹ *
        Dist.mass (μ.map (obsAlloc P hP)) z else 0) := by
    intro b
    split_ifs with hb
    · rw [hb]
    · rfl
  simp_rw [h2]
  -- LHS = ∑ b, (if obsAlloc b = z then Cf(z)⁻¹ * marginal z else 0) = Cf(z) * (Cf(z)⁻¹ * marginal z)
  have hsum_eq : (∑ b : Deck N, (if obsAlloc P hP b = z then
      ((FiberDisintegration.fiberSet (obsAlloc P hP) z).card : Rat)⁻¹ *
        Dist.mass (μ.map (obsAlloc P hP)) z else 0)) =
    Dist.mass (μ.map (obsAlloc P hP)) z := by
    rw [FiberDisintegration.sum_if_constant (Finset.univ : Finset (Deck N))
      (fun b => obsAlloc P hP b = z)
      (((FiberDisintegration.fiberSet (obsAlloc P hP) z).card : Rat)⁻¹ *
        Dist.mass (μ.map (obsAlloc P hP)) z)]
    have hfilter : (Finset.univ.filter fun b : Deck N => obsAlloc P hP b = z) =
        FiberDisintegration.fiberSet (obsAlloc P hP) z := rfl
    rw [hfilter]
    have hpos : ((FiberDisintegration.fiberSet (obsAlloc P hP) z).card : Rat) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.ne_of_gt (FiberDisintegration.fiber_card_pos (obsAlloc P hP)
        (obsAlloc_surj P hP) z))
    rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  rw [hsum_eq]

/-! ## 2. Idempotency of the ideal reset kernel -/

/-- **Idempotency of the ideal reset kernel.** Applying the reset twice is
applying it once — the output is already fiber-uniform, so re-resetting
changes nothing. -/
theorem sourceIdealResetKernel_idempotent (μ : Dist (Deck N))
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    FiniteKernel.apply (FiniteKernel.apply μ (sourceIdealResetKernel P hP))
      (sourceIdealResetKernel P hP) =
      FiniteKernel.apply μ (sourceIdealResetKernel P hP) := by
  classical
  have h : (FiniteKernel.apply μ (sourceIdealResetKernel P hP)).map (obsAlloc P hP) =
      μ.map (obsAlloc P hP) := by
    ext z
    exact apply_sourceIdealResetKernel_map_obsAlloc μ P hP z
  calc FiniteKernel.apply (FiniteKernel.apply μ (sourceIdealResetKernel P hP))
        (sourceIdealResetKernel P hP)
      = FiniteKernel.apply ((FiniteKernel.apply μ (sourceIdealResetKernel P hP)).map (obsAlloc P hP))
          (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP)) := by
        rw [apply_sourceIdealResetKernel_eq_fiberLaw]
    _ = FiniteKernel.apply (μ.map (obsAlloc P hP))
          (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP)) := by
        rw [h]
    _ = FiniteKernel.apply μ (sourceIdealResetKernel P hP) := by
        rw [apply_sourceIdealResetKernel_eq_fiberLaw]

/-! ## 3. Uniform-stationarity of the ideal reset kernel -/

/-- **Uniform-stationarity.** The uniform deck law is fixed by the ideal
reset kernel: applying the reset to the uniform law returns the uniform law.
This is the `U H = U` leg of the reset-before-cut composition. -/
theorem uniformDist_apply_sourceIdealResetKernel [Nonempty (Deck N)]
    (p : Nat) (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    FiniteKernel.apply (GSR.uniformDist (Deck N)) (sourceIdealResetKernel P hP) =
      GSR.uniformDist (Deck N) := by
  classical
  ext x
  change Dist.mass (FiniteKernel.apply (GSR.uniformDist (Deck N))
      (sourceIdealResetKernel P hP)) x = Dist.mass (GSR.uniformDist (Deck N)) x
  rw [apply_sourceIdealResetKernel_eq_fiberLaw]
  rw [FiniteKernel.apply_mass]
  simp only [FiberDisintegration.fiberLaw_mass, ReversibleQuotient.uniformPushforward_mass]
  -- summands: (fiberCard z / card) * (if obsAlloc x = z then fiberCard z⁻¹ else 0)
  rw [Finset.sum_eq_single (obsAlloc P hP x)]
  · rw [ite_eq_left rfl]
    have hpos : ((FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP x)).card : Rat) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.ne_of_gt (FiberDisintegration.fiber_card_pos (obsAlloc P hP)
        (obsAlloc_surj P hP) (obsAlloc P hP x)))
    have hcard : (Fintype.card (Deck N) : Rat) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hpos, one_div]
    simp [GSR.mass_uniformDist]
  · intro z _ hz
    rw [ite_eq_right (Ne.symm hz)]
    simp
  · intro hTA
    exact (hTA (Finset.mem_univ _)).elim

/-! ## 4. The reset-before-cut composition -/

/-- **The reset-before-cut law** — starting from the uniform deck law, the
deterministic fixed-size cut followed by the ideal reset leaves the uniform
law unchanged: `U D_i H = U`.  This is the strongest form of the R1
"ideal reset-before-cut" identity — the reset erases the cut completely. -/
theorem uniformDist_deterministicCut_then_idealReset (N m k : Nat)
    (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    FiniteKernel.apply
      (FiniteKernel.apply (GSR.uniformDist (Deck N)) (deterministicCutKernel hm hk0 hk1))
      (sourceIdealResetKernel (twoPilePartition N m) (twoPilePartition_isPartition N m hm)) =
      GSR.uniformDist (Deck N) := by
  classical
  rw [uniformDist_apply_deterministicCutKernel hm hk0 hk1]
  exact uniformDist_apply_sourceIdealResetKernel 2 (twoPilePartition N m)
    (twoPilePartition_isPartition N m hm)

/-- **Repeated reset-before-cut.** Applying the deterministic cut and the
ideal reset twice still leaves the uniform law unchanged — the protocol is
idempotent at the law level, so a pre-reset law and its repeated post-reset
law coincide. -/
theorem uniformDist_deterministicCut_then_idealReset_repeated (N m k : Nat)
    (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    FiniteKernel.apply
      (FiniteKernel.apply
        (FiniteKernel.apply (GSR.uniformDist (Deck N)) (deterministicCutKernel hm hk0 hk1))
        (sourceIdealResetKernel (twoPilePartition N m) (twoPilePartition_isPartition N m hm)))
      (sourceIdealResetKernel (twoPilePartition N m) (twoPilePartition_isPartition N m hm)) =
      GSR.uniformDist (Deck N) := by
  rw [uniformDist_deterministicCut_then_idealReset N m k hm hk0 hk1]
  exact uniformDist_apply_sourceIdealResetKernel 2 (twoPilePartition N m)
    (twoPilePartition_isPartition N m hm)

end FiniteDeck
end Shufflemath
