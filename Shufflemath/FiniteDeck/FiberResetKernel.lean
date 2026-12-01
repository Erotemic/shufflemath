module

public import Shufflemath.FiniteDeck.Redistribution
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.Partition
public import Shufflemath.UniformFiber
public import Shufflemath.GSR
public import Shufflemath.FiniteDeck.PositionAction
public import Shufflemath.FiniteDeck.MultiPileFiber
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# G6 / §3.2 — the ideal local reset is the local-permutation action kernel

The ideal source-reset kernel `sourceIdealResetKernel` (the uniform law on the fiber of
decks that realize the same allocation as the start deck, via `fiberLaw` over the
`obsAlloc` observation) is exactly the **action kernel** of the uniform law on the family
of local position-permutations.  Concretely:

* `glueBlocks_image_preserve_pile` / `glueBlocks_trans_d_alloc` — the glued
  position-space permutation rearranges positions within each pile, so the deck it
  applies to `d` (transposed on the left) realizes the same allocation.
* `dRestricted`, `leg1` — the restriction of the start deck `d` to each position pile,
  turning a local permutation into a bijection `↥(P i) ≃ ↥(PileCard i)`.
* `multiPile_equivFiber_symm_eq_equivsToMultiPile` — the inverse fiber equiv is the
  gluing map, identified via `roundTripEquivs`.
* `fiberFamilyEquiv` — the total equivalence between the family of local position
  permutations and the deck fiber over the start deck's allocation.
* `fiberFamilyEquiv_val` — its underlying deck is the glued permutation applied to `d`.
* `sourceIdealResetKernel_eq_localPermutationActionKernel` — **the capstone identity**:
  the fiber law produced by the ideal reset equals the action kernel of the uniform
  local-permutation law, by `GSR.map_bijective_uniformDist` + `uniformFiberMapEqFiberLaw`.

No new probability theory; no 99! / Fintype unrolling; standard axioms only.
-/

variable (N p : Nat) (P : Fin p → Finset (Fin N)) (hP : IsPartition P) (d : Deck N)

/-- `pileEquiv` evaluates to the deck's value on the position. -/
theorem pileEquiv_pointwise (N k : Nat) (P C : Fin k → Finset (Fin N)) (i : Fin k) (e : Deck N)
    (hi : (P i).image (fun q => e q) = C i) (zz : {x : Fin N // x ∈ P i}) :
    (pileEquiv N k P C i e hi) zz = ⟨e zz.val, by
      rw [← hi]
      exact Finset.mem_image.mpr ⟨zz.val, zz.property, rfl⟩⟩ := by
  simp only [pileEquiv]
  rfl

/-- The restriction of `d` to pile `i` as a bijection `↥(P i) ≃ ↥(PileCard i)`. -/
noncomputable def dRestricted (i : Fin p) : Equiv ↥(P i) ↥(pileCard (obsAlloc P hP d) i) :=
  pileEquiv N p P (fun i => pileCard (obsAlloc P hP d) i) i d (obsAlloc_pileCard P hP d i).symm

/-- Leg 1: relabel a per-pile local permutation by the restriction of d, turning it into
a bijection `↥(P i) ≃ ↥(PileCard i)`. -/
noncomputable def leg1 :
    (∀ i : Fin p, Equiv.Perm {x : Fin N // x ∈ P i}) ≃
      (∀ i : Fin p, Equiv ↥(P i) ↥(pileCard (obsAlloc P hP d) i)) :=
  have hbij : Function.Bijective (fun u : ∀ i : Fin p, Equiv.Perm {x : Fin N // x ∈ P i} =>
      (fun i => (u i).trans (dRestricted N p P hP d i))) := by
    constructor
    · intro u u' h
      funext i
      apply Equiv.ext
      intro zz
      have h3 : (u i).trans (dRestricted N p P hP d i) = (u' i).trans (dRestricted N p P hP d i) :=
        congrArg (fun g => g i) h
      have h2 := congrArg (fun g => g zz) h3
      simp only [Equiv.trans_apply] at h2
      exact (dRestricted N p P hP d i).injective h2
    · intro v
      let u := fun i => (v i).trans (dRestricted N p P hP d i).symm
      refine ⟨u, ?_⟩
      funext i
      simp only [u, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
  Equiv.ofBijective _ hbij

/-- Leg 2 underlying-deck form: the inverse fiber equiv is the gluing map. -/
theorem multiPile_equivFiber_symm_eq_equivsToMultiPile (N p : Nat) (P C : Fin p → Finset (Fin N))
    (hP : IsPartition P) (hC : IsPartition C) (f : (i : Fin p) → Equiv ↥(P i) ↥(C i)) :
    (multiPile_equivFiber N p P C hP hC).symm f = equivsToMultiPile N p P C hP hC f := by
  apply (multiPile_equivFiber N p P C hP hC).injective
  rw [Equiv.apply_symm_apply]
  exact (roundTripEquivs N p P C hP hC f).symm

/-- The total equivalence: local position-permutation families ≃ the deck fiber over d's allocation. -/
noncomputable def fiberFamilyEquiv :
    (∀ i : Fin p, Equiv.Perm {x : Fin N // x ∈ P i}) ≃
      {x : Deck N // obsAlloc P hP x = obsAlloc P hP d} :=
  (leg1 N p P hP d).trans
    ((multiPile_equivFiber N p P (fun i => pileCard (obsAlloc P hP d) i)
      hP (pileCard_partition P (obsAlloc P hP d))).symm.trans
      (obsAlloc_fiber_equiv P hP (obsAlloc P hP d)).symm)

/-- The underlying deck of the total equivalence: the glued permutation acts on d. -/
theorem fiberFamilyEquiv_val (u : ∀ i : Fin p, Equiv.Perm {x : Fin N // x ∈ P i}) :
    (fiberFamilyEquiv N p P hP d u).val = (glueBlocks P P hP hP u).trans d := by
  ext x
  have hE : (fiberFamilyEquiv N p P hP d u).val =
      glueBlocks P (fun i => pileCard (obsAlloc P hP d) i) hP
        (pileCard_partition P (obsAlloc P hP d)) (leg1 N p P hP d u) := by
    simp only [fiberFamilyEquiv, Equiv.trans_apply]
    rw [multiPile_equivFiber_symm_eq_equivsToMultiPile N p P (fun i => pileCard (obsAlloc P hP d) i)
      hP (pileCard_partition P (obsAlloc P hP d)) (leg1 N p P hP d u)]
    rfl
  rw [hE]
  obtain ⟨i, hx⟩ := hP.1 x
  rw [glueBlocks_apply_member P (fun i => pileCard (obsAlloc P hP d) i) hP
      (pileCard_partition P (obsAlloc P hP d)) (leg1 N p P hP d u) i x hx]
  simp only [leg1, Equiv.coe_ofBijective, Equiv.trans_apply, dRestricted, pileEquiv_pointwise]
  rw [glueBlocks_apply_member P P hP hP u i x hx]

/-- **G6/§3.2 — the ideal local reset is the uniform local-permutation action kernel.**
The ideal source-reset kernel `sourceIdealResetKernel` (uniform over the deck fiber at this
deck's allocation) is exactly the action kernel of the uniform law on the family of local
position-permutations. -/
theorem sourceIdealResetKernel_eq_localPermutationActionKernel (d : Deck N) :
    sourceIdealResetKernel P hP d =
      permutationActionKernel ((GSR.uniformDist (∀ i : Fin p, Equiv.Perm {x : Fin N // x ∈ P i})).map
        (fun u => glueBlocks P P hP hP u)) d := by
  have hE : ∀ u, (fiberFamilyEquiv N p P hP d u).val = (glueBlocks P P hP hP u).trans d :=
    fun u => fiberFamilyEquiv_val N p P hP d u
  -- RHS = kernel applied to d = noise.map (fun p => p.trans d)
  rw [permutationActionKernel]
  -- noise = (uniformDist family).map glueBlocks
  rw [Convexity.StdSimplex.map_map]
  -- (uniformDist family).map (fun u => (glueBlocks u).trans d)
  -- = (uniformDist family).map (fun u => (E u).val)  by fibers
  rw [show (fun u => (glueBlocks P P hP hP u).trans d) = (fun u => (fiberFamilyEquiv N p P hP d u).val)
      from funext fun u => (hE u).symm]
  -- = (uniformDist family .map E.toFun).map Subtype.val
  rw [← Convexity.StdSimplex.map_map (GSR.uniformDist (∀ i : Fin p, Equiv.Perm {x : Fin N // x ∈ P i})) (⇑(fiberFamilyEquiv N p P hP d)) Subtype.val]
  -- = (uniformDist fiber-subtype).map Subtype.val
  letI : Nonempty (∀ i : Fin p, Equiv.Perm {x : Fin N // x ∈ P i}) := ⟨fun i => Equiv.refl _⟩
  letI : Nonempty {x : Deck N // obsAlloc P hP x = obsAlloc P hP d} := ⟨⟨d, rfl⟩⟩
  rw [Shufflemath.GSR.map_bijective_uniformDist (fiberFamilyEquiv N p P hP d)]
  -- = fiberLaw
  rw [Shufflemath.uniformFiberMapEqFiberLaw (obsAlloc P hP) (obsAlloc_surj P hP) (obsAlloc P hP d)]
  -- = sourceIdealResetKernel applied to d
  rfl

end FiniteDeck
end Shufflemath

namespace Shufflemath.FiniteDeck

variable (N p : Nat) (P : Fin p → Finset (Fin N)) (hP : IsPartition P)

/-- The fiber-lift identity for the ideal reset kernel: applying the ideal
local-reset kernel to a deck law is the same as applying the fiber kernel to
the allocation marginal of that law.  This is the kernel identity behind the
fiber-lift TV isometry `tv_fiber_uniform`. -/
theorem apply_sourceIdealResetKernel_eq_fiberLaw (μ : Dist (Deck N)) :
    FiniteKernel.apply μ (sourceIdealResetKernel P hP) =
      FiniteKernel.apply (μ.map (obsAlloc P hP))
        (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
          (obsAlloc_surj P hP)) := by
  classical
  ext b
  change Dist.mass (FiniteKernel.apply μ (sourceIdealResetKernel P hP)) b =
    Dist.mass (FiniteKernel.apply (μ.map (obsAlloc P hP))
      (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
        (obsAlloc_surj P hP))) b
  rw [FiniteKernel.apply_mass, FiniteKernel.apply_mass]
  simp only [sourceIdealResetKernel, Shufflemath.FiberDisintegration.fiberLaw_mass]
  -- LHS: factor over the fiber
  have hLHS : (∑ e : Deck N, μ.mass e *
        (if obsAlloc P hP b = obsAlloc P hP e then
          ((FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP e)).card : Rat)⁻¹
        else 0)) =
      ((FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP b)).card : Rat)⁻¹ *
        (∑ e : Deck N, μ.mass e * (if obsAlloc P hP e = obsAlloc P hP b then 1 else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : obsAlloc P hP e = obsAlloc P hP b
    · rw [ite_eq_left he, ite_eq_left he.symm]
      have hcard : (FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP e)).card =
          (FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP b)).card := by rw [← he]
      rw [hcard]
      ring
    · rw [ite_eq_right (fun h => he (h.symm)), ite_eq_right he, mul_zero]
      ring
  rw [hLHS]
  -- the inner sum is the map mass
  have hmap : (∑ e : Deck N, μ.mass e *
        (if obsAlloc P hP e = obsAlloc P hP b then 1 else 0)) =
      Dist.mass (μ.map (obsAlloc P hP)) (obsAlloc P hP b) := by
    rw [Dist.map_mass_eq_univ_fiber]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : obsAlloc P hP e = obsAlloc P hP b
    · rw [ite_eq_left he, mul_one, ite_eq_left he]
    · rw [ite_eq_right he, ite_eq_right he, mul_zero]
  rw [hmap]
  -- RHS: sum_eq_single (obsAlloc P hP b)
  rw [Finset.sum_eq_single (obsAlloc P hP b)]
  · simp; ring
  · intro A _ hA
    rw [ite_eq_right (fun h => hA h.symm)]
    simp
  · intro hTA
    exact (hTA (Finset.mem_univ _)).elim

end Shufflemath.FiniteDeck

namespace Shufflemath.FiniteDeck

variable (N p : Nat) (P : Fin p → Finset (Fin N)) (hP : IsPartition P)

/-- **Fiber-lift TV isometry for the ideal reset kernel**: applying the ideal
local-reset kernel to a deck law and comparing it with the uniform deck is the
same TV as comparing the allocation marginal of the deck law with the uniform
allocation law.  This is the kernel-level identity used to turn the fiber-lift
law into the allocation-level TV leg of the random-cut certificate. -/
theorem apply_sourceIdealResetKernel_tv_eq_marginal_tv (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ (sourceIdealResetKernel P hP)) (GSR.uniformDist (Deck N)) =
      Dist.tv (μ.map (obsAlloc P hP))
        (Shufflemath.FiberDisintegration.marginalLaw (obsAlloc P hP)) := by
  rw [apply_sourceIdealResetKernel_eq_fiberLaw]
  exact Shufflemath.FiberDisintegration.fiberLaw_apply_tv_eq_marginal_tv (obsAlloc P hP)
    (obsAlloc_surj P hP) (μ.map (obsAlloc P hP))

end Shufflemath.FiniteDeck
