module

public import Shufflemath.FiniteDeck.MixingBound
public import Shufflemath.FiniteDeck.UniformExchange
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.HistogramKernel
public import Shufflemath.FiberDisintegration

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# G8 — the position-swap commuting square (exact, generic)

The exact allocation-level commuting square for the uniform position-swap
kernel (guide §6.1, `2026-11-30-capstone-after-431c46b.md`). The deck-level
position-transposition kernel applied to a deterministic deck, then observed
allocation-wise, is exactly the allocation-level swap kernel applied to the
observed allocation:

* `deck_symm_cardTransposition` — the deck-symm of a card transposition is the
  position transposition (per-card case split).
* `obsAlloc_trans_transposition_eq_swapPiles` — the pointwise identity:
  `obsAlloc P hP ((transposition a b).trans d) =
   swapPiles (obsAlloc P hP d) (d a) (d b)`, even when `a = b`.
* `positionSwapKernel_obsAlloc_eq_swapKernel` — the row-level identity:
  `(positionSwapKernel hN d).map (obsAlloc P hP) =
   swapKernel hN (obsAlloc P hP d)`, via the pointwise identity and the
  uniform-pair invariance under the relabeling `(a,b) ↦ (d a, d b)`
  (`Equiv.prodCongr d d` + `GSR.map_bijective_uniformDist`).
* `positionSwapKernel_obsAlloc_square` — the kernel commuting square:
  `comp (positionSwapKernel hN) (deterministic obs) =
   comp (deterministic obs) (swapKernel hN)`.
* `positionSwapKernel_obsAlloc_run_eq` — the all-`t` allocation observation
  identity (exact simulation of the `t`-fold run:
  `(run K t μ).map obs = run Q t (μ.map obs)`), from the generic
  `GenericQuotient.run_observation` with the square.
* `swapKernel_tv_run_le_min_ofAlloc` — the inherited finite-`N` bound
  (`positionSwapKernel_tv_run_uniform_le_min`) lifted to **every initial
  allocation law**: lift `μ` to the deck space via the fiber-uniform lift
  (`fiberLaw`), observe exactly, then apply `Dist.tv_map_contraction` and
  the deck-level bound.

No 99! enumeration; standard axioms only.
-/

variable {N : Nat} {p : Nat} {n : Fin p → Nat}

/-- The transposition equiv is its own inverse. -/
theorem transposition_symm_apply (a b y : Fin N) :
    (transposition a b).symm y = transposition a b y := by
  apply Equiv.injective (transposition a b)
  rw [Equiv.apply_symm_apply, transposition_apply, transposition_apply]
  exact (cardTransposition_involution a b y).symm

/-- **Deck-symm of a card transposition is the position transposition**:
    `d.symm (cardTransposition (d a) (d b) x) = transposition a b (d.symm x)`.
    Per-card case split on `x`. -/
theorem deck_symm_cardTransposition (d : Deck N) (a b x : Fin N) :
    d.symm (cardTransposition (d a) (d b) x) = transposition a b (d.symm x) := by
  by_cases h1 : x = d a
  · subst h1
    have ht1 : cardTransposition (d a) (d b) (d a) = d b := by
      simp [cardTransposition]
    have ht2 : transposition a b (d.symm (d a)) = b := by
      rw [show d.symm (d a) = a by exact Equiv.symm_apply_apply d a]
      rw [transposition_apply]
      simp [cardTransposition]
    rw [ht1, Equiv.symm_apply_apply d b, ht2]
  · by_cases h2 : x = d b
    · subst h2
      have ht1 : cardTransposition (d a) (d b) (d b) = d a := by
        simp [cardTransposition, h1]
      have ht2 : transposition a b (d.symm (d b)) = a := by
        rw [show d.symm (d b) = b by exact Equiv.symm_apply_apply d b]
        rw [transposition_apply]
        simp [cardTransposition]
      rw [ht1, Equiv.symm_apply_apply d a, ht2]
    · have ht1 : cardTransposition (d a) (d b) x = x := by
        simp [cardTransposition, h1, h2]
      have hxa2 : d.symm x ≠ a := by
        intro h
        apply h1
        calc x = d (d.symm x) := (Equiv.apply_symm_apply d x).symm
          _ = d a := by rw [h]
      have hxb2 : d.symm x ≠ b := by
        intro h
        apply h2
        calc x = d (d.symm x) := (Equiv.apply_symm_apply d x).symm
          _ = d b := by rw [h]
      rw [ht1, show d.symm x = d.symm x from rfl]
      rw [transposition_apply]
      simp [cardTransposition, hxa2, hxb2]

/-- **Pointwise identity (G8)**: swapping positions `a` and `b` of a deck and
then observing the allocation of the positional partition `P` is the same
allocation as swapping the two cards `d a` and `d b` in the observed allocation. -/
theorem obsAlloc_trans_transposition_eq_swapPiles
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P) (d : Deck N) (a b : Fin N) :
    obsAlloc P hP ((transposition a b).trans d) =
      swapPiles (obsAlloc P hP d) (d a) (d b) := by
  classical
  apply Subtype.ext
  funext x
  have hLHS : (obsAlloc P hP ((transposition a b).trans d)).val x =
      pileOwner P hP (transposition a b (d.symm x)) := by
    show pileOwner P hP (((transposition a b).trans d).symm x) =
      pileOwner P hP (transposition a b (d.symm x))
    rw [Equiv.symm_trans, Equiv.trans_apply, transposition_symm_apply]
  have hRHS : (swapPiles (obsAlloc P hP d) (d a) (d b)).val x =
      (obsAlloc P hP d).val (cardTransposition (d a) (d b) x) := by
    show swapOwner (obsAlloc P hP d) (d a) (d b) x =
      (obsAlloc P hP d).val (cardTransposition (d a) (d b) x)
    exact swapOwner_eq_cardTransposition _ _ _ _
  rw [hLHS, hRHS]
  have hObs : (obsAlloc P hP d).val (cardTransposition (d a) (d b) x) =
      pileOwner P hP (d.symm (cardTransposition (d a) (d b) x)) := rfl
  rw [hObs, deck_symm_cardTransposition]

/-- **Row-level identity (G8)**: the deck-level position-swap kernel applied to
`d`, pushed through the allocation observation, equals the allocation-level swap
kernel applied to the observed allocation. -/
theorem positionSwapKernel_obsAlloc_eq_swapKernel (hN : 0 < N)
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P) (d : Deck N) :
    (positionSwapKernel hN d).map (obsAlloc P hP) =
      swapKernel hN (obsAlloc P hP d) := by
  haveI : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
  rw [positionSwapKernel_eq hN d]
  rw [Convexity.StdSimplex.map_map]
  have hfn : (fun ab : Fin N × Fin N => obsAlloc P hP ((transposition ab.1 ab.2).trans d)) =
      (fun ab : Fin N × Fin N => swapPiles (obsAlloc P hP d) (d ab.1) (d ab.2)) := by
    funext ab
    exact obsAlloc_trans_transposition_eq_swapPiles P hP d ab.1 ab.2
  rw [hfn]
  have hcomp : (fun ab : Fin N × Fin N => swapPiles (obsAlloc P hP d) (d ab.1) (d ab.2)) =
      (fun p : Fin N × Fin N => swapPiles (obsAlloc P hP d) p.1 p.2) ∘ (Equiv.prodCongr d d) := by
    funext ab
    rfl
  rw [hcomp, Convexity.StdSimplex.map_comp]
  rw [GSR.map_bijective_uniformDist (Equiv.prodCongr d d)]
  rfl

/-- **The kernel commuting square (G8)**: the deck-level position-swap kernel
followed by the deterministic allocation observation equals the deterministic
observation followed by the allocation-level swap kernel. -/
theorem positionSwapKernel_obsAlloc_square (hN : 0 < N)
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    FiniteKernel.comp (positionSwapKernel hN)
      (FiniteKernel.deterministic (obsAlloc P hP)) =
      FiniteKernel.comp (FiniteKernel.deterministic (obsAlloc P hP)) (swapKernel hN) := by
  funext d
  change FiniteKernel.apply (positionSwapKernel hN d)
      (FiniteKernel.deterministic (obsAlloc P hP)) =
    FiniteKernel.apply (Dist.pointMass (obsAlloc P hP d)) (swapKernel hN)
  rw [GSR.apply_deterministic, positionSwapKernel_obsAlloc_eq_swapKernel,
      FiniteKernel.apply_pointMass]

/-- **All-`t` allocation observation identity (G8)**: running the deck-level
position-swap kernel `t` times from an initial law `μ` and then observing the
allocation is the same as running the allocation-level swap kernel `t` times
from the observed initial allocation. Exact simulation — no independence
assumption on the initial law. -/
theorem positionSwapKernel_obsAlloc_run_eq (hN : 0 < N)
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P) (t : Nat) (μ : Dist (Deck N)) :
    (FiniteKernel.run (positionSwapKernel hN) t μ).map (obsAlloc P hP) =
      FiniteKernel.run (swapKernel hN) t (μ.map (obsAlloc P hP)) := by
  exact GenericQuotient.run_observation (obsAlloc P hP) (positionSwapKernel hN) (swapKernel hN)
    (positionSwapKernel_obsAlloc_square hN P hP) t μ

/-- **All-allocation TV bound for the swap kernel (G8)**: running the allocation-level
swap kernel `t` times from an arbitrary initial allocation law converges to the
uniform allocation law, at the same rate as the deck-level position-swap kernel
from an arbitrary deck law (`positionSwapKernel_tv_run_uniform_le_min`).

Exact simulation: lift `μ` to the deck space via the fiber-uniform lift
(`fiberLaw obs surj`). The lift observates exactly `μ`
(`FiniteKernel.apply_comp` + `fiberLaw_recovers` + `apply_id_left`), so the
`t`-fold deck-level run pushed through the observation is exactly the
`t`-fold allocation-level run (`positionSwapKernel_obsAlloc_run_eq`). The uniform
target pushes through the observation to `uniformAlloc`
(`uniformDeck_pushforward_eq_uniformAlloc_isPartition`), and
`Dist.tv_map_contraction` then bounds the target TV by the deck-level bound. -/
theorem swapKernel_tv_run_le_min_ofAlloc (hN : 0 < N)
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P) (t : Nat)
    (μ : Dist (Allocation N p (fun i => (P i).card))) :
    Dist.tv (FiniteKernel.run (swapKernel hN) t μ)
      (uniformAlloc (sum_card_isPartition P hP)) ≤
      min 1 (((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t) := by
  classical
  let ν : Dist (Deck N) := FiniteKernel.apply μ (FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP))
  have hν : ν.map (obsAlloc P hP) = μ := by
    have h := FiniteKernel.apply_comp μ (FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP))
      (FiniteKernel.deterministic (obsAlloc P hP))
    rw [FiberDisintegration.fiberLaw_recovers (obsAlloc P hP) (obsAlloc_surj P hP)] at h
    rw [FiniteKernel.apply_id_left] at h
    rw [GSR.apply_deterministic] at h
    exact h
  have hrun : (FiniteKernel.run (positionSwapKernel hN) t ν).map (obsAlloc P hP) =
      FiniteKernel.run (swapKernel hN) t μ := by
    rw [positionSwapKernel_obsAlloc_run_eq hN P hP t ν, hν]
  have huniform : (GSR.uniformDist (Deck N)).map (obsAlloc P hP) =
      uniformAlloc (sum_card_isPartition P hP) :=
    uniformDeck_pushforward_eq_uniformAlloc_isPartition P hP
  calc Dist.tv (FiniteKernel.run (swapKernel hN) t μ) (uniformAlloc (sum_card_isPartition P hP))
      = Dist.tv ((FiniteKernel.run (positionSwapKernel hN) t ν).map (obsAlloc P hP))
          ((GSR.uniformDist (Deck N)).map (obsAlloc P hP)) := by
        rw [hrun, huniform]
    _ ≤ Dist.tv (FiniteKernel.run (positionSwapKernel hN) t ν) (GSR.uniformDist (Deck N)) :=
        Dist.tv_map_contraction _ _ _
    _ ≤ min 1 (((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t) :=
        positionSwapKernel_tv_run_uniform_le_min hN t ν

end FiniteDeck
end Shufflemath
