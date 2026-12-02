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


/-! ## Transport between allocation types with equal capacities

The positional bound above is stated for a positional block partition `P`.  This
section lifts it to an arbitrary capacity vector `n` — realized as the block
partition `blockCap N p n` — by transporting both laws along the
owner-preserving equivalence between `Allocation N p n` and the block-partition
family.  The underlying owner function of an allocation is unchanged by the
transport, so the swap kernels, runs, and total variations all intertwine, and the
positional bound applies to every initial law on an arbitrary allocation carrier.

* `allocationEquiv` — the explicit owner-preserving equivalence.
* `castDist` / `castDist_mass` / `castDist_tv` — transport of a law (mass and
  total variation).
* `castKernel` / `apply_castKernel` / `run_castKernel` — transport of the kernel
  and the all-`t` run.
* `castKernel_swapKernel` — the transported swap kernel equals the swap kernel
  on block-partition capacities (the owner function is unchanged).
* `uniformAlloc_castDist` — the transported uniform law is the uniform law on
  block-partition capacities.
* `swapKernel_tv_run_le_min_ofAlloc_general` — the inherited finite-`N` bound
  for **every** initial allocation law at **arbitrary** capacities. -/

section Transport

variable {N : Nat} {p : Nat} {n : Fin p → Nat} (hsum : (∑ i, n i) = N)

/-- The explicit owner-preserving equivalence between the allocation carrier at
`n` and at the block-partition card family. -/
noncomputable def allocationEquiv :
    Allocation N p n ≃ Allocation N p (fun i => (blockCap N p n i).card) where
  toFun := fun x => ⟨fun x' => x.val x', fun i => by
    show (Finset.univ.filter (fun x' => x.val x' = i)).card = (blockCap N p n i).card
    rw [blockCap_card N p n hsum i]
    show (Finset.univ.filter (fun x' => x.val x' = i)).card = n i
    exact x.property i⟩
  invFun := fun y => ⟨fun x' => y.val x', fun i => by
    show (Finset.univ.filter (fun x' => y.val x' = i)).card = n i
    rw [← blockCap_card N p n hsum i]
    exact y.property i⟩
  left_inv := by intro x; exact rfl
  right_inv := by intro y; exact rfl

/-- The transport of a law along the allocation equivalence. -/
noncomputable def castDist (μ : Dist (Allocation N p n)) :
    Dist (Allocation N p (fun i => (blockCap N p n i).card)) :=
  μ.map (allocationEquiv hsum)

/-- The transport of a kernel along the allocation equivalence. -/
noncomputable def castKernel (K : FiniteKernel (Allocation N p n) (Allocation N p n)) :
    FiniteKernel (Allocation N p (fun i => (blockCap N p n i).card)) (Allocation N p (fun i => (blockCap N p n i).card)) :=
  fun y => castDist hsum (K ((allocationEquiv hsum).symm y))

theorem castDist_mass (μ : Dist (Allocation N p n))
    (y : Allocation N p (fun i => (blockCap N p n i).card)) :
    Dist.mass (castDist hsum μ) y = Dist.mass μ ((allocationEquiv hsum).symm y) := by
  classical
  have h1 : Dist.mass (castDist hsum μ) y =
      (Finset.univ : Finset (Allocation N p n)).sum (fun x => if (allocationEquiv hsum) x = y then Dist.mass μ x else 0) :=
    Dist.map_mass_eq_univ_fiber μ (allocationEquiv hsum) y
  rw [h1]
  have hinj : Function.Injective (allocationEquiv hsum) := Equiv.injective _
  have h2 : ∀ x : Allocation N p n, (if (allocationEquiv hsum) x = y then (μ.mass x) else 0) =
      (if x = (allocationEquiv hsum).symm y then (μ.mass x) else 0) := by
    intro x
    by_cases hx : x = (allocationEquiv hsum).symm y
    · subst hx
      have hsymm : (allocationEquiv hsum) ((allocationEquiv hsum).symm y) = y := Equiv.apply_symm_apply _ _
      simp [hsymm]
    · have hne : ¬((allocationEquiv hsum) x = y) := by
        intro heq
        exact hx (hinj (heq.trans (Equiv.apply_symm_apply _ _).symm))
      rw [ite_eq_right hne, ite_eq_right hx]
  calc (Finset.univ : Finset (Allocation N p n)).sum (fun x => if (allocationEquiv hsum) x = y then (μ.mass x) else 0)
      = (Finset.univ : Finset (Allocation N p n)).sum (fun x => if x = (allocationEquiv hsum).symm y then (μ.mass x) else 0) :=
        Finset.sum_congr rfl (fun x _ => h2 x)
    _ = μ.mass ((allocationEquiv hsum).symm y) := by
        rw [Finset.sum_ite_eq']
        simp

theorem castDist_tv (μ ν : Dist (Allocation N p n)) :
    Dist.tv (castDist hsum μ) (castDist hsum ν) = Dist.tv μ ν :=
  Dist.tv_map_eq_injective μ ν (allocationEquiv hsum) (Equiv.injective _)

theorem apply_castKernel (K : FiniteKernel (Allocation N p n) (Allocation N p n)) (μ : Dist (Allocation N p n)) :
    FiniteKernel.apply (castDist hsum μ) (castKernel hsum K) = castDist hsum (FiniteKernel.apply μ K) := by
  classical
  ext z
  show (FiniteKernel.apply (castDist hsum μ) (castKernel hsum K)).mass z =
    (castDist hsum (FiniteKernel.apply μ K)).mass z
  have hL : Dist.mass (FiniteKernel.apply (castDist hsum μ) (castKernel hsum K)) z =
      (Finset.univ : Finset (Allocation N p (fun i => (blockCap N p n i).card))).sum (fun j =>
        Dist.mass (castDist hsum μ) j * Dist.mass (castKernel hsum K j) z) :=
    FiniteKernel.apply_mass _ _ _
  have hConj : ∀ j : Allocation N p (fun i => (blockCap N p n i).card),
      Dist.mass (castKernel hsum K j) z = Dist.mass (K ((allocationEquiv hsum).symm j)) ((allocationEquiv hsum).symm z) := by
    intro j
    unfold castKernel
    rw [castDist_mass]
  rw [hL]
  rw [Finset.sum_congr rfl (fun j _ => by rw [castDist_mass, hConj j])]
  rw [Fintype.sum_bijective ((allocationEquiv hsum).symm) (Equiv.bijective _)
      (fun j => μ.mass ((allocationEquiv hsum).symm j) * (K ((allocationEquiv hsum).symm j)).mass ((allocationEquiv hsum).symm z))
      (fun x => μ.mass x * (K x).mass ((allocationEquiv hsum).symm z))
      (by intro j; rfl)]
  rw [castDist_mass]
  rw [FiniteKernel.apply_mass]

theorem run_castKernel (K : FiniteKernel (Allocation N p n) (Allocation N p n)) (t : Nat) (μ : Dist (Allocation N p n)) :
    FiniteKernel.run (castKernel hsum K) t (castDist hsum μ) = castDist hsum (FiniteKernel.run K t μ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [FiniteKernel.run_succ_add]
    rw [FiniteKernel.run_succ_add]
    rw [ih, apply_castKernel]

theorem castKernel_swapKernel (hN : 0 < N) :
    castKernel hsum (swapKernel hN) = swapKernel hN := by
  classical
  haveI : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
  funext y
  show castDist hsum (swapKernel hN ((allocationEquiv hsum).symm y)) = swapKernel hN y
  unfold castDist swapKernel
  show ((GSR.uniformDist (Fin N × Fin N)).map (fun ab => swapPiles ((allocationEquiv hsum).symm y) ab.1 ab.2)).map (allocationEquiv hsum) =
    (GSR.uniformDist (Fin N × Fin N)).map (fun ab => swapPiles y ab.1 ab.2)
  rw [Convexity.StdSimplex.map_map]
  apply congrArg ((GSR.uniformDist (Fin N × Fin N)).map)
  funext ab
  apply Subtype.ext
  funext x
  rfl

theorem uniformAlloc_castDist :
    castDist hsum (uniformAlloc hsum) = uniformAlloc (sum_card_isPartition (blockCap N p n) (blockIsPartition N p n hsum)) := by
  classical
  have hI1 : Nonempty (Allocation N p n) := nonemptyOfSumCapacities N p n hsum
  have hI2 : Nonempty (Allocation N p (fun i => (blockCap N p n i).card)) :=
    nonemptyOfSumCapacities N p (fun i => (blockCap N p n i).card) (sum_card_isPartition (blockCap N p n) (blockIsPartition N p n hsum))
  letI : Nonempty (Allocation N p n) := hI1
  letI : Nonempty (Allocation N p (fun i => (blockCap N p n i).card)) := hI2
  have hh : castDist hsum (uniformAlloc hsum) = (GSR.uniformDist (Allocation N p n)).map (allocationEquiv hsum) := rfl
  rw [hh, GSR.map_bijective_uniformDist]
  rfl

theorem swapKernel_tv_run_le_min_ofAlloc_general (hN : 0 < N) (p : Nat) (n : Fin p → Nat)
    (hsum : (∑ i, n i) = N) (t : Nat) (μ : Dist (Allocation N p n)) :
    Dist.tv (FiniteKernel.run (swapKernel hN) t μ) (uniformAlloc hsum) ≤
      min 1 (((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t) := by
  classical
  let P := blockCap N p n
  have hP := blockIsPartition N p n hsum
  have hbound := swapKernel_tv_run_le_min_ofAlloc hN P hP t (castDist hsum μ)
  have hcast : FiniteKernel.run (castKernel hsum (swapKernel hN)) t (castDist hsum μ) =
      castDist hsum (FiniteKernel.run (swapKernel hN) t μ) := run_castKernel hsum (swapKernel hN) t μ
  have htgt : castDist hsum (uniformAlloc hsum) = uniformAlloc (sum_card_isPartition P hP) := uniformAlloc_castDist hsum
  have hker : castKernel hsum (swapKernel hN) = swapKernel hN := castKernel_swapKernel hsum hN
  rw [hker] at hcast
  rw [← castDist_tv hsum (FiniteKernel.run (swapKernel hN) t μ) (uniformAlloc hsum)]
  rw [← hcast]
  rw [htgt]
  exact hbound

end Transport

/-! ## Fiber-uniform lift over the histogram observation, with the inherited bound

The transport above re-derives every histogram-chain statement, so the raw
histSwap chain inherits the same finite-`N` bound.  The macro-carrier Fintype and
DecidableEq instances for the histogram observation are assumed (they exist via
`Fintype.ofSurjective (histObserve ...) (observe_surjective ...)` and the derived
subtype instances) — the theorems below are stated with these instances as
explicit hypotheses, matching the existing `histStationary_uniform_fiber_lift`
pattern. -/

theorem histSwap_tv_run_le_min_ofHistLaw {N p c : Nat} {n : Fin p → Nat} (hN : 0 < N)
    (hsum : (∑ i, n i) = N) (color : Fin N → Fin c)
    [FI : Fintype (@GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color))]
    [DEQ : DecidableEq (@GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color))]
    [NE : Nonempty (Allocation N p n)]
    (t : Nat) (μ_h : Dist (@GenericQuotient.ReachObs (Allocation N p n) (Fin p × Fin c → Int) (signedHist color))) :
    Dist.tv (FiniteKernel.run (histSwapKernel N p c n hN color) t μ_h) (histStationary N p c n hsum color) ≤
      min 1 (((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t) := by
  classical
  let ν : Dist (Allocation N p n) := FiniteKernel.apply μ_h
    (FiberDisintegration.fiberLaw (histObserve N p c n color) (GenericQuotient.observe_surjective (signedHist color)))
  have hν : ν.map (histObserve N p c n color) = μ_h := by
    have h := FiniteKernel.apply_comp μ_h
      (FiberDisintegration.fiberLaw (histObserve N p c n color) (GenericQuotient.observe_surjective (signedHist color)))
      (FiniteKernel.deterministic (histObserve N p c n color))
    rw [FiberDisintegration.fiberLaw_recovers (histObserve N p c n color) (GenericQuotient.observe_surjective (signedHist color))] at h
    rw [FiniteKernel.apply_id_left] at h
    rw [GSR.apply_deterministic] at h
    exact h
  have hrun : (FiniteKernel.run (swapKernel_kernel N p n hN) t ν).map (histObserve N p c n color) =
      FiniteKernel.run (histSwapKernel N p c n hN color) t μ_h := by
    rw [histObserve_run hN color t ν, hν]
  have hbound := swapKernel_tv_run_le_min_ofAlloc_general hN p n hsum t ν
  calc Dist.tv (FiniteKernel.run (histSwapKernel N p c n hN color) t μ_h) (histStationary N p c n hsum color)
      = Dist.tv ((FiniteKernel.run (swapKernel_kernel N p n hN) t ν).map (histObserve N p c n color))
          ((uniformAlloc hsum).map (histObserve N p c n color)) := by
        rw [hrun]
        rfl
    _ ≤ Dist.tv (FiniteKernel.run (swapKernel_kernel N p n hN) t ν) (uniformAlloc hsum) :=
        Dist.tv_map_contraction _ _ _
    _ ≤ min 1 (((N - 1 : Nat) : Rat) * (1 - 4 / (N : Rat) ^ 2) ^ t) := hbound

end FiniteDeck
end Shufflemath
