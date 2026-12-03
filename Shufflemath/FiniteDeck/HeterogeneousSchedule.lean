module

public import Shufflemath.FiniteDeck.PhysicalFixedPair
public import Shufflemath.FiniteDeck.PhysicalProtocol
public import Shufflemath.FiniteDeck.PositionSwapCommute
public import Shufflemath.FiniteDeck.PileTelescope
public import Shufflemath.Perturbation
public import Shufflemath.Markov

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

open Classical

/-!
# Heterogeneous mixed-schedule composition (guide §3.3)

A small structure for a heterogeneous physical step on the block-partition
layout: the deck-level kernel, the ideal comparison kernel, the allocation-level
shadow kernel, the declared cost, the per-step budget, and the one-step commuting
square.  Three concrete steps are provided —

* `HeteroStep.fixedPair` — the literal position-level fixed-pair exchange
  (no collision budget; ideal = actual),
* `HeteroStep.localRiffle` — one physical binary riffle on pile `i` (ideal =
  `pileIdealKernel`, budget `choose(n i, 2) / a`),
* `HeteroStep.positionSwap` — one random position transposition (no budget).

From the one-step square, a list induction gives the composed square
(`obsAlloc_compList`) and the observed-run identity (`observedRun_eq`), plus a
telescope bound over the list (`heteroRun_tv_le`).

No `decide`/`native_decide` anywhere.
-/

variable {N p : Nat} (n : Fin p → Nat) (hsum : (∑ k, n k) = N)

/-- A heterogeneous physical step on the block-partition layout. -/
structure HeteroStep (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N) where
  /-- The physical deck-level kernel. -/
  deckKernel : FiniteKernel (Deck N) (Deck N)
  /-- The comparison kernel the deck kernel is bounded against. -/
  idealKernel : FiniteKernel (Deck N) (Deck N)
  /-- The allocation-level shadow kernel. -/
  allocKernel : FiniteKernel (Allocation N p (fun i => (blockCap N p n i).card))
    (Allocation N p (fun i => (blockCap N p n i).card))
  /-- The declared cost of the step. -/
  cost : Rat
  /-- The per-step TV budget against the ideal kernel. -/
  budget : Rat
  /-- The budget is a valid row bound. -/
  budget_spec : ∀ d, Dist.tv (deckKernel d) (idealKernel d) ≤ budget
  /-- The one-step commuting square: deck-level kernel followed by the deterministic
  allocation observation equals the deterministic observation followed by the
  allocation-level kernel. -/
  square : FiniteKernel.comp deckKernel
      (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))) =
    FiniteKernel.comp (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
      allocKernel

/-- The literal fixed-pair exchange on the block-partition layout. -/
noncomputable def HeteroStep.fixedPair {N p : Nat} {n : Fin p → Nat} (hsum : (∑ k, n k) = N)
    (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (hki : k ≤ (blockCap N p n i).card) (hkj : k ≤ (blockCap N p n j).card)
    (cost : Rat) : HeteroStep N p n hsum where
  deckKernel := physicalFixedPairKernel (blockCap N p n) (blockIsPartition N p n hsum)
    i j k hij hki hkj
  idealKernel := physicalFixedPairKernel (blockCap N p n) (blockIsPartition N p n hsum)
    i j k hij hki hkj
  allocKernel := fun A => fixedPairKernel A i j k hij hki hkj
  cost := cost
  budget := 0
  budget_spec := fun _ => by rw [Dist.tv_self]
  square := physicalFixedPairKernel_obsAlloc_square (blockCap N p n)
    (blockIsPartition N p n hsum) i j k hij hki hkj

/-- The kernel-level observation identity for the local-riffle square. -/
theorem physicalPileKernel_obsAlloc_square (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (i : Fin p) (a : Nat) (ha : 0 < a) :
    FiniteKernel.comp (physicalPileKernel N p n hsum i a ha)
      (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))) =
    FiniteKernel.comp (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
      (FiniteKernel.identity) := by
  funext d
  change FiniteKernel.apply (physicalPileKernel N p n hsum i a ha d)
      (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))) =
    FiniteKernel.apply (Dist.pointMass (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d))
      (FiniteKernel.identity)
  rw [GSR.apply_deterministic, FiniteKernel.apply_pointMass]
  have hkernel : physicalPileKernel N p n hsum i a ha d =
      (physicalPileNoise N p n hsum i a ha).map (fun p => Equiv.trans p d) := rfl
  have hnoise : physicalPileNoise N p n hsum i a ha =
      (localPull (n i) a ha).map (fun q => embedOneDeck N p n hsum i q) := rfl
  rw [hkernel, hnoise]
  simp only [Convexity.StdSimplex.map_map]
  have hfn : (fun q : Equiv.Perm (Fin (n i)) =>
      obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)
        (Equiv.trans (embedOneDeck N p n hsum i q) d)) =
    (fun _ => obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d) := by
    funext q
    exact embedOneDeck_preservesAllocation N p n hsum i q d
  rw [hfn]
  rw [Convexity.StdSimplex.map_const]
  rfl

/-- One physical binary riffle on pile `i`. -/
noncomputable def HeteroStep.localRiffle {N p : Nat} {n : Fin p → Nat} (hsum : (∑ k, n k) = N)
    (i : Fin p) (a : Nat) (ha : 0 < a) (cost : Rat) : HeteroStep N p n hsum where
  deckKernel := physicalPileKernel N p n hsum i a ha
  idealKernel := pileIdealKernel N p n hsum i
  allocKernel := FiniteKernel.identity
  cost := cost
  budget := ((n i).choose 2 : Rat) / a
  budget_spec := fun d => physicalPileKernel_tv_le N p n hsum i a ha d
  square := physicalPileKernel_obsAlloc_square N p n hsum i a ha

/-- One random position transposition (no collision budget). -/
noncomputable def HeteroStep.positionSwap {N p : Nat} {n : Fin p → Nat} (hsum : (∑ k, n k) = N)
    (hN : 0 < N) (cost : Rat) : HeteroStep N p n hsum where
  deckKernel := positionSwapKernel hN
  idealKernel := positionSwapKernel hN
  allocKernel := swapKernel hN
  cost := cost
  budget := 0
  budget_spec := fun _ => by rw [Dist.tv_self]
  square := positionSwapKernel_obsAlloc_square hN (blockCap N p n)
    (blockIsPartition N p n hsum)

variable {N p : Nat} {n : Fin p → Nat} (hsum : (∑ k, n k) = N)

/-- The composed one-step square: the whole list of deck kernels followed by the
deterministic observation equals the deterministic observation followed by the
whole list of allocation kernels. -/
theorem obsAlloc_compList (xs : List (HeteroStep N p n hsum)) :
    FiniteKernel.comp (compList (xs.map HeteroStep.deckKernel))
        (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))) =
    FiniteKernel.comp (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
        (compList (xs.map HeteroStep.allocKernel)) := by
  induction xs with
  | nil =>
    simp [compList_nil, FiniteKernel.comp_id_left, FiniteKernel.comp_id_right]
  | cons s rest ih =>
    rw [List.map_cons, compList_cons]
    calc FiniteKernel.comp
          (FiniteKernel.comp s.deckKernel (compList (rest.map HeteroStep.deckKernel)))
          (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
        = FiniteKernel.comp s.deckKernel
            (FiniteKernel.comp (compList (rest.map HeteroStep.deckKernel))
              (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))) :=
          FiniteKernel.comp_assoc _ _ _
      _ = FiniteKernel.comp s.deckKernel
            (FiniteKernel.comp (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
              (compList (rest.map HeteroStep.allocKernel))) := by rw [ih]
      _ = FiniteKernel.comp
            (FiniteKernel.comp s.deckKernel (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))))
            (compList (rest.map HeteroStep.allocKernel)) :=
          (FiniteKernel.comp_assoc _ _ _).symm
      _ = FiniteKernel.comp
            (FiniteKernel.comp (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))) s.allocKernel)
            (compList (rest.map HeteroStep.allocKernel)) := by rw [s.square]
      _ = FiniteKernel.comp
            (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
            (FiniteKernel.comp s.allocKernel (compList (rest.map HeteroStep.allocKernel))) :=
          FiniteKernel.comp_assoc _ _ _

/-- The observed-run identity: running the heterogeneous list and observing the
allocation is the same as observing first and running the allocation-level list. -/
theorem observedRun_eq (μ : Dist (Deck N)) (xs : List (HeteroStep N p n hsum)) :
    (FiniteKernel.apply μ (compList (xs.map HeteroStep.deckKernel))).map
        (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)) =
    FiniteKernel.apply (μ.map (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
        (compList (xs.map HeteroStep.allocKernel)) := by
  calc (FiniteKernel.apply μ (compList (xs.map HeteroStep.deckKernel))).map
          (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))
      = FiniteKernel.apply μ (FiniteKernel.comp
          (compList (xs.map HeteroStep.deckKernel))
          (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))) := by
        rw [(FiniteKernel.apply_comp μ _ _).symm, GSR.apply_deterministic]
    _ = FiniteKernel.apply μ (FiniteKernel.comp
          (FiniteKernel.deterministic (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
          (compList (xs.map HeteroStep.allocKernel))) := by
        rw [obsAlloc_compList hsum xs]
    _ = FiniteKernel.apply (μ.map (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)))
        (compList (xs.map HeteroStep.allocKernel)) := by
        rw [(FiniteKernel.apply_comp μ _ _).symm, GSR.apply_deterministic]

/-- The telescope bound over a heterogeneous list: running the actual kernels is
within the sum of the per-step budgets of running the ideal comparison kernels. -/
theorem heteroRun_tv_le (μ : Dist (Deck N)) (xs : List (HeteroStep N p n hsum)) :
    Dist.tv (FiniteKernel.apply μ (compList (xs.map HeteroStep.deckKernel)))
        (FiniteKernel.apply μ (compList (xs.map HeteroStep.idealKernel))) ≤
    (xs.map HeteroStep.budget).sum := by
  induction xs generalizing μ with
  | nil =>
    simp [compList_nil, FiniteKernel.apply_id_left, Dist.tv_self]
  | cons s rest ih =>
    have hF : FiniteKernel.apply μ (compList ((s :: rest).map HeteroStep.deckKernel)) =
        FiniteKernel.apply (FiniteKernel.apply μ s.deckKernel) (compList (rest.map HeteroStep.deckKernel)) := by
      show FiniteKernel.apply μ (FiniteKernel.comp s.deckKernel (compList (rest.map HeteroStep.deckKernel))) = _
      rw [(FiniteKernel.apply_comp μ s.deckKernel _).symm]
    have hI : FiniteKernel.apply μ (compList ((s :: rest).map HeteroStep.idealKernel)) =
        FiniteKernel.apply (FiniteKernel.apply μ s.idealKernel) (compList (rest.map HeteroStep.idealKernel)) := by
      show FiniteKernel.apply μ (FiniteKernel.comp s.idealKernel (compList (rest.map HeteroStep.idealKernel))) = _
      rw [(FiniteKernel.apply_comp μ s.idealKernel _).symm]
    rw [hF, hI]
    have h_tri := Dist.tv_triangle
      (FiniteKernel.apply (FiniteKernel.apply μ s.deckKernel) (compList (rest.map HeteroStep.deckKernel)))
      (FiniteKernel.apply (FiniteKernel.apply μ s.idealKernel) (compList (rest.map HeteroStep.deckKernel)))
      (FiniteKernel.apply (FiniteKernel.apply μ s.idealKernel) (compList (rest.map HeteroStep.idealKernel)))
    have h_contract : Dist.tv
        (FiniteKernel.apply (FiniteKernel.apply μ s.deckKernel) (compList (rest.map HeteroStep.deckKernel)))
        (FiniteKernel.apply (FiniteKernel.apply μ s.idealKernel) (compList (rest.map HeteroStep.deckKernel)))
        ≤ Dist.tv (FiniteKernel.apply μ s.deckKernel) (FiniteKernel.apply μ s.idealKernel) := by
      have hcon := Dobrushin.dobrushin_contraction (compList (rest.map HeteroStep.deckKernel))
        (FiniteKernel.apply μ s.deckKernel) (FiniteKernel.apply μ s.idealKernel)
      have hle : Dobrushin.dobrushinCoeff (compList (rest.map HeteroStep.deckKernel)) ≤ 1 :=
        Dobrushin.dobrushinCoeff_le_one _
      have hnn : 0 ≤ Dist.tv (FiniteKernel.apply μ s.deckKernel) (FiniteKernel.apply μ s.idealKernel) :=
        Dist.tv_nonneg _ _
      calc Dist.tv
            (FiniteKernel.apply (FiniteKernel.apply μ s.deckKernel)
              (compList (rest.map HeteroStep.deckKernel)))
            (FiniteKernel.apply (FiniteKernel.apply μ s.idealKernel)
              (compList (rest.map HeteroStep.deckKernel)))
          ≤ Dobrushin.dobrushinCoeff (compList (rest.map HeteroStep.deckKernel)) *
              Dist.tv (FiniteKernel.apply μ s.deckKernel) (FiniteKernel.apply μ s.idealKernel) := hcon
        _ ≤ 1 * Dist.tv (FiniteKernel.apply μ s.deckKernel) (FiniteKernel.apply μ s.idealKernel) :=
          mul_le_mul_of_nonneg_right hle hnn
        _ = Dist.tv (FiniteKernel.apply μ s.deckKernel) (FiniteKernel.apply μ s.idealKernel) := by ring
    have h_row : Dist.tv (FiniteKernel.apply μ s.deckKernel) (FiniteKernel.apply μ s.idealKernel) ≤ s.budget :=
      apply_tv_of_row_bound s.deckKernel s.idealKernel μ s.budget s.budget_spec
    have h_bound := ih (FiniteKernel.apply μ s.idealKernel)
    calc Dist.tv
          (FiniteKernel.apply (FiniteKernel.apply μ s.deckKernel) (compList (rest.map HeteroStep.deckKernel)))
          (FiniteKernel.apply (FiniteKernel.apply μ s.idealKernel) (compList (rest.map HeteroStep.idealKernel)))
        ≤ Dist.tv
            (FiniteKernel.apply (FiniteKernel.apply μ s.deckKernel) (compList (rest.map HeteroStep.deckKernel)))
            (FiniteKernel.apply (FiniteKernel.apply μ s.idealKernel) (compList (rest.map HeteroStep.deckKernel)))
          + Dist.tv
            (FiniteKernel.apply (FiniteKernel.apply μ s.idealKernel) (compList (rest.map HeteroStep.deckKernel)))
            (FiniteKernel.apply (FiniteKernel.apply μ s.idealKernel) (compList (rest.map HeteroStep.idealKernel))) :=
          h_tri
      _ ≤ s.budget + (rest.map HeteroStep.budget).sum := by
          apply add_le_add (le_trans h_contract h_row) h_bound
      _ ≤ ((s :: rest).map HeteroStep.budget).sum := by simp

/-- The declared total cost of a heterogeneous step list. -/
def HeteroStep.totalCost (xs : List (HeteroStep N p n hsum)) : Rat :=
  (xs.map HeteroStep.cost).sum

/-- **Generic terminal certificate (triangle split)** for a heterogeneous step list:

the actual run is within the sum of the per-step budgets of the ideal comparison
run, and the ideal comparison run is bounded against the uniform deck law — for a
pure local-riffle chain this is the §2.3 form
(`telescope + marginal TV`) via `pileIdealProtocol_eq_reset` and
`apply_sourceIdealResetKernel_tv_eq_marginal_tv` (see `TerminalCertificate`). -/
theorem heteroRun_tv_le_uniform_add_ideal (μ : Dist (Deck N)) (xs : List (HeteroStep N p n hsum)) :
    Dist.tv (FiniteKernel.apply μ (compList (xs.map HeteroStep.deckKernel)))
        (GSR.uniformDist (Deck N)) ≤
      (xs.map HeteroStep.budget).sum +
        Dist.tv (FiniteKernel.apply μ (compList (xs.map HeteroStep.idealKernel)))
          (GSR.uniformDist (Deck N)) := by
  have htri := Dist.tv_triangle
    (FiniteKernel.apply μ (compList (xs.map HeteroStep.deckKernel)))
    (FiniteKernel.apply μ (compList (xs.map HeteroStep.idealKernel)))
    (GSR.uniformDist (Deck N))
  have htele := heteroRun_tv_le hsum μ xs
  show Dist.tv (FiniteKernel.apply μ (compList (xs.map HeteroStep.deckKernel)))
    (GSR.uniformDist (Deck N)) ≤
      (xs.map HeteroStep.budget).sum +
        Dist.tv (FiniteKernel.apply μ (compList (xs.map HeteroStep.idealKernel)))
          (GSR.uniformDist (Deck N))
  linarith [htri, htele]

end FiniteDeck
end Shufflemath
