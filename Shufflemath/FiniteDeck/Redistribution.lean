module

public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.BlockPartition
public import Shufflemath.FiniteDeck.HistogramCounts
public import Shufflemath.FiberDisintegration
public import Shufflemath.KernelReset
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Redistribution: the source/destination cell-owner equivalence

This module lands the D.2 pre-reset-count arc
(`docs/planning/proof-strategies/2026-11-28-D-redistribution-by-cell-fibers.md`):

* the pointwise owner-pair equivalence between the two side conditions
  (source allocation equals the fixed start, and the destination allocation
  after the pullback equals the target) and the simultaneous cell-image
  condition (`source_owner`, `dest_owner`, `twoAllocations_iff_cells_owner`,
  `twoAllocations_iff_cell_images`);
* the D.2 cell partitions (`positionCells` / `cardCells` and their
  `IsPartition` proofs, via the source-position × destination-card cell
  indexing);
* the nested-subtype packaging: decks satisfying both side conditions are,
  cell-by-cell, the multi-pile fiber over the cell partitions
  (`redistributionFiberEquiv`);
* the pre-reset count: when the cell sizes match, the subtype has exactly
  `∏ z, (|cardCells z|)!` decks (`redistributionFiber_card_eq_cells`); when
  they do not, the subtype is empty (`redistributionFiber_card_eq_zero_of_card_ne`).

Owner equations read the post-cut destination through the pullback `D.trans x`
(the deck obtained by applying the pullback `D` to the deck `x`); the source
side is the unchanged `obsAlloc P x`.  All formulas are at the fully general
level (arbitrary source/destination partitions, deterministic D, any start
deck) so they specialize to the fixed-pair / two-pile references without
new math.

Owner equations read the post-cut destination through the pullback `D.trans x`
(the deck obtained by applying the pullback `D` to the deck `x`); the source
side is the unchanged `obsAlloc P x`.  All formulas are at the fully general
level (arbitrary source/destination partitions, deterministic D, any start
deck) so they specialize to the fixed-pair / two-pile references without
new math.
-/

namespace Shufflemath.FiniteDeck


open Classical

variable {N p q : Nat}

/-- The source owner of a card at old position `z` (the deck `x` maps position
`z` to card `x z`): the pile owning the position of the card. -/
theorem source_owner (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (x : Deck N) (z : Fin N) :
    (obsAlloc P hP x).val (x z) = pileOwner P hP z := by
  change pileOwner P hP (x.symm (x z)) = pileOwner P hP z
  rw [Equiv.symm_apply_apply]

/-- The destination owner of a card at old position `z` under the pullback
`D` (post-cut): the destination pile of the position `D.symm z`. -/
theorem dest_owner (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (D x : Deck N) (z : Fin N) :
    (obsAlloc Q hQ (D.trans x)).val (x z) = pileOwner Q hQ (D.symm z) := by
  change pileOwner Q hQ ((D.trans x).symm (x z)) = _
  have h : (D.trans x).symm (x z) = D.symm z := by
    apply (D.trans x).injective
    rw [Equiv.apply_symm_apply]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [h]

/-- The pointwise owner-pair condition equivalent to both sides of the
redistribution problem holding at once: the source allocation is the fixed
start `d` and the destination allocation after the pullback is `A`. -/
theorem twoAllocations_iff_cells_owner (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D x : Deck N) (A : Allocation N q (fun j => (Q j).card)) :
    (obsAlloc P hP x = obsAlloc P hP d ∧ obsAlloc Q hQ (D.trans x) = A) ↔
      (∀ z : Fin N, ((obsAlloc P hP d).val (x z), A.val (x z)) =
        (pileOwner P hP z, pileOwner Q hQ (D.symm z))) := by
  constructor
  · rintro ⟨h1, h2⟩ z
    apply Prod.ext
    · rw [← h1, source_owner]
    · rw [← h2, dest_owner]
  · intro h
    constructor
    · apply Subtype.ext
      funext y
      have hs := congrArg Prod.fst (h (x.symm y))
      change (obsAlloc P hP d).val (x (x.symm y)) = pileOwner P hP (x.symm y) at hs
      rw [Equiv.apply_symm_apply] at hs
      change pileOwner P hP (x.symm y) = (obsAlloc P hP d).val y
      exact hs.symm
    · apply Subtype.ext
      funext y
      have ht := congrArg Prod.snd (h (x.symm y))
      change A.val (x (x.symm y)) = pileOwner Q hQ (D.symm (x.symm y)) at ht
      rw [Equiv.apply_symm_apply] at ht
      have he := dest_owner Q hQ D x (x.symm y)
      rw [Equiv.apply_symm_apply] at he
      exact he.trans ht.symm

/-- The D.2 key identity: the two-allocation membership condition is exactly
the simultaneous cell-image equality.  The source-position cell with owner
`(pileOwner P v, pileOwner Q (D.symm v))` is mapped by the deck `x` to the
card cell with owner `((obsAlloc P hP d).val, A.val)` — i.e., each cell
of the partition pair C = P × Q-cell is mapped bijectively onto the
corresponding cell of the allocation pair R × A. -/
theorem twoAllocations_iff_cell_images (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D x : Deck N) (A : Allocation N q (fun j => (Q j).card)) :
    (obsAlloc P hP x = obsAlloc P hP d ∧ obsAlloc Q hQ (D.trans x) = A) ↔
      ∀ z : Fin p × Fin q,
        (Finset.univ.filter (fun v => (pileOwner P hP v, pileOwner Q hQ (D.symm v)) = z)).image (fun y => x y) =
          Finset.univ.filter (fun v => ((obsAlloc P hP d).val v, A.val v) = z) := by
  rw [twoAllocations_iff_cells_owner,
    cell_image_iff
      (fun v => (pileOwner P hP v, pileOwner Q hQ (D.symm v)))
      (fun v => ((obsAlloc P hP d).val v, A.val v)) x]



/-!
## D.2: the cell partitions and the nested-subtype packaging
"-/

/-- The source-position cell family `C_ij`, indexed by `Fin p × Fin q`.  A
position `v` lies in cell `(i, j)` iff its source pile is `i` and its
post-pullback destination pile (the pile owning the position `D.symm v`) is
`j`.  Equivalently — by extensionality — `C_ij = P i ∩ (Q j).image D`. -/
noncomputable def positionCells (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (D : Deck N) :
    (Fin p × Fin q) → Finset (Fin N) :=
  fun z => Finset.univ.filter (fun v => (pileOwner P hP v, pileOwner Q hQ (D.symm v)) = z)

/-- The card cell family `E_ij`, indexed by `Fin p × Fin q`: a card `v` lies in
cell `(i, j)` iff its source pile (under the fixed start deck `d`) is `i` and
its target-allocation pile is `j`. -/
noncomputable def cardCells (P : Fin p → Finset (Fin N)) (hP : IsPartition P) (d : Deck N)
    (Q : Fin q → Finset (Fin N)) (A : Allocation N q (fun j => (Q j).card)) :
    (Fin p × Fin q) → Finset (Fin N) :=
  fun z => Finset.univ.filter (fun v => ((obsAlloc P hP d).val v, A.val v) = z)

/-- The position cells form a genuine partition: a position lies in exactly the
cell of its own `(source pile, destination pile)` pair. -/
theorem positionCells_isPartition (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (D : Deck N) :
    IsPartition (positionCells P hP Q hQ D) := by
  constructor
  · intro v
    exact ⟨(pileOwner P hP v, pileOwner Q hQ (D.symm v)), by simp [positionCells]⟩
  · intro i j v hv hi
    simp only [positionCells, Finset.mem_filter, Finset.mem_univ, true_and] at hv hi
    exact hv.symm.trans hi

/-- The card cells form a genuine partition. -/
theorem cardCells_isPartition (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (Q : Fin q → Finset (Fin N))
    (A : Allocation N q (fun j => (Q j).card)) :
    IsPartition (cardCells P hP d Q A) := by
  constructor
  · intro v
    exact ⟨((obsAlloc P hP d).val v, A.val v), by simp [cardCells]⟩
  · intro i j v hv hi
    simp only [cardCells, Finset.mem_filter, Finset.mem_univ, true_and] at hv hi
    exact hv.symm.trans hi

/-- The reindexing of a `IsPartition` along an index equivalence is again a
`IsPartition`. -/
theorem reindexedPartition {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (family : I → Finset (Fin N)) (h : IsPartition family) :
    IsPartition (fun j : J => family (e.symm j)) := by
  classical
  constructor
  · intro x
    obtain ⟨i, hx⟩ := h.1 x
    refine ⟨e i, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hx
  · intro i j x hi hj
    have hij : e.symm i = e.symm j := h.2 (e.symm i) (e.symm j) x hi hj
    exact e.symm.injective hij

/-- **The D.2 nested-subtype packaging**: the decks satisfying both
side conditions (source allocation equals the fixed start, and the
destination allocation after the pullback equals the target) are,
cell-by-cell, exactly the multi-pile fiber over the reindexed position/card
cell partitions. -/
noncomputable def redistributionFiberEquiv (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) (A : Allocation N q (fun j => (Q j).card)) :
    {x : Deck N // (obsAlloc P hP x = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans x) = A)}
      ≃ MultiFiber N (Fintype.card (Fin p × Fin q))
          (fun l => positionCells P hP Q hQ D ((Fintype.equivFin (Fin p × Fin q)).symm l))
          (fun l => cardCells P hP d Q A ((Fintype.equivFin (Fin p × Fin q)).symm l)) := by
  classical
  refine {
    toFun := fun ⟨x, hx⟩ => ⟨x, fun l => by
      have hiff := (twoAllocations_iff_cell_images P hP Q hQ d D x A).mp hx
      exact hiff ((Fintype.equivFin (Fin p × Fin q)).symm l)⟩
    invFun := fun ⟨x, hx⟩ => ⟨x, (twoAllocations_iff_cell_images P hP Q hQ d D x A).mpr (fun z => by
      have h := hx ((Fintype.equivFin (Fin p × Fin q)) z)
      dsimp only at h
      rw [Equiv.symm_apply_apply (Fintype.equivFin (Fin p × Fin q)) z] at h
      exact h)⟩
    left_inv := fun ⟨x, hx⟩ => rfl
    right_inv := fun ⟨x, hx⟩ => rfl }

/-- **The pre-reset count (T(A) = t case)**: matching cell sizes give exactly
`∏ z, (|cardCells z|)!` decks in the two-sided fiber. -/
theorem redistributionFiber_card_eq_cells (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) (A : Allocation N q (fun j => (Q j).card))
    (hCard : ∀ z, (positionCells P hP Q hQ D z).card = (cardCells P hP d Q A z).card) :
    Fintype.card {x : Deck N // (obsAlloc P hP x = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans x) = A)} =
      ∏ z : Fin p × Fin q, Nat.factorial ((cardCells P hP d Q A z).card) := by
  classical
  have heq := redistributionFiberEquiv P hP Q hQ d D A
  rw [Fintype.card_congr heq]
  let e := Fintype.equivFin (Fin p × Fin q)
  have hP' : IsPartition (fun l : Fin (Fintype.card (Fin p × Fin q)) =>
      positionCells P hP Q hQ D (e.symm l)) :=
    reindexedPartition e (positionCells P hP Q hQ D) (positionCells_isPartition P hP Q hQ D)
  have hE' : IsPartition (fun l : Fin (Fintype.card (Fin p × Fin q)) =>
      cardCells P hP d Q A (e.symm l)) :=
    reindexedPartition e (cardCells P hP d Q A) (cardCells_isPartition P hP d Q A)
  have hCardEq : ∀ l, (positionCells P hP Q hQ D (e.symm l)).card =
      (cardCells P hP d Q A (e.symm l)).card := fun l => hCard (e.symm l)
  rw [multiPile_card N (Fintype.card (Fin p × Fin q)) _ _ hP' hE' hCardEq]
  have hfinal : (∏ l : Fin (Fintype.card (Fin p × Fin q)),
        Nat.factorial ((cardCells P hP d Q A (e.symm l)).card)) =
      ∏ z : Fin p × Fin q, Nat.factorial ((cardCells P hP d Q A z).card) :=
    Equiv.prod_comp e.symm (fun z => Nat.factorial ((cardCells P hP d Q A z).card))
  exact hfinal

/-- **The pre-reset count (T(A) ≠ t case)**: a cell-size mismatch makes the
two-sided fiber empty — a bijective deck cannot map a cell to one of a
different cardinality. -/
theorem redistributionFiber_card_eq_zero_of_card_ne (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) (A : Allocation N q (fun j => (Q j).card))
    (h : ∃ z, (positionCells P hP Q hQ D z).card ≠ (cardCells P hP d Q A z).card) :
    Fintype.card {x : Deck N // (obsAlloc P hP x = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans x) = A)} = 0 := by
  obtain ⟨z, hz⟩ := h
  have hempty : IsEmpty {x : Deck N // (obsAlloc P hP x = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans x) = A)} := by
    refine ⟨fun x => ?_⟩
    obtain ⟨x, hx⟩ := x
    have hiff := (twoAllocations_iff_cell_images P hP Q hQ d D x A).mp hx
    have himg : (positionCells P hP Q hQ D z).image (fun y => x y) = cardCells P hP d Q A z := hiff z
    have hcard : (positionCells P hP Q hQ D z).card = (cardCells P hP d Q A z).card := by
      have h3 := Finset.card_image_of_injective (positionCells P hP Q hQ D z) x.injective
      rw [himg] at h3
      exact h3.symm
    exact hz hcard
  exact Fintype.card_eq_zero_iff.2 hempty


/-!
## D.2: the pre-reset membership mass
"-/

/-- **The pre-reset membership mass (T(A) = t)**: the total mass of the
two-sided fiber over the fixed-start allocation is `∏ z, (|cardCells z|)! /
∏ i, (|P i|)!` — the destination-allocation-membership fraction of the uniform
source-fiber law, with matching cell sizes. -/
theorem preReset_event_mass_match (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) (A : Allocation N q (fun j => (Q j).card))
    (hCard : ∀ z, (positionCells P hP Q hQ D z).card = (cardCells P hP d Q A z).card) :
    (∑ e : Deck N, (if (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A)
        then Dist.mass (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP) (obsAlloc P hP d)) e else 0)) =
      ((∏ z : Fin p × Fin q, Nat.factorial ((cardCells P hP d Q A z).card) : Nat) : Rat) /
        ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) := by
  classical
  have hatom : ∀ e : Deck N,
      (if (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A)
          then Dist.mass (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP) (obsAlloc P hP d)) e else 0)
        = (if (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A)
           then ((Shufflemath.FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP d)).card : Rat)⁻¹ else 0) := by
    intro e
    by_cases he : (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A)
    · rw [ite_eq_left he, ite_eq_left he, Shufflemath.FiberDisintegration.fiberLaw_mass, ite_eq_left he.1]
    · rw [ite_eq_right he, ite_eq_right he]
  rw [Finset.sum_congr rfl (fun e _ => hatom e)]
  rw [Shufflemath.FiberDisintegration.sum_if_constant (Finset.univ : Finset (Deck N))
      (fun e => (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A))
      (((Shufflemath.FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP d)).card : Rat)⁻¹)]
  have hcardEvent : (Finset.univ.filter
        (fun e => (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A))).card =
      ∏ z : Fin p × Fin q, Nat.factorial ((cardCells P hP d Q A z).card) := by
    rw [← Fintype.card_subtype (fun e => (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A))]
    exact redistributionFiber_card_eq_cells P hP Q hQ d D A hCard
  have hcardX : (Shufflemath.FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP d)).card =
      ∏ i : Fin p, Nat.factorial ((P i).card) := by
    simp only [Shufflemath.FiberDisintegration.fiberSet]
    rw [← Fintype.card_subtype (fun d' => obsAlloc P hP d' = obsAlloc P hP d)]
    exact card_fiber_obsAlloc P hP (obsAlloc P hP d)
  rw [hcardEvent, hcardX]
  rw [div_eq_mul_inv]

/-- **The pre-reset membership mass (T(A) ≠ t)**: a cell-size mismatch makes
the event empty, so the membership mass is zero. -/
theorem preReset_event_mass_mismatch (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) (A : Allocation N q (fun j => (Q j).card))
    (h : ∃ z, (positionCells P hP Q hQ D z).card ≠ (cardCells P hP d Q A z).card) :
    (∑ e : Deck N, (if (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A)
        then Dist.mass (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP) (obsAlloc P hP d)) e else 0)) = 0 := by
  classical
  have hcardEvent := redistributionFiber_card_eq_zero_of_card_ne P hP Q hQ d D A h
  have hatom : ∀ e : Deck N,
      (if (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A)
          then Dist.mass (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP) (obsAlloc P hP d)) e else 0)
        = (if (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A)
           then ((Shufflemath.FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP d)).card : Rat)⁻¹ else 0) := by
    intro e
    by_cases he : (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A)
    · rw [ite_eq_left he, ite_eq_left he, Shufflemath.FiberDisintegration.fiberLaw_mass, ite_eq_left he.1]
    · rw [ite_eq_right he, ite_eq_right he]
  rw [Finset.sum_congr rfl (fun e _ => hatom e)]
  rw [Shufflemath.FiberDisintegration.sum_if_constant]
  have hcardZero : (Finset.univ.filter
        (fun e => (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A))).card = 0 := by
    rw [← Fintype.card_subtype (fun e => (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A))]
    exact hcardEvent
  rw [hcardZero]
  simp



/-!
## D.3: the post-reset law (exact pointwise shell law)

`H_P ; D ; H_Q` from `d`: the pre-cut fiber law (uniform over the source
allocation fiber of the fixed start) pushed through the deterministic pullback
`D` (the post-pullback deck law), followed by the destination fiber law — the
post-reset uniform law over the destination fiber.  Only the destination
allocation `A = obsAlloc Q hQ x` contributes to the mass at a deck `x`, and
`fiberLaw_mass` contributes the factor `1 / (∏ j, (|Q j|)!)`.  The
destination-allocation marginal is the L2b pre-reset count divided by
`∏ i, (|P i|)!`, so the per-deck mass is
`∏ z, (|cardCells z|)! / (∏ i, (|P i|)! × ∏ j, (|Q j|)!)` — the doc's
`∏ ij t_ij! / (∏ i n_i! × ∏ j m_j!)` — in the matching case and zero
otherwise.  All general: arbitrary partitions, deterministic pullback, any
start deck; no `native_decide`, no new axioms.
-/

/-- The pre-cut destination-allocation law: the pushforward of the pre-cut
fiber law (uniform over the source-allocation fiber of `d`) through the
pullback and the destination observation. -/
noncomputable def precutDestAllocLaw (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) :
    Dist (Allocation N q (fun j => (Q j).card)) :=
  (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP)
    (obsAlloc P hP d)).map
    (fun e => obsAlloc Q hQ (D.trans e))

/-- The post-reset law `H_P ; D ; H_Q` — the pre-cut allocation law followed
by the destination fiber law (uniform over the destination fiber). -/
noncomputable def postResetLaw (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) :
    Dist (Deck N) :=
  FiniteKernel.apply
    (precutDestAllocLaw P hP Q hQ d D)
    (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc Q hQ) (obsAlloc_surj Q hQ))

/-- **The marginal mass at a target allocation** (matching cell sizes): the
total mass pushed through the destination observation equals the L2b
pre-reset count `∏ z, (|cardCells z|)!` divided by `∏ i, (|P i|)!`. -/
theorem precutDestAllocLaw_mass (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N)
    (A : Allocation N q (fun j => (Q j).card))
    (hCard : ∀ z, (positionCells P hP Q hQ D z).card = (cardCells P hP d Q A z).card) :
    Dist.mass (precutDestAllocLaw P hP Q hQ d D) A =
      ((∏ z : Fin p × Fin q, Nat.factorial ((cardCells P hP d Q A z).card) : Nat) : Rat) /
        ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) := by
  classical
  unfold precutDestAllocLaw
  rw [Shufflemath.Dist.map_mass_eq_univ_fiber]
  have hatom : ∀ e : Deck N,
      (if obsAlloc Q hQ (D.trans e) = A
          then Dist.mass (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP) (obsAlloc P hP d)) e
        else 0)
        = (if (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A)
           then ((Shufflemath.FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP d)).card : Rat)⁻¹ else 0) := by
    intro e
    rw [Shufflemath.FiberDisintegration.fiberLaw_mass]
    split_ifs with hpq <;> simp_all
  rw [Finset.sum_congr rfl (fun e _ => hatom e)]
  rw [Shufflemath.FiberDisintegration.sum_if_constant (Finset.univ : Finset (Deck N))
      (fun e => (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A))
      (((Shufflemath.FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP d)).card : Rat)⁻¹)]
  have hcardEvent : (Finset.univ.filter
        (fun e => (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A))).card =
      ∏ z : Fin p × Fin q, Nat.factorial ((cardCells P hP d Q A z).card) := by
    rw [← Fintype.card_subtype (fun e => (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A))]
    exact redistributionFiber_card_eq_cells P hP Q hQ d D A hCard
  have hcardX : (Shufflemath.FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP d)).card =
      ∏ i : Fin p, Nat.factorial ((P i).card) := by
    simp only [Shufflemath.FiberDisintegration.fiberSet]
    rw [← Fintype.card_subtype (fun d' => obsAlloc P hP d' = obsAlloc P hP d)]
    exact card_fiber_obsAlloc P hP (obsAlloc P hP d)
  rw [hcardEvent, hcardX]
  rw [div_eq_mul_inv]

/-- **The marginal mass at a target allocation** (mismatch): a cell-size
mismatch makes the two-sided fiber empty, so the marginal mass is zero. -/
theorem precutDestAllocLaw_mass_mismatch (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N)
    (A : Allocation N q (fun j => (Q j).card))
    (h : ∃ z, (positionCells P hP Q hQ D z).card ≠ (cardCells P hP d Q A z).card) :
    Dist.mass (precutDestAllocLaw P hP Q hQ d D) A = 0 := by
  classical
  unfold precutDestAllocLaw
  rw [Shufflemath.Dist.map_mass_eq_univ_fiber]
  have hatom : ∀ e : Deck N,
      (if obsAlloc Q hQ (D.trans e) = A
          then Dist.mass (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP) (obsAlloc P hP d)) e
        else 0)
        = (if (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A)
           then ((Shufflemath.FiberDisintegration.fiberSet (obsAlloc P hP) (obsAlloc P hP d)).card : Rat)⁻¹ else 0) := by
    intro e
    rw [Shufflemath.FiberDisintegration.fiberLaw_mass]
    split_ifs with hpq <;> simp_all
  rw [Finset.sum_congr rfl (fun e _ => hatom e)]
  rw [Shufflemath.FiberDisintegration.sum_if_constant]
  have hcardZero : (Finset.univ.filter
        (fun e => (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A))).card = 0 := by
    rw [← Fintype.card_subtype (fun e => (obsAlloc P hP e = obsAlloc P hP d) ∧ (obsAlloc Q hQ (D.trans e) = A))]
    exact redistributionFiber_card_eq_zero_of_card_ne P hP Q hQ d D A h
  rw [hcardZero]
  simp

/-- **The post-reset composition mass**: the composed law's mass at a deck is
the destination-allocation marginal mass times the destination fiber factor —
only the destination allocation of the output deck contributes. -/
theorem postResetLaw_mass (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N)
    (x : Deck N) :
    Dist.mass (postResetLaw P hP Q hQ d D) x =
      Dist.mass (precutDestAllocLaw P hP Q hQ d D) (obsAlloc Q hQ x) *
        ((Shufflemath.FiberDisintegration.fiberSet (obsAlloc Q hQ) (obsAlloc Q hQ x)).card : Rat)⁻¹ := by
  classical
  unfold postResetLaw
  rw [FiniteKernel.apply_mass]
  rw [Finset.sum_eq_single (obsAlloc Q hQ x)]
  · simp only [Shufflemath.FiberDisintegration.fiberLaw_mass]
    simp
  · intro A' _ hA'
    simp only [Shufflemath.FiberDisintegration.fiberLaw_mass]
    rw [ite_eq_right (fun h => hA' h.symm)]
    simp
  · intro hTA
    exact (hTA (Finset.mem_univ _)).elim

/-- **The post-reset per-deck mass** (matching cells): the mass over the
deterministic redistribution is
`∏ z, (|cardCells z|)! / (∏ i, (|P i|)! × ∏ j, (|Q j|)!)` with `cardCells`
computed at the destination allocation of the output deck. -/
theorem postReset_mass_card (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N)
    (x : Deck N)
    (hCard : ∀ z, (positionCells P hP Q hQ D z).card =
      (cardCells P hP d Q (obsAlloc Q hQ x) z).card) :
    Dist.mass (postResetLaw P hP Q hQ d D) x =
      ((∏ z : Fin p × Fin q, Nat.factorial ((cardCells P hP d Q (obsAlloc Q hQ x) z).card) : Nat) : Rat) /
        ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) /
        ((∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) : Rat) := by
  classical
  rw [postResetLaw_mass]
  rw [precutDestAllocLaw_mass P hP Q hQ d D _ hCard]
  have hcardQ : (Shufflemath.FiberDisintegration.fiberSet (obsAlloc Q hQ) (obsAlloc Q hQ x)).card =
      ∏ j : Fin q, Nat.factorial ((Q j).card) := by
    simp only [Shufflemath.FiberDisintegration.fiberSet]
    rw [← Fintype.card_subtype (fun e => obsAlloc Q hQ e = obsAlloc Q hQ x)]
    exact card_fiber_obsAlloc Q hQ (obsAlloc Q hQ x)
  rw [hcardQ]
  rw [div_eq_mul_inv, div_eq_mul_inv]


/-- **The post-reset per-deck mass (mismatch)**: a cell-size mismatch makes
the destination allocation unreachable, so the composed law assigns zero
mass to the deck. -/
theorem postReset_mass_zero_of_card_ne (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N)
    (x : Deck N)
    (h : ∃ z, (positionCells P hP Q hQ D z).card ≠ (cardCells P hP d Q (obsAlloc Q hQ x) z).card) :
    Dist.mass (postResetLaw P hP Q hQ d D) x = 0 := by
  classical
  rw [postResetLaw_mass]
  rw [precutDestAllocLaw_mass_mismatch P hP Q hQ d D _ h]
  simp





/-- **The membership TV = full ideal TV identity (D.5)**: with the final
destination reset, the TV of the composed ideal schedule
`H_P ; D ; H_Q` to the uniform deck equals the TV of its
destination-allocation projection — the pre-cut membership law — to the
marginal of the uniform deck.  This is the fixed-`k` repeated-cut kernel
identity (write `postResetLaw` for the "with final reset" protocol):
membership TV equals full ideal TV for deterministic cuts with a final reset.
Proved once for arbitrary partitions via fiber-uniform-lift invariance. -/
theorem postResetLaw_tv_eq_precutDestAllocLaw_tv (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    Dist.tv (postResetLaw P hP Q hQ d D) (GSR.uniformDist (Deck N)) =
      Dist.tv (precutDestAllocLaw P hP Q hQ d D)
        (Shufflemath.FiberDisintegration.marginalLaw (obsAlloc Q hQ)) :=
  Shufflemath.FiberDisintegration.fiberLaw_apply_tv_eq_marginal_tv
    (obsAlloc Q hQ) (obsAlloc_surj Q hQ) (precutDestAllocLaw P hP Q hQ d D)

/-!
## The post-reset shell cardinality

The post-reset shell — the matching-cell-size set of decks whose observed
redistribution table equals the movement table of the pullback — has the
cardinality of the doc's `|shell| * prod t! = prod n! prod m!`.  Every deck in
the shell carries the same per-deck mass, the non-shell contributes zero
mass, and the composed law has total mass 1; multiplying out gives the shell
cardinality, which is what the Fisher–Yates `w_star` conversion
`w_star(t) = ∏ n! ∏ m! / (N! ∏ t!)` needs.
-/

/-- The shell of the movement table of `D`: all decks whose observed redistribution
table equals it — equivalently, decks for which the card cells of the destination
allocation have exactly the position-cell sizes of the pullback. -/
noncomputable def redistributionShell (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) : Finset (Deck N) :=
  Finset.univ.filter (fun x => ∀ z : Fin p × Fin q,
    (positionCells P hP Q hQ D z).card =
      (cardCells P hP d Q (obsAlloc Q hQ x) z).card)

/-- **The shell cardinality** (the doc's `|shell| * prod t! = prod n! prod m!`).
Every shell deck carries the same per-deck mass, the non-shell contributes
zero, and the composed law has total mass 1. -/
theorem redistributionShell_card_mul (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) :
    ((redistributionShell P hP Q hQ d D).card : Rat) *
      ((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat) =
      ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) *
        ((∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) : Rat) := by
  classical
  -- the per-deck mass is constant over the shell
  have hshell : ∀ x ∈ redistributionShell P hP Q hQ d D,
      Dist.mass (postResetLaw P hP Q hQ d D) x =
        ((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat) /
          ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) /
          ((∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) : Rat) := by
    intro x hx
    have hmem : ∀ z, (positionCells P hP Q hQ D z).card =
        (cardCells P hP d Q (obsAlloc Q hQ x) z).card := (Finset.mem_filter.mp hx).2
    rw [postReset_mass_card P hP Q hQ d D x hmem]
    have hnum : ∏ z : Fin p × Fin q, Nat.factorial ((cardCells P hP d Q (obsAlloc Q hQ x) z).card) =
        ∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) := by
      apply Finset.prod_congr rfl
      intro z _
      congr 1
      exact (hmem z).symm
    rw [hnum]
  -- the non-shell contributes zero mass
  have hnull : ∀ x, x ∉ redistributionShell P hP Q hQ d D →
      Dist.mass (postResetLaw P hP Q hQ d D) x = 0 := by
    intro x hx
    have hneg : ¬(∀ z : Fin p × Fin q, (positionCells P hP Q hQ D z).card =
        (cardCells P hP d Q (obsAlloc Q hQ x) z).card) := by
      intro h
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    have hz : ∃ z, (positionCells P hP Q hQ D z).card ≠ (cardCells P hP d Q (obsAlloc Q hQ x) z).card := by
      by_contra hcontra
      apply hneg
      intro z
      by_contra hne
      exact hcontra ⟨z, hne⟩
    exact postReset_mass_zero_of_card_ne P hP Q hQ d D x hz
  -- sum over the shell equals the total mass
  have hsum : (redistributionShell P hP Q hQ d D).sum
      (fun x => Dist.mass (postResetLaw P hP Q hQ d D) x) = 1 := by
    calc (redistributionShell P hP Q hQ d D).sum
          (fun x => Dist.mass (postResetLaw P hP Q hQ d D) x)
        = (Finset.univ : Finset (Deck N)).sum
          (fun x => Dist.mass (postResetLaw P hP Q hQ d D) x) :=
          Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => hnull x hx)
      _ = 1 := Shufflemath.Dist.sum_mass _
  -- the shell sum is a constant times the shell size
  have hconst : (redistributionShell P hP Q hQ d D).sum
      (fun x => Dist.mass (postResetLaw P hP Q hQ d D) x) =
      (redistributionShell P hP Q hQ d D).card •
        (((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat) /
          ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) /
          ((∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) : Rat)) := by
    rw [Finset.sum_eq_card_nsmul hshell]
  rw [hconst] at hsum
  -- the shell-size times the constant mass is 1
  have hNP_pos : (∏ i : Fin p, Nat.factorial ((P i).card) : Nat) > 0 :=
    Finset.prod_pos (fun i _ => Nat.factorial_pos _)
  have hMQ_pos : (∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) > 0 :=
    Finset.prod_pos (fun j _ => Nat.factorial_pos _)
  have hNP_ne : ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Nat.ne_of_gt hNP_pos
  have hMQ_ne : ((∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) : Rat) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Nat.ne_of_gt hMQ_pos
  have h1 : ((redistributionShell P hP Q hQ d D).card : Rat) *
      ((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat) =
      ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) *
        ((∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) : Rat) := by
    have h3 : ((redistributionShell P hP Q hQ d D).card : Rat) *
        (((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat) /
          ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) /
          ((∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) : Rat)) = 1 := by
      have h4 : (redistributionShell P hP Q hQ d D).card •
          (((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat) /
            ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) /
            ((∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) : Rat)) = 1 := hsum
      rw [nsmul_eq_mul] at h4
      exact h4
    field_simp at h3
    exact h3
  exact h1

/-- **The shell cardinality (division-free form)** — the doc's `|shell| *
prod t! = prod n! prod m!` in `Nat`. -/
theorem redistributionShell_card_mul_nat (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) :
    (redistributionShell P hP Q hQ d D).card *
      (∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card)) =
      (∏ i : Fin p, Nat.factorial ((P i).card)) * (∏ j : Fin q, Nat.factorial ((Q j).card)) := by
  have h := redistributionShell_card_mul P hP Q hQ d D
  exact_mod_cast h


/-- **The Fisher–Yates shell mass** (the doc's "divide by N!" step): the
probability that a uniform deck lands in the shell of the movement table is
`∏ n! ∏ m! / (N! ∏ t!)`. -/
theorem redistributionShell_stationary_mass (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) :
    ((redistributionShell P hP Q hQ d D).card : Rat) / (Fintype.card (Deck N) : Rat) =
      ((∏ i : Fin p, Nat.factorial ((P i).card)) * (∏ j : Fin q, Nat.factorial ((Q j).card)) : Nat) /
        ((Nat.factorial N : Nat) * (∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card))) := by
  have hNcard : Fintype.card (Deck N) = Nat.factorial N := by
    rw [Fintype.card_perm]
    simp
  rw [hNcard]
  have hT_ne : ((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.prod_pos (fun z _ => Nat.factorial_pos _)))
  have h2 : (redistributionShell P hP Q hQ d D).card *
      (∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card)) =
      (∏ i : Fin p, Nat.factorial ((P i).card)) * (∏ j : Fin q, Nat.factorial ((Q j).card)) :=
    redistributionShell_card_mul_nat P hP Q hQ d D
  have h3 : ((redistributionShell P hP Q hQ d D).card : Rat) *
      ((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat) =
      ((∏ i : Fin p, Nat.factorial ((P i).card)) * (∏ j : Fin q, Nat.factorial ((Q j).card)) : Nat) := by
    exact_mod_cast h2
  have h4 : ((redistributionShell P hP Q hQ d D).card : Rat) =
      ((∏ i : Fin p, Nat.factorial ((P i).card)) * (∏ j : Fin q, Nat.factorial ((Q j).card)) : Nat) /
        ((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat) := by
    rw [eq_div_iff hT_ne]
    exact h3
  rw [h4]
  rw [div_div]
  rw [mul_comm ((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat)
      (Nat.factorial N : Rat)]


/-!
## The Fisher–Yates law `w_star` — the observed-table marginal

`w_star` is the law of the redistribution table under a uniform deck: the
marginal law of the cell-size-table observation.  Every reachable table is the
movement table of the pullback realizing it, the shell of the table is the
fiber of the observation, and the landed shell-cardinality identity gives the
mass of the law at that table — the classical Fisher–Yates formula
`w_star(t) = ∏ n! ∏ m! / (N! ∏ t!)`.
-/

/-- The cell-size table of a deck `x`: the redistribution table's cell
cardinalities, indexed by source pile × destination pile. -/
noncomputable def obsTable (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d : Deck N)
    (x : Deck N) : (Fin p × Fin q) → Nat :=
  fun z => (cardCells P hP d Q (obsAlloc Q hQ x) z).card

/-- The reachable-table carrier: the cell-size tables realized by some deck. -/
abbrev ReachTable (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d : Deck N) : Type :=
  @Shufflemath.GenericQuotient.ReachObs (Deck N) ((Fin p × Fin q) → Nat)
    (obsTable P hP Q hQ d)

/-- The reachable-table carrier is finite (a subtype of the image of a finite
domain), so the `Dist` over it is a genuine finite distribution. -/
noncomputable instance reachTableFintype (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d : Deck N) :
    Fintype (ReachTable P hP Q hQ d) :=
  Fintype.ofSurjective
    (Shufflemath.GenericQuotient.observe (obsTable P hP Q hQ d))
    (Shufflemath.GenericQuotient.observe_surjective (obsTable P hP Q hQ d))

/-- The Fisher–Yates law `w_star`: the marginal law of the observed cell-size
table under the uniform deck, as a genuine `Dist` over the reachable-table
carrier. -/
noncomputable def wStarLaw (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d : Deck N) :
    Dist (ReachTable P hP Q hQ d) :=
  (GSR.uniformDist (Deck N)).map
    (Shufflemath.GenericQuotient.observe (obsTable P hP Q hQ d))

theorem observe_obsTable_eq (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d : Deck N)
    (x : Deck N) (y : ReachTable P hP Q hQ d) :
    Shufflemath.GenericQuotient.observe (obsTable P hP Q hQ d) x = y ↔
      obsTable P hP Q hQ d x = y.val := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    simpa [Shufflemath.GenericQuotient.observe] using h1
  · intro h
    exact Subtype.ext h

/-- The mass of the Fisher–Yates law at a table: the constant fraction of the
fiber of the observation (the shell at that table) over the total deck count. -/
theorem wStarLaw_mass (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d : Deck N)
    (y : ReachTable P hP Q hQ d) :
    Dist.mass (wStarLaw P hP Q hQ d) y =
      ((Finset.univ.filter (fun x : Deck N =>
        obsTable P hP Q hQ d x = y.val)).card : Rat) /
        (Fintype.card (Deck N) : Rat) := by
  classical
  show Dist.mass ((GSR.uniformDist (Deck N)).map
      (Shufflemath.GenericQuotient.observe (obsTable P hP Q hQ d))) y = _
  rw [Shufflemath.GenericPairObservation.uniformMap_mass_card]
  have hfilter : (Finset.univ.filter (fun x : Deck N =>
        Shufflemath.GenericQuotient.observe (obsTable P hP Q hQ d) x = y)) =
      Finset.univ.filter (fun x : Deck N =>
        obsTable P hP Q hQ d x = y.val) := by
    apply Finset.filter_congr
    intro x _
    exact observe_obsTable_eq P hP Q hQ d x y
  rw [hfilter]

/-- The shell of the movement table of `D` is exactly the fiber of the
observed-table observation at the movement table (equivalently, at any shell
deck). -/
theorem shell_eq_filter_obsTable (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    redistributionShell P hP Q hQ d D =
      Finset.univ.filter (fun x => obsTable P hP Q hQ d x =
        (fun z => (positionCells P hP Q hQ D z).card)) := by
  classical
  ext x
  simp only [redistributionShell, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    funext z
    simp only [obsTable]
    exact (h z).symm
  · intro h z
    have hz := congrFun h z
    simp only [obsTable] at hz
    exact hz.symm

/-- **The Fisher–Yates shell mass on the `w_star` carrier**: the mass of the
Fisher–Yates law at any shell deck is the landed
`∏ n! ∏ m! / (N! ∏ t!)` — the uniform-deck fraction of the shell. -/
theorem wStarLaw_mass_shell (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) (x : Deck N)
    (hx : x ∈ redistributionShell P hP Q hQ d D) :
    Dist.mass (wStarLaw P hP Q hQ d)
      (Shufflemath.GenericQuotient.observe (obsTable P hP Q hQ d) x) =
      ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) *
        ((∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) : Rat) /
        ((Nat.factorial N : Rat) *
          ((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat)) := by
  classical
  simp only [redistributionShell, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hxmove : obsTable P hP Q hQ d x =
      (fun z => (positionCells P hP Q hQ D z).card) := by
    funext z
    simp only [obsTable]
    exact (hx z).symm
  rw [wStarLaw_mass P hP Q hQ d
    (Shufflemath.GenericQuotient.observe (obsTable P hP Q hQ d) x)]
  have hval : (Shufflemath.GenericQuotient.observe (obsTable P hP Q hQ d) x).val =
      obsTable P hP Q hQ d x := rfl
  rw [hval]
  have hfilter : (Finset.univ.filter (fun y : Deck N =>
        obsTable P hP Q hQ d y = obsTable P hP Q hQ d x)) =
      redistributionShell P hP Q hQ d D := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, redistributionShell]
    constructor
    · intro hy z
      have h1 := congrFun hy z
      have h2 := congrFun hxmove z
      rw [h2] at h1
      exact h1.symm
    · intro hy
      funext z
      have hz := hy z
      have h1 := congrFun hxmove z
      exact hz.symm.trans h1.symm
  rw [hfilter]
  have hNcard : Fintype.card (Deck N) = Nat.factorial N := by
    rw [Fintype.card_perm]
    simp
  rw [hNcard]
  have hexact := redistributionShell_stationary_mass P hP Q hQ d D
  rw [hNcard] at hexact
  rw [Nat.cast_mul] at hexact
  exact hexact

/-- The total mass of the Fisher–Yates law is one (it is the pushforward of a
normalized law). -/
theorem wStarLaw_total_mass (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d : Deck N) :
    (∑ y : ReachTable P hP Q hQ d, Dist.mass (wStarLaw P hP Q hQ d) y) = 1 :=
  Dist.sum_mass _

/-- The two-pile equal-capacities cell-size table, parametrized by the
off-diagonal cell size `k`: `[[m−k, k], [k, N−m−k]]`. -/
def twoPileTable (N m k : Nat) : (Fin 2 × Fin 2) → Nat := fun z =>
  if z.1 = 0 ∧ z.2 = 0 then m - k
  else if z.1 = 0 ∧ z.2 = 1 then k
  else if z.1 = 1 ∧ z.2 = 0 then k
  else (N - m) - k

/-- The two-pile Fisher–Yates mass in closed form:
`w_star(k) = choose(m,k) · choose(N−m,k) / choose(N,m)` — the
`∏ i n_i! · ∏ j m_j! / (N! ∏ t!)` numerator/denominator in the two-pile
parametrization `[[m−k, k], [k, N−m−k]]`. -/
theorem twoPile_wStarMass_closed (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    ((Nat.factorial m : Rat) * (Nat.factorial (N - m) : Rat)) *
      ((Nat.factorial m : Rat) * (Nat.factorial (N - m) : Rat)) /
      ((Nat.factorial N : Rat) *
        ((Nat.factorial (m - k) : Rat) * (Nat.factorial k : Rat) *
          (Nat.factorial k : Rat) * (Nat.factorial (N - m - k) : Rat))) =
    (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat) / (Nat.choose N m : Rat) := by
  have h1 : (Nat.choose m k : Rat) * (Nat.factorial k : Rat) *
      (Nat.factorial (m - k) : Rat) = Nat.factorial m := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk0
  have h2 : (Nat.choose (N - m) k : Rat) * (Nat.factorial k : Rat) *
      (Nat.factorial (N - m - k) : Rat) = Nat.factorial (N - m) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk1
  have h3 : (Nat.choose N m : Rat) * (Nat.factorial m : Rat) *
      (Nat.factorial (N - m) : Rat) = Nat.factorial N := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  have hposA : (Nat.factorial m : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos m)
  have hposB : (Nat.factorial (N - m) : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (N - m))
  have hposN : (Nat.factorial N : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos N)
  have hposF : (Nat.factorial k : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos k)
  have hposM : (Nat.factorial (m - k) : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (m - k))
  have hposK : (Nat.factorial (N - m - k) : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (N - m - k))
  have hAB : (Nat.factorial m : Rat) * (Nat.factorial (N - m) : Rat) ≠ 0 := mul_ne_zero hposA hposB
  -- choose(m,k) = mfac / (kfac * (m-k)fac)
  have hchooseMk : (Nat.choose m k : Rat) =
      (Nat.factorial m : Rat) / ((Nat.factorial k : Rat) * (Nat.factorial (m - k) : Rat)) := by
    rw [eq_div_iff (mul_ne_zero hposF hposM)]
    linear_combination h1
  -- choose(N-m,k) = (N-m)fac / (kfac * (N-m-k)fac)
  have hchooseNK : (Nat.choose (N - m) k : Rat) =
      (Nat.factorial (N - m) : Rat) / ((Nat.factorial k : Rat) * (Nat.factorial (N - m - k) : Rat)) := by
    rw [eq_div_iff (mul_ne_zero hposF hposK)]
    linear_combination h2
  -- choose(N,m) = Nfac / (mfac * (N-m)fac)
  have hchooseNm : (Nat.choose N m : Rat) =
      (Nat.factorial N : Rat) / ((Nat.factorial m : Rat) * (Nat.factorial (N - m) : Rat)) := by
    rw [eq_div_iff hAB]
    linear_combination h3
  rw [hchooseMk, hchooseNK, hchooseNm]
  field_simp

/-! ### The two-pile corollary (D.5): the closed-form `w_star(k)` on the carrier

The two-pile Fisher–Yates mass `choose(m,k) · choose(N−m,k) / choose(N,m)`
(the `twoPile_wStarMass_closed` algebraic identity) is exactly the mass of the
`w_star` law at a shell deck whose movement table is `twoPileTable N m k`:
the Fisher–Yates formula evaluated at the two-pile table, with numerator
`∏ i, n_i! · ∏ j, m_j! = (m! · (N−m)!)²` (via `blockCap_card`) and denominator
`N! · ∏ t! = N! · ((m−k)! · k! · k! · (N−m−k)!)`. -/

/-- The two-pile (equal-capacities) partition family: positions `[0, m)` in
pile 0 and positions `[m, N)` in pile 1. -/
def twoPilePartition (N m : Nat) : Fin 2 → Finset (Fin N) :=
  blockCap N 2 (fun i => if i = 0 then m else N - m)

/-- The two-pile capacities sum to the deck size. -/
theorem twoPilePartition_sum (N m : Nat) (hm : m ≤ N) :
    ∑ i : Fin 2, (fun i => if i = 0 then m else N - m) i = N := by
  rw [Fin.sum_univ_two]
  simp
  omega

/-- The two-pile partition is a genuine `IsPartition`. -/
theorem twoPilePartition_isPartition (N m : Nat) (hm : m ≤ N) :
    IsPartition (twoPilePartition N m) :=
  blockIsPartition N 2 _ (twoPilePartition_sum N m hm)

/-- The two-pile pile cardinalities. -/
theorem twoPilePartition_card (N m : Nat) (hm : m ≤ N) (i : Fin 2) :
    (twoPilePartition N m i).card = if i = 0 then m else N - m := by
  rw [twoPilePartition, blockCap_card N 2 _ (twoPilePartition_sum N m hm) i]

/-- The two-pile numerator: `∏ i, (P i).card!` is `m! · (N−m)!`. -/
theorem twoPilePartition_prod_n (N m : Nat) (hm : m ≤ N) :
    (∏ i : Fin 2, Nat.factorial ((twoPilePartition N m i).card)) =
      Nat.factorial m * Nat.factorial (N - m) := by
  rw [Fin.prod_univ_two]
  simp only [twoPilePartition_card N m hm]
  simp

/-- The two-pile table factorial product: `∏ z, t!` is
`(m−k)! · k! · k! · (N−m−k)!`. -/
theorem twoPile_table_prod_fact (N m k : Nat) :
    (∏ z : Fin 2 × Fin 2, Nat.factorial (twoPileTable N m k z)) =
      Nat.factorial (m - k) * Nat.factorial k * Nat.factorial k *
        Nat.factorial (N - m - k) := by
  have hset : (Finset.univ : Finset (Fin 2 × Fin 2)) =
      {(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨1, by omega⟩),
       (⟨1, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨1, by omega⟩)} := by decide
  rw [hset]
  simp [twoPileTable]
  ring

/-- **The two-pile Fisher–Yates mass on the reachable carrier** (D.5):
the mass of `w_star` at any shell deck whose movement table is the two-pile
table `[[m−k, k], [k, N−m−k]]` is exactly the closed form
`choose(m,k) · choose(N−m,k) / choose(N,m)`. -/
theorem wStarLaw_twoPile_mass_closed (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (d D x : Deck N)
    (ht : (fun z => (positionCells (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) D z).card) = twoPileTable N m k)
    (hx : x ∈ redistributionShell (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) d D) :
    Dist.mass (wStarLaw (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) d)
      (Shufflemath.GenericQuotient.observe (obsTable (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) d) x) =
      (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat) / (Nat.choose N m : Rat) := by
  have hP := twoPilePartition_isPartition N m hm
  have hnum : (∏ i : Fin 2, Nat.factorial ((twoPilePartition N m i).card)) =
      Nat.factorial m * Nat.factorial (N - m) :=
    twoPilePartition_prod_n N m hm
  have hreal : (∏ z : Fin 2 × Fin 2, Nat.factorial ((positionCells
        (twoPilePartition N m) hP (twoPilePartition N m) hP D z).card)) =
      (∏ z : Fin 2 × Fin 2, Nat.factorial (twoPileTable N m k z)) := by
    apply Finset.prod_congr rfl
    intro z _
    congr 1
    exact congrFun ht z
  have htable := twoPile_table_prod_fact N m k
  rw [wStarLaw_mass_shell (twoPilePartition N m) hP (twoPilePartition N m) hP d D x hx]
  rw [hreal]
  rw [twoPile_table_prod_fact N m k]
  rw [hnum]
  push_cast
  exact twoPile_wStarMass_closed N m k hm hk0 hk1

/-! ### The ideal row and the exact ideal-TV identity (D.4)

The Fisher–Yates law over reachable tables is exactly the marginal law of the
observation (`wStarLaw_eq_marginalLaw`), and the fiber-lifted law of any table
law `w` — the "ideal row" of the redistribution schedule — is at TV exactly
`TV(w, w_star)` from the full uniform deck (`ideal_tv_eq_tv_wStar`): the
fiber-lift isometry against the uniform target, via
`marginal_comp_fiber_eq_uniform`. -/

/-- The uniform conditional over the fiber of the cell-size observation — the
ideal shell kernel (the `fiberLaw T_d surj` of the D.4 target). -/
noncomputable def idealFiberLaw (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d : Deck N) :
    FiniteKernel (ReachTable P hP Q hQ d) (Deck N) :=
  Shufflemath.FiberDisintegration.fiberLaw
    (Shufflemath.GenericQuotient.observe (obsTable P hP Q hQ d))
    (Shufflemath.GenericQuotient.observe_surjective (obsTable P hP Q hQ d))

/-- The Fisher–Yates law is exactly the marginal law of the uniform deck:
the law of the observed cell-size table under a uniform deck is the marginal
law of the observation itself — the `w_star(T) = |fiber| / N!` form. -/
theorem wStarLaw_eq_marginalLaw (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d : Deck N) :
    wStarLaw P hP Q hQ d =
      Shufflemath.FiberDisintegration.marginalLaw
        (Shufflemath.GenericQuotient.observe (obsTable P hP Q hQ d)) := by
  classical
  ext y
  show Dist.mass (wStarLaw P hP Q hQ d) y =
    Dist.mass (Shufflemath.FiberDisintegration.marginalLaw
      (Shufflemath.GenericQuotient.observe (obsTable P hP Q hQ d))) y
  rw [wStarLaw_mass, Shufflemath.FiberDisintegration.marginalLaw_mass]
  have hfilter : (Finset.univ.filter (fun x : Deck N =>
        obsTable P hP Q hQ d x = y.val)) =
      Shufflemath.FiberDisintegration.fiberSet
        (Shufflemath.GenericQuotient.observe (obsTable P hP Q hQ d)) y := by
    ext x
    simp only [Shufflemath.FiberDisintegration.fiberSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact (observe_obsTable_eq P hP Q hQ d x y).symm
  rw [hfilter]

/-- **The ideal row**: lifting the Fisher–Yates law through the ideal shell
kernel gives back the uniform deck law — the disintegration identity at the
Fisher–Yates marginal (`marginal_comp_fiber_eq_uniform`, via
`wStarLaw_eq_marginalLaw`). -/
theorem ideal_apply_wStarLaw (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d : Deck N) :
    FiniteKernel.apply (wStarLaw P hP Q hQ d) (idealFiberLaw P hP Q hQ d) =
      GSR.uniformDist (Deck N) := by
  rw [wStarLaw_eq_marginalLaw]
  exact Shufflemath.FiberDisintegration.marginal_comp_fiber_eq_uniform _ _

/-- **The exact ideal-TV identity** (the D.4 headline): the ideal row of any
table law `w` (the `w`-lifted shell kernel) is at TV exactly `TV(w, w_star)`
from the full uniform deck — the fiber-lift isometry against the uniform
target. This is the identity that the ideal error of `H_P ; D_w ; H_Q` is
exactly the law-level TV between the cut-table law `w` and the Fisher–Yates
law: `apply w idealFiberLaw` is the ideal row, `GSR.uniformDist` is the
uniform target, and `wStarLaw` is the marginal. -/
theorem ideal_tv_eq_tv_wStar (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d : Deck N)
    (w : Dist (ReachTable P hP Q hQ d)) :
    Dist.tv (FiniteKernel.apply w (idealFiberLaw P hP Q hQ d))
        (GSR.uniformDist (Deck N)) =
      Dist.tv w (wStarLaw P hP Q hQ d) := by
  rw [← ideal_apply_wStarLaw P hP Q hQ d]
  exact Shufflemath.FiberDisintegration.tv_fiber_lift _ _ w
    (wStarLaw P hP Q hQ d)

/-! ### Support restriction — the minimum ideal TV over an allowed support (D.4 lower bound)

Any law supported on a nonempty allowed support `B` is at TV at least
`1 - R(B)` from the reference law `R` (the overlap mass is at most the
reference mass of `B`), and the bound is attained by conditioning `R` on `B`. -/

/-- A normalized conditional law of `R` supported on `B` (weights scaled by the
reference mass of `B`). -/
noncomputable def conditionedLaw {α : Type*} [Fintype α] [DecidableEq α]
    (R : Dist α) (B : Finset α) (hs : 0 < ∑ x ∈ B, Dist.mass R x) : Dist α :=
  Dist.ofFun
    (fun x => if x ∈ B then Dist.mass R x / (∑ y ∈ B, Dist.mass R y) else 0)
    (fun x => by
      split_ifs
      · exact div_nonneg (Dist.mass_nonneg R x) (le_of_lt hs)
      · exact le_rfl)
    (by
      classical
      have hdecomp : (∑ x : α, if x ∈ B then Dist.mass R x / (∑ y ∈ B, Dist.mass R y) else 0) =
          ∑ x ∈ B, Dist.mass R x / (∑ y ∈ B, Dist.mass R y) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hdecomp, ← Finset.sum_div]
      exact div_self (ne_of_gt hs))

/-- The mass of the conditioned law at `x`. -/
theorem conditionedLaw_mass {α : Type*} [Fintype α] [DecidableEq α]
    (R : Dist α) (B : Finset α) (hs : 0 < ∑ x ∈ B, Dist.mass R x) (x : α) :
    Dist.mass (conditionedLaw R B hs) x =
      if x ∈ B then Dist.mass R x / (∑ y ∈ B, Dist.mass R y) else 0 := by
  rfl

/-- **Support-restricted TV lower bound**: a law whose support fits inside the
allowed support `B` is at TV at least `1 - R(B)` from the reference law `R`. -/
theorem tv_ge_one_sub_support_mass {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (w R : Dist α) (hw : ∀ x, x ∉ B → Dist.mass w x = 0) :
    1 - (∑ x ∈ B, Dist.mass R x) ≤ Dist.tv w R := by
  rw [Dist.tv_eq_one_sub_overlap]
  have hoff : (∑ x : α, min (Dist.mass w x) (Dist.mass R x)) ≤ ∑ x ∈ B, Dist.mass R x := by
    have hsplit : (∑ x : α, min (Dist.mass w x) (Dist.mass R x)) =
        ∑ x ∈ B, min (Dist.mass w x) (Dist.mass R x) := by
      have h := Finset.sum_ite_mem (Finset.univ : Finset α) B
        (fun x => min (Dist.mass w x) (Dist.mass R x))
      rw [Finset.univ_inter] at h
      have heq : (∑ x : α, min (Dist.mass w x) (Dist.mass R x)) =
          ∑ x ∈ (Finset.univ : Finset α), if x ∈ B then min (Dist.mass w x) (Dist.mass R x) else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases hxB : x ∈ B
        · rw [ite_eq_left hxB]
        · rw [ite_eq_right hxB]
          have hwx : Dist.mass w x = 0 := hw x hxB
          rw [hwx]
          exact min_eq_left (Dist.mass_nonneg R x)
      rw [heq, h]
    rw [hsplit]
    apply Finset.sum_le_sum
    intro x hxB
    exact min_le_right (Dist.mass w x) (Dist.mass R x)
  linarith

/-- **Support-restricted TV upper bound (tight)**: conditioning the reference
law on `B` attains the bound — `TV(conditionedLaw R B hs, R) = 1 - R(B)`. -/
theorem tv_conditionedLaw_eq_one_sub_support_mass {α : Type*} [Fintype α] [DecidableEq α]
    (R : Dist α) (B : Finset α) (hs : 0 < ∑ x ∈ B, Dist.mass R x) :
    Dist.tv (conditionedLaw R B hs) R = 1 - ∑ x ∈ B, Dist.mass R x := by
  rw [Dist.tv_eq_one_sub_overlap]
  have hle : (∑ x ∈ B, Dist.mass R x) ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg (fun x => Dist.mass_nonneg R x)).trans
      (le_of_eq (Dist.sum_mass R))
  have hmin : ∀ x : α, min (Dist.mass (conditionedLaw R B hs) x) (Dist.mass R x) =
      if x ∈ B then Dist.mass R x else 0 := by
    intro x
    rw [conditionedLaw_mass]
    by_cases hxB : x ∈ B
    · rw [ite_eq_left hxB, ite_eq_left hxB]
      have hdiv : Dist.mass R x ≤ Dist.mass R x / (∑ y ∈ B, Dist.mass R y) := by
        rw [le_div_iff₀ hs]
        calc Dist.mass R x * (∑ y ∈ B, Dist.mass R y)
            ≤ Dist.mass R x * 1 := mul_le_mul_of_nonneg_left hle (Dist.mass_nonneg R x)
          _ = Dist.mass R x := mul_one _
      exact min_eq_right hdiv
    · rw [ite_eq_right hxB, ite_eq_right hxB]
      exact min_eq_left (Dist.mass_nonneg R x)
  have hsum : (∑ x : α, min (Dist.mass (conditionedLaw R B hs) x) (Dist.mass R x)) =
      ∑ x ∈ B, Dist.mass R x := by
    calc (∑ x : α, min (Dist.mass (conditionedLaw R B hs) x) (Dist.mass R x))
        = ∑ x : α, (if x ∈ B then Dist.mass R x else 0) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hmin x
      _ = ∑ x ∈ B, Dist.mass R x := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum]

/-! ### The fixed-k (fixed-cut) ideal-TV identity

For a deterministic cut with movement table `t` (reachable), the cut-table law
is the point mass `pointMass t`, and the ideal row is `apply (pointMass t)
(idealFiberLaw …)` — at TV exactly `1 - w_star(t)` from the uniform deck
(`ideal_tv_eq_tv_wStar` + `tv_pointMass`). This is the exact error of the
one-cut protocol at fixed table: the full count for any fixed `k` gives
`TV = 1 - w_star(k)`, the "fixed k" lower bound for one-cut protocols
(D.5). -/

/-- **The fixed-k ideal-TV identity**: the ideal row of the deterministic cut
with movement table `t` is at TV exactly `1 - w_star(t)` from the full uniform
deck — the exact error of the one-cut protocol at fixed table. -/
theorem ideal_tv_pointMass_eq_one_sub_wStarMass
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d : Deck N)
    (t : ReachTable P hP Q hQ d) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass t)
        (idealFiberLaw P hP Q hQ d))
        (GSR.uniformDist (Deck N)) =
      1 - Dist.mass (wStarLaw P hP Q hQ d) t := by
  rw [ideal_tv_eq_tv_wStar P hP Q hQ d]
  exact Dist.tv_pointMass t (wStarLaw P hP Q hQ d)

/-- The fixed-k ideal-TV lower bound in inequality form (the one-cut
protocol framing of the identity above): any deterministic cut at table `t`
lands its ideal row at distance at least `1 - w_star(t)` from the uniform
deck. -/
theorem ideal_tv_pointMass_ge_one_sub_wStarMass
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d : Deck N)
    (t : ReachTable P hP Q hQ d) :
    1 - Dist.mass (wStarLaw P hP Q hQ d) t ≤
      Dist.tv (FiniteKernel.apply (Dist.pointMass t)
          (idealFiberLaw P hP Q hQ d)) (GSR.uniformDist (Deck N)) :=
  le_of_eq (ideal_tv_pointMass_eq_one_sub_wStarMass P hP Q hQ d t).symm

/-- **The two-pile fixed-k ideal-TV identity in closed form** (D.5):
the ideal row of the deterministic cut with movement table
`[[m−k, k], [k, N−m−k]]` is at TV exactly
`1 - choose(m,k) · choose(N−m,k) / choose(N,m)` from the full uniform deck —
the D.5 lower bound in its two-pile closed-form specialization. -/
theorem ideal_tv_twoPileTable_eq_one_sub_closed (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (d D x : Deck N)
    (ht : (fun z => (positionCells (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) D z).card) = twoPileTable N m k)
    (hx : x ∈ redistributionShell (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) d D) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass
        (Shufflemath.GenericQuotient.observe (obsTable (twoPilePartition N m)
          (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
          (twoPilePartition_isPartition N m hm) d) x))
        (idealFiberLaw (twoPilePartition N m)
          (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
          (twoPilePartition_isPartition N m hm) d))
        (GSR.uniformDist (Deck N)) =
      1 - (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat) / (Nat.choose N m : Rat) := by
  rw [ideal_tv_pointMass_eq_one_sub_wStarMass]
  rw [wStarLaw_twoPile_mass_closed N m k hm hk0 hk1 d D x ht hx]


/-! ### Canonical two-pile swap (D.5): `D_k` and its movement table

The D.5 two-pile arc (`docs/planning/proof-strategies/2026-11-28-D-redistribution-by-cell-fibers.md`)
asks for the deterministic cut `D_k`: it **swaps the fixed contiguous k-position
block** `[m − k, m)` with `[m, m + k)` (leaving everything else fixed), so its
movement table is `twoPileTable N m k`.  This section defines

* `tpSwapCore N m k hm hk0 hk1` — the core involution (shift the lower block up
  by `k`, the upper block down by `k`, fix everything else);
* `twoPileSwap` — that involution packaged as a `Equiv.Perm (Fin N)`;
* the cardinalities of the four source-position cells
  `positionCells (twoPilePartition N m) ... (D_k)`: `m − k, k, k, N − m − k`
  (`twoPileSwap_cell_card_table`), i.e. `twoPileSwap_movement_table`:
  the movement table of `D_k` **is** `twoPileTable N m k`.

This is precisely the `ht` hypothesis of `wStarLaw_twoPile_mass_closed` /
`ideal_tv_twoPileTable_eq_one_sub_closed` for the canonical `D_k`, so the
Fisher–Yates closed forms apply to the canonical two-pile swap directly
(given a shell deck, see the D.3 representative for the reachable table).
-/

/-- The core `k`-position swap of the two-pile block pair `[m − k, m)` ↔
`[m, m + k)`: shifts the lower block up by `k`, the upper block down by `k`,
and fixes every other position. -/
noncomputable def tpSwapCore (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (i : Fin N) : Fin N :=
  if h : m - k ≤ i.val ∧ i.val < m then
    ⟨i.val + k, by omega⟩
  else if h : m ≤ i.val ∧ i.val < m + k then
    ⟨i.val - k, by omega⟩
  else i

/-- The swap on the lower block `[m − k, m)` shifts the value up by `k`. -/
theorem tpSwapCore_of_blockA (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {i : Fin N} (hiA : m - k ≤ i.val ∧ i.val < m) :
    tpSwapCore N m k hm hk0 hk1 i = ⟨i.val + k, by omega⟩ := by
  simp [tpSwapCore, hiA]

/-- The swap on the upper block `[m, m + k)` shifts the value down by `k`. -/
theorem tpSwapCore_of_blockB (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {i : Fin N} (hiB : m ≤ i.val ∧ i.val < m + k) :
    tpSwapCore N m k hm hk0 hk1 i = ⟨i.val - k, by omega⟩ := by
  simp [tpSwapCore, hiB]

/-- The swap fixes every other position. -/
theorem tpSwapCore_of_else (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {i : Fin N} (hi : ¬(m - k ≤ i.val ∧ i.val < m) ∧ ¬(m ≤ i.val ∧ i.val < m + k)) :
    tpSwapCore N m k hm hk0 hk1 i = i := by
  unfold tpSwapCore
  rw [dite_eq_right hi.1]
  rw [dite_eq_right hi.2]

/-- The swap is an involution: applying it twice returns the original position. -/
theorem tpSwapCore_involutive (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (i : Fin N) :
    tpSwapCore N m k hm hk0 hk1 (tpSwapCore N m k hm hk0 hk1 i) = i := by
  by_cases hiA : m - k ≤ i.val ∧ i.val < m
  · rw [tpSwapCore_of_blockA N m k hm hk0 hk1 hiA]
    have hB : m ≤ i.val + k ∧ i.val + k < m + k := ⟨by omega, by omega⟩
    rw [tpSwapCore_of_blockB N m k hm hk0 hk1 (by exact hB)]
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  · by_cases hiB : m ≤ i.val ∧ i.val < m + k
    · rw [tpSwapCore_of_blockB N m k hm hk0 hk1 hiB]
      have hA' : m - k ≤ i.val - k ∧ i.val - k < m := ⟨by omega, by omega⟩
      rw [tpSwapCore_of_blockA N m k hm hk0 hk1 (by exact hA')]
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    · rw [tpSwapCore_of_else N m k hm hk0 hk1 ⟨hiA, hiB⟩]
      rw [tpSwapCore_of_else N m k hm hk0 hk1 ⟨hiA, hiB⟩]

/-- An involution is injective. -/
theorem tpSwapCore_injective (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Function.Injective (tpSwapCore N m k hm hk0 hk1) := by
  intro i j h
  have h2 := congrArg (tpSwapCore N m k hm hk0 hk1) h
  rw [tpSwapCore_involutive N m k hm hk0 hk1, tpSwapCore_involutive N m k hm hk0 hk1] at h2
  exact h2

/-- The canonical two-pile swap `D_k`: the involution `tpSwapCore` packaged as an
`Equiv.Perm (Fin N)`.  It swaps the fixed contiguous k-position blocks
`[m − k, m)` ↔ `[m, m + k)` and fixes everything else. -/
noncomputable def twoPileSwap (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Equiv.Perm (Fin N) :=
  Equiv.ofBijective (tpSwapCore N m k hm hk0 hk1)
    ⟨tpSwapCore_injective N m k hm hk0 hk1,
      Finite.surjective_of_injective (tpSwapCore_injective N m k hm hk0 hk1)⟩

/-- `twoPileSwap` is an involution. -/
theorem twoPileSwap_involutive (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (i : Fin N) :
    twoPileSwap N m k hm hk0 hk1 (twoPileSwap N m k hm hk0 hk1 i) = i := by
  simp only [twoPileSwap, Equiv.ofBijective]
  exact tpSwapCore_involutive N m k hm hk0 hk1 i

/-- The symm of an involution is the involution itself. -/
theorem twoPileSwap_symm_eq (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (v : Fin N) :
    (twoPileSwap N m k hm hk0 hk1).symm v = twoPileSwap N m k hm hk0 hk1 v := by
  have h1 : twoPileSwap N m k hm hk0 hk1 ((twoPileSwap N m k hm hk0 hk1).symm v) = v :=
    Equiv.apply_symm_apply _ v
  have h2 : twoPileSwap N m k hm hk0 hk1 (twoPileSwap N m k hm hk0 hk1 v) = v :=
    twoPileSwap_involutive N m k hm hk0 hk1 v
  apply (Equiv.injective _)
  rw [h1, h2]

/-- The swap applied on the lower block increases the value by `k`. -/
theorem twoPileSwap_of_blockA (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {v : Fin N} (hv : m - k ≤ v.val ∧ v.val < m) :
    twoPileSwap N m k hm hk0 hk1 v = ⟨v.val + k, by omega⟩ := by
  dsimp only [twoPileSwap, Equiv.ofBijective]
  simp [tpSwapCore, hv]

/-- The swap applied on the upper block decreases the value by `k`. -/
theorem twoPileSwap_of_blockB (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {v : Fin N} (hv : m ≤ v.val ∧ v.val < m + k) :
    twoPileSwap N m k hm hk0 hk1 v = ⟨v.val - k, by omega⟩ := by
  dsimp only [twoPileSwap, Equiv.ofBijective]
  simp [tpSwapCore, hv]

/-- The swap fixes every other position. -/
theorem twoPileSwap_of_else (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {v : Fin N} (hv : ¬(m - k ≤ v.val ∧ v.val < m) ∧ ¬(m ≤ v.val ∧ v.val < m + k)) :
    twoPileSwap N m k hm hk0 hk1 v = v := by
  show tpSwapCore N m k hm hk0 hk1 v = v
  unfold tpSwapCore
  rw [dite_eq_right hv.1]
  rw [dite_eq_right hv.2]

/-- `(D_k v).val = v.val + k` on the lower block. -/
theorem twoPileSwap_blockA_val (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {v : Fin N} (hv : m - k ≤ v.val ∧ v.val < m) :
    (twoPileSwap N m k hm hk0 hk1 v).val = v.val + k := by
  have h := twoPileSwap_of_blockA N m k hm hk0 hk1 hv
  rw [h]

/-- `(D_k v).val = v.val − k` on the upper block. -/
theorem twoPileSwap_blockB_val (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {v : Fin N} (hv : m ≤ v.val ∧ v.val < m + k) :
    (twoPileSwap N m k hm hk0 hk1 v).val = v.val - k := by
  have h := twoPileSwap_of_blockB N m k hm hk0 hk1 hv
  rw [h]

/-- `(D_k v).val = v.val` elsewhere. -/
theorem twoPileSwap_else_val (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {v : Fin N} (hv : ¬(m - k ≤ v.val ∧ v.val < m) ∧ ¬(m ≤ v.val ∧ v.val < m + k)) :
    (twoPileSwap N m k hm hk0 hk1 v).val = v.val := by
  have h := twoPileSwap_of_else N m k hm hk0 hk1 hv
  rw [h]

/-- The zero-size cut is the identity: no position is moved.  This is the
`k = 0` endpoint of the two-pile cut — the base of the "zero for endpoints"
claim of the projected pre-cut coupling (the actual and ideal cuts coincide
at the zero endpoint, so the projected pre-error vanishes there). -/
theorem twoPileSwap_zero (N m : Nat) (hm : m ≤ N) (hk0 : 0 ≤ m) (hk1 : 0 ≤ N - m) (v : Fin N) :
    twoPileSwap N m 0 hm hk0 hk1 v = v := by
  dsimp only [twoPileSwap, Equiv.ofBijective]
  show tpSwapCore N m 0 hm hk0 hk1 v = v
  have hcondA : ¬(m - 0 ≤ v.val ∧ v.val < m) := by
    intro h
    have h1 := h.1
    have h2 := h.2
    omega
  have hcondB : ¬(m ≤ v.val ∧ v.val < m + 0) := by
    intro h
    have h1 := h.1
    have h2 := h.2
    omega
  unfold tpSwapCore
  rw [dite_eq_right hcondA, dite_eq_right hcondB]

/-- The zero-size cut is the identity `Equiv.Perm`. -/
theorem twoPileSwap_zero_eq_refl (N m : Nat) (hm : m ≤ N) (hk0 : 0 ≤ m) (hk1 : 0 ≤ N - m) :
    twoPileSwap N m 0 hm hk0 hk1 = Equiv.refl (Fin N) := by
  apply Equiv.ext
  intro v
  exact twoPileSwap_zero N m hm hk0 hk1 v



/-- The number of cards with value `< L` (for `L ≤ N`). -/
theorem card_univ_filter_val_lt (N L : Nat) (hL : L ≤ N) :
    ((Finset.univ : Finset (Fin N)).filter (fun v => v.val < L)).card = L := by
  have hval_inj : Function.Injective (Fin.val : Fin N → ℕ) := fun x y h => Fin.ext h
  let S := (Finset.univ : Finset (Fin N)).filter (fun v => v.val < L)
  have himg : S.image Fin.val = Finset.range L := by
    dsimp only [S]
    apply Finset.ext
    intro k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, Finset.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv.2
    · intro hk
      refine ⟨Fin.mk k (Nat.lt_of_lt_of_le hk hL), ⟨True.intro, hk⟩, rfl⟩
  calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S hval_inj).symm
      _ = (Finset.range L).card := by rw [himg]
      _ = L := Finset.card_range L

/-- The number of cards with value in `[a, b)` (for `a ≤ b ∧ b ≤ N`). -/
theorem card_univ_filter_val_interval (N a b : Nat) (h : a ≤ b ∧ b ≤ N) :
    ((Finset.univ : Finset (Fin N)).filter (fun v => a ≤ v.val ∧ v.val < b)).card = b - a := by
  have hval_inj : Function.Injective (Fin.val : Fin N → ℕ) := fun x y h => Fin.ext h
  let S := (Finset.univ : Finset (Fin N)).filter (fun v => a ≤ v.val ∧ v.val < b)
  have himg : S.image Fin.val = Finset.Ico a b := by
    dsimp only [S]
    apply Finset.ext
    intro k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, Finset.mem_Ico]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv.2.1, hv.2.2⟩
    · intro hk
      refine ⟨Fin.mk k (Nat.lt_of_lt_of_le hk.2 h.2), ⟨True.intro, hk.1, hk.2⟩, rfl⟩
  calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S hval_inj).symm
      _ = (Finset.Ico a b).card := by rw [himg]
      _ = b - a := Nat.card_Ico a b

/-- The number of cards with value `≥ a` (for `a ≤ N`). -/
theorem card_univ_filter_val_ge (N a : Nat) (_h : a ≤ N) :
    ((Finset.univ : Finset (Fin N)).filter (fun v => a ≤ v.val)).card = N - a := by
  have hval_inj : Function.Injective (Fin.val : Fin N → ℕ) := fun x y h => Fin.ext h
  let S := (Finset.univ : Finset (Fin N)).filter (fun v => a ≤ v.val)
  have himg : S.image Fin.val = Finset.Ico a N := by
    dsimp only [S]
    apply Finset.ext
    intro k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, Finset.mem_Ico]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv.2, v.isLt⟩
    · intro hk
      refine ⟨Fin.mk k hk.2, ⟨True.intro, hk.1⟩, rfl⟩
  calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S hval_inj).symm
      _ = (Finset.Ico a N).card := by rw [himg]
      _ = N - a := Nat.card_Ico a N

/-- Pile 0 of the two-pile partition is positions `[0, m)`. -/
theorem twoPilePartition_mem_zero (N m : Nat) (_hm : m ≤ N) (v : Fin N) :
    v ∈ twoPilePartition N m ⟨0, by decide⟩ ↔ v.val < m := by
  rw [twoPilePartition, memBlockCap_iff]
  simp [prefixCap]

/-- Per-pile embedding evaluation, image form (§4.4): the left (pile-0) card
set of the cut deck is the image of the left position block under the cut
deck — the positions of the left pile, mapped to card identities via the cut
fiber element `e`. -/
theorem twoPile_obsAlloc_zero_card (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (e : Deck N) :
    pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans e)) ⟨0, by decide⟩ =
      (twoPilePartition N m ⟨0, by decide⟩).image ((twoPileSwap N m k hm hk0 hk1).trans e) :=
  obsAlloc_pileCard _ _ _ _

/-- Per-pile embedding evaluation, membership form (§4.4): card `x` lands in
the left (pile-0) block of the cut deck iff the cut position of `x` in the
cut deck — `D (e.symm x)` — is below `m`. -/
theorem twoPile_obsAlloc_zero_mem (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (e : Deck N) (x : Fin N) :
    x ∈ pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans e)) ⟨0, by decide⟩ ↔
      (twoPileSwap N m k hm hk0 hk1 (e.symm x)).val < m := by
  classical
  have hsymm : ((twoPileSwap N m k hm hk0 hk1).trans e).symm x =
      twoPileSwap N m k hm hk0 hk1 (e.symm x) := by
    rw [Equiv.symm_trans_apply, twoPileSwap_symm_eq]
  unfold pileCard obsAlloc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hsymm]
  rw [pileOwner_iff]
  exact twoPilePartition_mem_zero N m hm _


/-- Pile 1 of the two-pile partition is positions `[m, N)`. -/
theorem twoPilePartition_mem_one (N m : Nat) (hm : m ≤ N) (v : Fin N) :
    v ∈ twoPilePartition N m ⟨1, by decide⟩ ↔ m ≤ v.val := by
  rw [twoPilePartition, memBlockCap_iff]
  simp [prefixCap]
  have hv := v.isLt
  omega

/-- Per-pile embedding evaluation, image form (§4.4), right (pile-1): the
right card set of the cut deck is the image of the right position block
under the cut deck. -/
theorem twoPile_obsAlloc_one_card (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (e : Deck N) :
    pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans e)) ⟨1, by decide⟩ =
      (twoPilePartition N m ⟨1, by decide⟩).image ((twoPileSwap N m k hm hk0 hk1).trans e) :=
  obsAlloc_pileCard _ _ _ _

/-- Per-pile embedding evaluation, membership form (§4.4), right (pile-1):
card `x` lands in the right block of the cut deck iff the cut position of
`x` in the cut deck — `D (e.symm x)` — is at least `m`. -/
theorem twoPile_obsAlloc_one_mem (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (e : Deck N) (x : Fin N) :
    x ∈ pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans e)) ⟨1, by decide⟩ ↔
      m ≤ (twoPileSwap N m k hm hk0 hk1 (e.symm x)).val := by
  classical
  have hsymm : ((twoPileSwap N m k hm hk0 hk1).trans e).symm x =
      twoPileSwap N m k hm hk0 hk1 (e.symm x) := by
    rw [Equiv.symm_trans_apply, twoPileSwap_symm_eq]
  unfold pileCard obsAlloc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hsymm]
  rw [pileOwner_iff]
  exact twoPilePartition_mem_one N m hm _


/-- **Card-level left-pile membership (§4.4)**: card `x` lands in the left pile
of the cut deck iff its start-deck position is in the un-moved part of the
left pile (below `m − k`) or in the incoming right prefix (`[m, m + k)`). -/
theorem twoPile_obsAlloc_zero_mem_start (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (e : Deck N) (x : Fin N) :
    x ∈ pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans e)) ⟨0, by decide⟩ ↔
      (e.symm x).val < m - k ∨ (m ≤ (e.symm x).val ∧ (e.symm x).val < m + k) := by
  classical
  rw [twoPile_obsAlloc_zero_mem N m k hm hk0 hk1 e x]
  by_cases ha : m - k ≤ (e.symm x).val ∧ (e.symm x).val < m
  · rw [twoPileSwap_blockA_val N m k hm hk0 hk1 ha]
    omega
  · by_cases hb : m ≤ (e.symm x).val ∧ (e.symm x).val < m + k
    · rw [twoPileSwap_blockB_val N m k hm hk0 hk1 hb]
      omega
    · rw [twoPileSwap_else_val N m k hm hk0 hk1 ⟨ha, hb⟩]
      omega

/-- **Card-level right-pile membership (§4.4)**: card `x` lands in the right
pile of the cut deck iff its start-deck position is in the left suffix being
sent right (`[m − k, m)`) or in the un-moved part of the right pile (at least
`m + k`). -/
theorem twoPile_obsAlloc_one_mem_start (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (e : Deck N) (x : Fin N) :
    x ∈ pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans e)) ⟨1, by decide⟩ ↔
      (m - k ≤ (e.symm x).val ∧ (e.symm x).val < m) ∨ m + k ≤ (e.symm x).val := by
  classical
  rw [twoPile_obsAlloc_one_mem N m k hm hk0 hk1 e x]
  by_cases ha : m - k ≤ (e.symm x).val ∧ (e.symm x).val < m
  · rw [twoPileSwap_blockA_val N m k hm hk0 hk1 ha]
    omega
  · by_cases hb : m ≤ (e.symm x).val ∧ (e.symm x).val < m + k
    · rw [twoPileSwap_blockB_val N m k hm hk0 hk1 hb]
      omega
    · rw [twoPileSwap_else_val N m k hm hk0 hk1 ⟨ha, hb⟩]
      omega


/-- The **left-pile selected pair**: the `[m − k, m)` suffix of the left pile
in the start deck — the cards sent from the left pile to the right by the
cut. -/
def twoPile_leftSelected (N m k : Nat) (_hm : m ≤ N) (_hk0 : k ≤ m) (e : Deck N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter fun x => m - k ≤ (e.symm x).val ∧ (e.symm x).val < m

/-- The **right-pile selected pair**: the `[m, m + k)` prefix of the right
pile in the start deck — the cards sent from the right pile to the left by
the cut. -/
def twoPile_rightSelected (N m k : Nat) (_hm : m ≤ N) (_hk1 : k ≤ N - m) (e : Deck N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter fun x => m ≤ (e.symm x).val ∧ (e.symm x).val < m + k

/-- The **left-pile un-moved block**: the `[0, m − k)` positions of the start
deck — the cards that stay in the left pile. -/
def twoPile_leftUnmoved (N m k : Nat) (_hm : m ≤ N) (_hk0 : k ≤ m) (e : Deck N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter fun x => (e.symm x).val < m - k

/-- The **right-pile un-moved block**: the `[m + k, N)` positions of the start
deck — the cards that stay in the right pile. -/
def twoPile_rightUnmoved (N m k : Nat) (_hm : m ≤ N) (_hk1 : k ≤ N - m) (e : Deck N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter fun x => m + k ≤ (e.symm x).val

/-- **Card-level split of the left pile (§4.4)**: the left pile of the cut
deck is exactly the un-moved left-pile block joined with the incoming
right-pile selected pair. -/
theorem twoPile_obsAlloc_zero_card_start_split (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (e : Deck N) :
    pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans e)) ⟨0, by decide⟩ =
      twoPile_leftUnmoved N m k hm hk0 e ∪ twoPile_rightSelected N m k hm hk1 e := by
  apply Finset.ext
  intro x
  simp only [twoPile_leftUnmoved, twoPile_rightSelected,
    Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact twoPile_obsAlloc_zero_mem_start N m k hm hk0 hk1 e x

/-- **Card-level split of the right pile (§4.4)**: the right pile of the cut
deck is exactly the left-pile selected pair joined with the un-moved
right-pile block. -/
theorem twoPile_obsAlloc_one_card_start_split (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (e : Deck N) :
    pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans e)) ⟨1, by decide⟩ =
      twoPile_leftSelected N m k hm hk0 e ∪ twoPile_rightUnmoved N m k hm hk1 e := by
  apply Finset.ext
  intro x
  simp only [twoPile_leftSelected, twoPile_rightUnmoved,
    Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact twoPile_obsAlloc_one_mem_start N m k hm hk0 hk1 e x


/-- **Selected-pair → allocation relation, pile 0 (§4.4)**: the pile-0 card
set of the cut deck is the start-deck left-pile cards with the left selected
pair removed, joined with the incoming right selected pair — the
positions-to-card-identities map (`e`) followed by the deterministic block
exchange, i.e. the map the product-triangle coupling uses (no injectivity of
the map is required for the upper bound). -/
theorem twoPile_obsAlloc_zero_card_eq_startCards_sdiff_union (N m k : Nat)
    (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (e : Deck N) :
    pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans e)) ⟨0, by decide⟩ =
      ((Finset.univ : Finset (Fin N)).filter fun x => (e.symm x).val < m) \
        twoPile_leftSelected N m k hm hk0 e
      ∪ twoPile_rightSelected N m k hm hk1 e := by
  rw [twoPile_obsAlloc_zero_card_start_split N m k hm hk0 hk1 e]
  apply Finset.ext
  intro x
  simp only [twoPile_leftUnmoved, twoPile_leftSelected, twoPile_rightSelected,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
  omega

/-- **Selected-pair → allocation relation, pile 1 (§4.4)**: the pile-1 card
set of the cut deck is the left selected pair joined with the start-deck
right-pile cards with the right selected pair removed. -/
theorem twoPile_obsAlloc_one_card_eq_selected_union_sdiff (N m k : Nat)
    (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (e : Deck N) :
    pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).trans e)) ⟨1, by decide⟩ =
      twoPile_leftSelected N m k hm hk0 e
      ∪ ((Finset.univ : Finset (Fin N)).filter fun x => m ≤ (e.symm x).val) \
        twoPile_rightSelected N m k hm hk1 e := by
  rw [twoPile_obsAlloc_one_card_start_split N m k hm hk0 hk1 e]
  apply Finset.ext
  intro x
  simp only [twoPile_leftSelected, twoPile_rightUnmoved, twoPile_rightSelected,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
  omega

/-- The left-pile selected pair has exactly `k` cards — the `[m − k, m)`
position block has `k` elements, and `e` is a bijection, hence so is its
image. -/
theorem twoPile_leftSelected_card (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (e : Deck N) :
    (twoPile_leftSelected N m k hm hk0 e).card = k := by
  classical
  have himage : twoPile_leftSelected N m k hm hk0 e =
      ((Finset.univ : Finset (Fin N)).filter (fun y => m - k ≤ y.val ∧ y.val < m)).image e := by
    apply Finset.ext
    intro x
    unfold twoPile_leftSelected
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨e.symm x, hx, Equiv.apply_symm_apply e x⟩
    · rintro ⟨y, hy, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact hy
  rw [himage, Finset.card_image_of_injective _ e.injective]
  have hh : m - k ≤ m ∧ m ≤ N := ⟨by omega, hm⟩
  rw [card_univ_filter_val_interval N (m - k) m hh]
  omega

/-- The right-pile selected pair has exactly `k` cards — the `[m, m + k)`
position block has `k` elements. -/
theorem twoPile_rightSelected_card (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (e : Deck N) :
    (twoPile_rightSelected N m k hm hk1 e).card = k := by
  classical
  have himage : twoPile_rightSelected N m k hm hk1 e =
      ((Finset.univ : Finset (Fin N)).filter (fun y => m ≤ y.val ∧ y.val < m + k)).image e := by
    apply Finset.ext
    intro x
    unfold twoPile_rightSelected
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨e.symm x, hx, Equiv.apply_symm_apply e x⟩
    · rintro ⟨y, hy, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact hy
  rw [himage, Finset.card_image_of_injective _ e.injective]
  have hh : m ≤ m + k ∧ m + k ≤ N := ⟨by omega, by omega⟩
  rw [card_univ_filter_val_interval N m (m + k) hh]
  omega

/-- The un-moved left block has exactly `m − k` cards. -/
theorem twoPile_leftUnmoved_card (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (e : Deck N) :
    (twoPile_leftUnmoved N m k hm hk0 e).card = m - k := by
  classical
  have himage : twoPile_leftUnmoved N m k hm hk0 e =
      ((Finset.univ : Finset (Fin N)).filter (fun y => y.val < m - k)).image e := by
    apply Finset.ext
    intro x
    unfold twoPile_leftUnmoved
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨e.symm x, hx, Equiv.apply_symm_apply e x⟩
    · rintro ⟨y, hy, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact hy
  rw [himage, Finset.card_image_of_injective _ e.injective]
  have hh : m - k ≤ N := by omega
  rw [card_univ_filter_val_lt N (m - k) hh]

/-- The un-moved right block has exactly `N − m − k` cards. -/
theorem twoPile_rightUnmoved_card (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (e : Deck N) :
    (twoPile_rightUnmoved N m k hm hk1 e).card = N - m - k := by
  classical
  have himage : twoPile_rightUnmoved N m k hm hk1 e =
      ((Finset.univ : Finset (Fin N)).filter (fun y => m + k ≤ y.val)).image e := by
    apply Finset.ext
    intro x
    unfold twoPile_rightUnmoved
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨e.symm x, hx, Equiv.apply_symm_apply e x⟩
    · rintro ⟨y, hy, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact hy
  rw [himage, Finset.card_image_of_injective _ e.injective]
  have hh : m + k ≤ N := by omega
  rw [card_univ_filter_val_ge N (m + k) hh]
  omega


/-- **k = 0 endpoint — pile 0 membership (§4.4)**: at the zero cut, pile 0 of
the cut deck is exactly the left-pile cards (positions `[0, m)`). -/
theorem twoPile_obsAlloc_zero_mem_start_k0 (N m : Nat) (hm : m ≤ N) (e : Deck N) (x : Fin N) :
    x ∈ pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m 0 hm (Nat.zero_le m) (Nat.zero_le (N - m))).trans e)) ⟨0, by decide⟩ ↔
      (e.symm x).val < m := by
  rw [twoPile_obsAlloc_zero_mem_start N m 0 hm (Nat.zero_le m) (Nat.zero_le (N - m)) e x]
  simp only [Nat.sub_zero, Nat.add_zero]
  omega

/-- **k = 0 endpoint — pile 1 membership (§4.4)**: at the zero cut, pile 1 of
the cut deck is exactly the right-pile cards (positions `[m, N)`). -/
theorem twoPile_obsAlloc_one_mem_start_k0 (N m : Nat) (hm : m ≤ N) (e : Deck N) (x : Fin N) :
    x ∈ pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m 0 hm (Nat.zero_le m) (Nat.zero_le (N - m))).trans e)) ⟨1, by decide⟩ ↔
      m ≤ (e.symm x).val := by
  rw [twoPile_obsAlloc_one_mem_start N m 0 hm (Nat.zero_le m) (Nat.zero_le (N - m)) e x]
  simp only [Nat.sub_zero, Nat.add_zero]
  omega

/-- **k = 0 endpoint — pile 0 card set (§4.4)**: at the zero cut, pile 0 of the
cut deck is exactly the left-pile cards. -/
theorem twoPile_obsAlloc_zero_card_at_k0 (N m : Nat) (hm : m ≤ N) (e : Deck N) :
    pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m 0 hm (Nat.zero_le m) (Nat.zero_le (N - m))).trans e)) ⟨0, by decide⟩ =
      (Finset.univ : Finset (Fin N)).filter fun x => (e.symm x).val < m := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact twoPile_obsAlloc_zero_mem_start_k0 N m hm e x

/-- **k = 0 endpoint — pile 1 card set (§4.4)**: at the zero cut, pile 1 of the
cut deck is exactly the right-pile cards. -/
theorem twoPile_obsAlloc_one_card_at_k0 (N m : Nat) (hm : m ≤ N) (e : Deck N) :
    pileCard (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m 0 hm (Nat.zero_le m) (Nat.zero_le (N - m))).trans e)) ⟨1, by decide⟩ =
      (Finset.univ : Finset (Fin N)).filter fun x => m ≤ (e.symm x).val := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact twoPile_obsAlloc_one_mem_start_k0 N m hm e x

/-- **k = 0 endpoint — the cut is the identity (§4.4)**: at the zero cut the
observed allocation of the cut deck is exactly the start-deck observed
allocation — the zero-at-endpoints leg of the two-pile coupling. -/
theorem twoPile_obsAlloc_k0_eq (N m : Nat) (hm : m ≤ N) (e : Deck N) :
    obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m 0 hm (Nat.zero_le m) (Nat.zero_le (N - m))).trans e) =
    obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm) e := by
  rw [twoPileSwap_zero_eq_refl, Equiv.refl_trans]

/-- `(0,0)` cell pointwise law: position `v` lies in cell `(0,0)` iff `v.val < m − k`. -/
theorem twoPileSwap_cell_val (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (v : Fin N) :
    (v.val < m ∧ (twoPileSwap N m k hm hk0 hk1 v).val < m) ↔ v.val < m - k := by
  by_cases haz : m - k ≤ v.val ∧ v.val < m
  · rw [twoPileSwap_blockA_val N m k hm hk0 hk1 haz]
    omega
  · by_cases hbz : m ≤ v.val ∧ v.val < m + k
    · rw [twoPileSwap_blockB_val N m k hm hk0 hk1 hbz]
      omega
    · rw [twoPileSwap_else_val N m k hm hk0 hk1 ⟨haz, hbz⟩]
      omega

/-- `(0,1)` cell pointwise law. -/
theorem twoPileSwap_cell_zero_one_val (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (v : Fin N) :
    (v.val < m ∧ (twoPileSwap N m k hm hk0 hk1 v).val ≥ m) ↔ (m - k ≤ v.val ∧ v.val < m) := by
  by_cases haz : m - k ≤ v.val ∧ v.val < m
  · rw [twoPileSwap_blockA_val N m k hm hk0 hk1 haz]
    omega
  · by_cases hbz : m ≤ v.val ∧ v.val < m + k
    · rw [twoPileSwap_blockB_val N m k hm hk0 hk1 hbz]
      omega
    · rw [twoPileSwap_else_val N m k hm hk0 hk1 ⟨haz, hbz⟩]
      omega

/-- `(1,0)` cell pointwise law. -/
theorem twoPileSwap_cell_one_zero_val (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (v : Fin N) :
    (m ≤ v.val ∧ (twoPileSwap N m k hm hk0 hk1 v).val < m) ↔ (m ≤ v.val ∧ v.val < m + k) := by
  by_cases haz : m - k ≤ v.val ∧ v.val < m
  · rw [twoPileSwap_blockA_val N m k hm hk0 hk1 haz]
    omega
  · by_cases hbz : m ≤ v.val ∧ v.val < m + k
    · rw [twoPileSwap_blockB_val N m k hm hk0 hk1 hbz]
      omega
    · rw [twoPileSwap_else_val N m k hm hk0 hk1 ⟨haz, hbz⟩]
      omega

/-- `(1,1)` cell pointwise law. -/
theorem twoPileSwap_cell_one_one_val (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (v : Fin N) :
    (m ≤ v.val ∧ (twoPileSwap N m k hm hk0 hk1 v).val ≥ m) ↔ m + k ≤ v.val := by
  by_cases haz : m - k ≤ v.val ∧ v.val < m
  · rw [twoPileSwap_blockA_val N m k hm hk0 hk1 haz]
    omega
  · by_cases hbz : m ≤ v.val ∧ v.val < m + k
    · rw [twoPileSwap_blockB_val N m k hm hk0 hk1 hbz]
      omega
    · rw [twoPileSwap_else_val N m k hm hk0 hk1 ⟨haz, hbz⟩]
      omega

/-- The `(0,0)` cell of the canonical two-pile swap has size `m − k`. -/
theorem twoPileSwap_cell_zero_zero (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    ((positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPileSwap N m k hm hk0 hk1)) ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩).card = m - k := by
  have hset : ((positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPileSwap N m k hm hk0 hk1)) ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩) =
      (Finset.univ : Finset (Fin N)).filter (fun v => v.val < m - k) := by
    ext v
    simp only [positionCells, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    simp only [pileOwner_iff]
    conv_lhs => rw [twoPilePartition_mem_zero N m hm v]
    conv_lhs => rw [twoPilePartition_mem_zero N m hm ((Equiv.symm (twoPileSwap N m k hm hk0 hk1)) v)]
    rw [twoPileSwap_symm_eq N m k hm hk0 hk1 v]
    exact twoPileSwap_cell_val N m k hm hk0 hk1 v
  have hcard : ((Finset.univ : Finset (Fin N)).filter (fun v => v.val < m - k)).card = m - k :=
    card_univ_filter_val_lt N (m - k) (by omega)
  rw [hset, hcard]

/-- The `(0,1)` cell has size `k`. -/
theorem twoPileSwap_cell_zero_one (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    ((positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPileSwap N m k hm hk0 hk1)) ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩).card = k := by
  have hset : ((positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPileSwap N m k hm hk0 hk1)) ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩) =
      (Finset.univ : Finset (Fin N)).filter (fun v => m - k ≤ v.val ∧ v.val < m) := by
    ext v
    simp only [positionCells, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    simp only [pileOwner_iff]
    conv_lhs => rw [twoPilePartition_mem_zero N m hm v]
    conv_lhs => rw [twoPilePartition_mem_one N m hm ((Equiv.symm (twoPileSwap N m k hm hk0 hk1)) v)]
    rw [twoPileSwap_symm_eq N m k hm hk0 hk1 v]
    exact twoPileSwap_cell_zero_one_val N m k hm hk0 hk1 v
  have hcard : ((Finset.univ : Finset (Fin N)).filter (fun v => m - k ≤ v.val ∧ v.val < m)).card = k := by
    rw [card_univ_filter_val_interval N (m - k) m (by omega)]
    omega
  rw [hset, hcard]

/-- The `(1,0)` cell has size `k`. -/
theorem twoPileSwap_cell_one_zero (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    ((positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPileSwap N m k hm hk0 hk1)) ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩).card = k := by
  have hset : ((positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPileSwap N m k hm hk0 hk1)) ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩) =
      (Finset.univ : Finset (Fin N)).filter (fun v => m ≤ v.val ∧ v.val < m + k) := by
    ext v
    simp only [positionCells, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    simp only [pileOwner_iff]
    conv_lhs => rw [twoPilePartition_mem_one N m hm v]
    conv_lhs => rw [twoPilePartition_mem_zero N m hm ((Equiv.symm (twoPileSwap N m k hm hk0 hk1)) v)]
    rw [twoPileSwap_symm_eq N m k hm hk0 hk1 v]
    exact twoPileSwap_cell_one_zero_val N m k hm hk0 hk1 v
  have hcard : ((Finset.univ : Finset (Fin N)).filter (fun v => m ≤ v.val ∧ v.val < m + k)).card = k := by
    rw [card_univ_filter_val_interval N m (m + k) (by omega)]
    omega
  rw [hset, hcard]

/-- The `(1,1)` cell has size `N − m − k`. -/
theorem twoPileSwap_cell_one_one (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    ((positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPileSwap N m k hm hk0 hk1)) ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩).card = N - m - k := by
  have hset : ((positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPileSwap N m k hm hk0 hk1)) ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩) =
      (Finset.univ : Finset (Fin N)).filter (fun v => m + k ≤ v.val) := by
    ext v
    simp only [positionCells, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    simp only [pileOwner_iff]
    conv_lhs => rw [twoPilePartition_mem_one N m hm v]
    conv_lhs => rw [twoPilePartition_mem_one N m hm ((Equiv.symm (twoPileSwap N m k hm hk0 hk1)) v)]
    rw [twoPileSwap_symm_eq N m k hm hk0 hk1 v]
    exact twoPileSwap_cell_one_one_val N m k hm hk0 hk1 v
  have hcard : ((Finset.univ : Finset (Fin N)).filter (fun v => m + k ≤ v.val)).card = N - m - k := by
    rw [card_univ_filter_val_ge N (m + k) (by omega)]
    omega
  rw [hset, hcard]

/-- The full four-cell table of the canonical two-pile swap:
`[[m − k, k], [k, N − m − k]]`. -/
theorem twoPileSwap_cell_card_table (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    ((positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPileSwap N m k hm hk0 hk1)) ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩).card = m - k ∧
    ((positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPileSwap N m k hm hk0 hk1)) ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩).card = k ∧
    ((positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPileSwap N m k hm hk0 hk1)) ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩).card = k ∧
    ((positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPileSwap N m k hm hk0 hk1)) ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩).card = N - m - k :=
  ⟨twoPileSwap_cell_zero_zero N m k hm hk0 hk1, twoPileSwap_cell_zero_one N m k hm hk0 hk1,
    twoPileSwap_cell_one_zero N m k hm hk0 hk1, twoPileSwap_cell_one_one N m k hm hk0 hk1⟩

/-- The movement table of the canonical two-pile swap **is** `twoPileTable N m k`.

This is the D.5 "canonical D_k" content: `D_k` realizes the two-pile table
`[[m − k, k], [k, N − m − k]]` while swapping the fixed contiguous
`k`-position blocks `[m − k, m)` ↔ `[m, m + k)`. -/
theorem twoPileSwap_movement_table (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    (fun z => (positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPileSwap N m k hm hk0 hk1) z).card) = twoPileTable N m k := by
  funext z
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := z
  have ha2 : a = 0 ∨ a = 1 := by
    have h : a ≤ 1 := by omega
    exact Nat.le_one_iff_eq_zero_or_eq_one.mp h
  have hb2 : b = 0 ∨ b = 1 := by
    have h : b ≤ 1 := by omega
    exact Nat.le_one_iff_eq_zero_or_eq_one.mp h
  rcases ha2 with rfl | rfl
  · rcases hb2 with rfl | rfl
    · simp [twoPileTable]
      exact twoPileSwap_cell_zero_zero N m k hm hk0 hk1
    · simp [twoPileTable]
      exact twoPileSwap_cell_zero_one N m k hm hk0 hk1
  · rcases hb2 with rfl | rfl
    · simp [twoPileTable]
      exact twoPileSwap_cell_one_zero N m k hm hk0 hk1
    · simp [twoPileTable]
      exact twoPileSwap_cell_one_one N m k hm hk0 hk1

/-! ### D.5 — the canonical swap `D_k` as a shell element (concrete instantiations)

The shell is the set of decks whose destination-allocation card cells have the
same sizes as the pullback's position cells.  For the identity start
`d = Equiv.refl` the canonical swap `D_k` is itself a shell element: its card
cells equal its position cells pointwise (`obsAlloc` at `refl` is the
partition's own pile ownership, so only `D.symm` appears in the destination
pile).  This discharges the `x`/`hx` arguments of the two two-pile closed-form
corollaries for the canonical `D_k`.
-/

/-- For the identity start, the card cells of the canonical swap `D_k` equal
its position cells pointwise: `obsAlloc Q _ refl` is the partition's pile
ownership and `D` is symmetric. -/
theorem twoPileSwap_cardCells_eq_positionCells (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (z : Fin 2 × Fin 2) :
    cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (Equiv.refl (Fin N) : Deck N) (twoPilePartition N m)
        (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
          (twoPileSwap N m k hm hk0 hk1)) z =
      positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPileSwap N m k hm hk0 hk1) z := by
  simp only [cardCells, positionCells, obsAlloc, Equiv.refl_symm, Equiv.refl_apply]
  rfl

/-- The canonical swap `D_k` is a shell element for the two-pile partition
with the identity start: its destination card cells have the same sizes as
its position cells. -/
theorem twoPileSwap_mem_shell (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    twoPileSwap N m k hm hk0 hk1 ∈ redistributionShell
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (Equiv.refl (Fin N) : Deck N) (twoPileSwap N m k hm hk0 hk1) := by
  simp only [redistributionShell, Finset.mem_filter, Finset.mem_univ, true_and]
  intro z
  rw [twoPileSwap_cardCells_eq_positionCells N m k hm hk0 hk1 z]

/-- **The two-pile Fisher–Yates mass of the canonical swap `D_k`** (D.5):
the mass of `w_star` at the observed table of the canonical `D_k` over the
identity start is exactly `choose(m,k) · choose(N−m,k) / choose(N,m)` — the
closed form of the w_star law at the two-pile table. -/
theorem twoPile_wStarMass_closed_refl (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Dist.mass (wStarLaw (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (Equiv.refl (Fin N) : Deck N))
      (Shufflemath.GenericQuotient.observe (obsTable (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (Equiv.refl (Fin N) : Deck N))
        (twoPileSwap N m k hm hk0 hk1)) =
      (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat) / (Nat.choose N m : Rat) := by
  exact wStarLaw_twoPile_mass_closed N m k hm hk0 hk1
    (Equiv.refl (Fin N) : Deck N) (twoPileSwap N m k hm hk0 hk1) (twoPileSwap N m k hm hk0 hk1)
    (twoPileSwap_movement_table N m k hm hk0 hk1)
    (twoPileSwap_mem_shell N m k hm hk0 hk1)

/-- **The two-pile fixed-k ideal-TV identity for the canonical swap `D_k`**
(D.5): the ideal row of the deterministic cut `D_k` over the identity start
is at TV exactly `1 - choose(m,k) · choose(N−m,k) / choose(N,m)` from the
full uniform deck — the D.5 one-cut lower bound at fixed `k`, specialized to
the canonical swap. -/
theorem ideal_tv_twoPile_refl (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass
        (Shufflemath.GenericQuotient.observe (obsTable (twoPilePartition N m)
          (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
          (twoPilePartition_isPartition N m hm) (Equiv.refl (Fin N) : Deck N))
          (twoPileSwap N m k hm hk0 hk1)))
        (idealFiberLaw (twoPilePartition N m)
          (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
          (twoPilePartition_isPartition N m hm) (Equiv.refl (Fin N) : Deck N)))
        (GSR.uniformDist (Deck N)) =
      1 - (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat) / (Nat.choose N m : Rat) := by
  exact ideal_tv_twoPileTable_eq_one_sub_closed N m k hm hk0 hk1
    (Equiv.refl (Fin N) : Deck N) (twoPileSwap N m k hm hk0 hk1) (twoPileSwap N m k hm hk0 hk1)
    (twoPileSwap_movement_table N m k hm hk0 hk1)
    (twoPileSwap_mem_shell N m k hm hk0 hk1)

/-- **The two-pile pre-reset membership mass** (D.5, repeated fixed-`k` cuts):
at any destination allocation `A` whose movement cells are the two-pile
table `twoPileTable N m k`, the pre-reset membership mass is exactly
`1 / (choose(m,k) · choose(N−m,k))` — the per-allocation mass of the
fixed-`k` repeated-cut pre-reset law (the doc's standard identity for
repeated fixed-`k` cuts, `prod_z t_z! / prod_i n_i!` in the two-pile case). -/
theorem twoPile_preReset_mass_closed (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (d D : Deck N)
    (A : Allocation N 2 (fun j => (twoPilePartition N m j).card))
    (hCard : ∀ z, (positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) D z).card =
      (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
        (twoPilePartition N m) A z).card)
    (htk : (fun z => (positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) D z).card) = twoPileTable N m k) :
    Dist.mass (precutDestAllocLaw (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d D) A =
      1 / ((Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat)) := by
  rw [precutDestAllocLaw_mass (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d D A hCard]
  have htable : (∏ z : Fin 2 × Fin 2, Nat.factorial ((cardCells
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
        (twoPilePartition N m) A z).card)) =
      Nat.factorial (m - k) * Nat.factorial k * Nat.factorial k * Nat.factorial (N - m - k) := by
    have hz : ∀ z, (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
        (twoPilePartition N m) A z).card = twoPileTable N m k z := by
      intro z
      rw [← hCard z]
      exact congrFun htk z
    have hfact : (∏ z : Fin 2 × Fin 2, Nat.factorial ((cardCells
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
        (twoPilePartition N m) A z).card)) =
        (∏ z : Fin 2 × Fin 2, Nat.factorial (twoPileTable N m k z)) := by
      apply Finset.prod_congr rfl
      intro z _
      congr 1
      exact hz z
    rw [hfact, twoPile_table_prod_fact]
  have hnum : (∏ i : Fin 2, Nat.factorial ((twoPilePartition N m i).card)) =
      Nat.factorial m * Nat.factorial (N - m) := twoPilePartition_prod_n N m hm
  rw [hnum, htable]
  push_cast
  have h1 : (Nat.choose m k : Rat) * (Nat.factorial k : Rat) *
      (Nat.factorial (m - k) : Rat) = Nat.factorial m := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk0
  have h2 : (Nat.choose (N - m) k : Rat) * (Nat.factorial k : Rat) *
      (Nat.factorial (N - m - k) : Rat) = Nat.factorial (N - m) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk1
  have hposA : (Nat.factorial m : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos m)
  have hposB : (Nat.factorial (N - m) : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (N - m))
  have hposF : (Nat.factorial k : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos k)
  have hposM : (Nat.factorial (m - k) : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (m - k))
  have hposK : (Nat.factorial (N - m - k) : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (N - m - k))
  have hposMA : (Nat.factorial (m - k) : Rat) * (Nat.factorial k : Rat) ≠ 0 :=
    mul_ne_zero hposM hposF
  have hposNK : (Nat.factorial (N - m - k) : Rat) * (Nat.factorial k : Rat) ≠ 0 :=
    mul_ne_zero hposK hposF
  have hchooseMk : (Nat.choose m k : Rat) =
      (Nat.factorial m : Rat) / ((Nat.factorial k : Rat) * (Nat.factorial (m - k) : Rat)) := by
    rw [eq_div_iff (mul_ne_zero hposF hposM)]
    linear_combination h1
  have hchooseNK : (Nat.choose (N - m) k : Rat) =
      (Nat.factorial (N - m) : Rat) / ((Nat.factorial k : Rat) * (Nat.factorial (N - m - k) : Rat)) := by
    rw [eq_div_iff (mul_ne_zero hposF hposK)]
    linear_combination h2
  rw [hchooseMk, hchooseNK]
  field_simp




/-- **The fixed-k repeated-cut membership kernel** (D.5): the pre-reset
destination-allocation law, restricted to the k-stratum (the allocations whose
movement cells are the two-pile table `twoPileTable N m k`), is exactly the
uniform law over that stratum — its mass at every stratum allocation is
`1 / |stratum|`, independent of the allocation.  Each stratum allocation
carries pre-reset mass `1 / (choose(m,k) · choose(N−m,k))`
(`twoPile_preReset_mass_closed`); normalizing by the stratum's total mass
leaves the uniform law.  This is the membership kernel that pre-reset induces
in the fixed-k repeated-cut construction; the uniform-subset exchange kernel
(`fixedPairKernel`) is uniform over its range with the same denominator
`choose(m,k) · choose(N−m,k)` (`fixedPairKernel_mass_choose`). -/
theorem twoPile_preReset_stratum_conditioned_mass (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (d D : Deck N)
    (htk : (fun z => (positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) D z).card) = twoPileTable N m k)
    (hs : 0 < ∑ x ∈ Finset.univ.filter (fun B =>
        (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) B z).card) = twoPileTable N m k),
      Dist.mass (precutDestAllocLaw (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d D) x)
    (A : Allocation N 2 (fun j => (twoPilePartition N m j).card))
    (hA : A ∈ Finset.univ.filter (fun B =>
        (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) B z).card) = twoPileTable N m k)) :
    Dist.mass (conditionedLaw (precutDestAllocLaw (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) d D)
        (Finset.univ.filter (fun B =>
          (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
            (twoPilePartition N m) B z).card) = twoPileTable N m k)) hs) A =
      1 / (((Finset.univ.filter (fun B =>
          (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
            (twoPilePartition N m) B z).card) = twoPileTable N m k)).card) : Rat) := by
  classical
  have hMpos : (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat) ≠ 0 := by
    have h1 : (Nat.choose m k : Rat) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hk0)
    have h2 : (Nat.choose (N - m) k : Rat) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hk1)
    exact mul_ne_zero h1 h2
  -- the mass of every stratum allocation
  have hmass : ∀ x ∈ Finset.univ.filter (fun B =>
        (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) B z).card) = twoPileTable N m k),
      Dist.mass (precutDestAllocLaw (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d D) x =
        1 / ((Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hCard : ∀ z, (positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) D z).card =
        (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) x z).card := by
      intro z
      have hz1 : (positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
          (twoPilePartition N m) (twoPilePartition_isPartition N m hm) D z).card =
          twoPileTable N m k z := congrFun htk z
      have hz2 : (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) x z).card = twoPileTable N m k z := congrFun hx z
      exact hz1.trans hz2.symm
    exact twoPile_preReset_mass_closed N m k hm hk0 hk1 d D x hCard htk
  -- the stratum total mass
  have hsum : (∑ x ∈ Finset.univ.filter (fun B =>
        (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) B z).card) = twoPileTable N m k),
      Dist.mass (precutDestAllocLaw (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d D) x) =
      (((Finset.univ.filter (fun B =>
        (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) B z).card) = twoPileTable N m k)).card) : Rat) /
        ((Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat)) := by
    have hfun : (∑ x ∈ Finset.univ.filter (fun B =>
        (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) B z).card) = twoPileTable N m k),
        Dist.mass (precutDestAllocLaw (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
          (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d D) x) =
        ∑ x ∈ Finset.univ.filter (fun B =>
        (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) B z).card) = twoPileTable N m k),
        (1 / ((Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat)) : Rat) :=
      Finset.sum_congr rfl (fun x hx => hmass x hx)
    rw [hfun, Finset.sum_const, nsmul_eq_mul]
    norm_cast
    -- RHS: (card : Rat) / M
    field_simp
  -- the stratum is nonempty in mass (from `hs`)
  have hcard_pos : (((Finset.univ.filter (fun B =>
        (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) B z).card) = twoPileTable N m k)).card) : Rat) ≠ 0 := by
    by_contra hc
    rw [hsum, hc] at hs
    simp at hs
  -- the rest
  rw [conditionedLaw_mass]
  rw [ite_eq_left hA]
  rw [hmass A hA, hsum]
  exact div_div_div_cancel_right₀ hMpos _ _


/-- **The fixed-`k` stratum-conditioned pre-reset law is the uniform law over
the stratum** (D.5, the membership kernel of the fixed-`k` repeated-cut
construction): the pre-reset destination-allocation law restricted to the
`k`-stratum is exactly the uniform law over that stratum, as a genuine `Dist`
equality — per-allocation mass `1 / |stratum|` at every stratum allocation, zero
outside it.  This is the kernel identity behind the fixed-`k` repeated-cut
construction (landed as the mass formula in `twoPile_preReset_stratum_conditioned_mass`);
it agrees on the stratum's support with the uniform-subset exchange kernel
(`fixedPairKernel`, uniform over its range with the same denominator
`choose(m,k) · choose(N−m,k)`). -/
theorem twoPile_preReset_stratum_conditioned_eq_uniformOverStratum (N m k : Nat)
    [Nonempty (Allocation N 2 fun j => (twoPilePartition N m j).card)]
    (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (d D : Deck N)
    (htk : (fun z => (positionCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) D z).card) = twoPileTable N m k)
    (hs : 0 < ∑ x ∈ Finset.univ.filter (fun B =>
        (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) B z).card) = twoPileTable N m k),
      Dist.mass (precutDestAllocLaw (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d D) x)
    (hsU : 0 < ∑ x ∈ Finset.univ.filter (fun B =>
        (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) B z).card) = twoPileTable N m k),
      Dist.mass (GSR.uniformDist (Allocation N 2 (fun j => (twoPilePartition N m j).card))) x) :
    conditionedLaw (precutDestAllocLaw (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d D)
      (Finset.univ.filter (fun B =>
        (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) B z).card) = twoPileTable N m k)) hs =
      conditionedLaw (GSR.uniformDist (Allocation N 2 (fun j => (twoPilePartition N m j).card)))
        (Finset.univ.filter (fun B =>
          (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
            (twoPilePartition N m) B z).card) = twoPileTable N m k)) hsU := by
  ext x
  change Dist.mass (conditionedLaw (precutDestAllocLaw (twoPilePartition N m)
      (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
      (twoPilePartition_isPartition N m hm) d D)
      (Finset.univ.filter (fun B =>
        (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
          (twoPilePartition N m) B z).card) = twoPileTable N m k)) hs) x =
    Dist.mass (conditionedLaw (GSR.uniformDist (Allocation N 2
        (fun j => (twoPilePartition N m j).card)))
        (Finset.univ.filter (fun B =>
          (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
            (twoPilePartition N m) B z).card) = twoPileTable N m k)) hsU) x
  rw [conditionedLaw_mass, conditionedLaw_mass]
  by_cases hxB : x ∈ Finset.univ.filter (fun B =>
      (fun z => (cardCells (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d
        (twoPilePartition N m) B z).card) = twoPileTable N m k)
  · rw [ite_eq_left hxB, ite_eq_left hxB]
    have hmass := twoPile_preReset_stratum_conditioned_mass N m k hm hk0 hk1 d D htk hs x hxB
    rw [conditionedLaw_mass, ite_eq_left hxB] at hmass
    rw [hmass]
    rw [GSR.mass_uniformDist x]
    simp only [GSR.mass_uniformDist, Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : (Fintype.card (Allocation N 2 (fun j => (twoPilePartition N m j).card)) : Rat) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp
  · rw [ite_eq_right hxB, ite_eq_right hxB]



/-! ### The two-pile characterization (D.5)

With source and destination both equal-capacity piles (`m` and `N−m`), the four
cells of the observed table are determined by the (1, 0) cell. -/

/-- The two cells of a fixed source row partition the source-`i` card set. -/
theorem twoPile_obsTable_row_sum (N m : Nat) (hm : m ≤ N) (d x : Deck N) (i : Fin 2) :
    (∑ j : Fin 2, obsTable (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d x (i, j)) =
      (twoPilePartition N m i).card := by
  classical
  have hP := twoPilePartition_isPartition N m hm
  simp only [obsTable]
  have hdisj : (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint
      (fun j => cardCells (twoPilePartition N m) hP d (twoPilePartition N m)
        (obsAlloc (twoPilePartition N m) hP x) (i, j)) := by
    intro a _ b _ hab
    change Disjoint (cardCells (twoPilePartition N m) hP d (twoPilePartition N m)
        (obsAlloc (twoPilePartition N m) hP x) (i, a))
      (cardCells (twoPilePartition N m) hP d (twoPilePartition N m)
        (obsAlloc (twoPilePartition N m) hP x) (i, b))
    rw [Finset.disjoint_iff_ne]
    intro v hvA w hvB
    by_contra heq
    simp only [cardCells, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hvA hvB
    have hdest : a = b := by
      have h1 : (obsAlloc (twoPilePartition N m) hP x).val v = a := hvA.2
      have h2 : (obsAlloc (twoPilePartition N m) hP x).val w = b := hvB.2
      rw [heq] at h1
      exact h1.symm.trans h2
    exact hab hdest
  have hcell_union : Finset.biUnion (Finset.univ : Finset (Fin 2))
      (fun j => cardCells (twoPilePartition N m) hP d (twoPilePartition N m)
        (obsAlloc (twoPilePartition N m) hP x) (i, j)) =
    Finset.univ.filter (fun v => ((obsAlloc (twoPilePartition N m) hP d).val v) = i) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cardCells,
      Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨j, ⟨hsrc, _⟩⟩
      exact hsrc
    · intro hv
      exact ⟨(obsAlloc (twoPilePartition N m) hP x).val v, ⟨hv, rfl⟩⟩
  have hsum : (∑ j : Fin 2, (cardCells (twoPilePartition N m) hP d (twoPilePartition N m)
        (obsAlloc (twoPilePartition N m) hP x) (i, j)).card) =
      (Finset.univ.filter (fun v => ((obsAlloc (twoPilePartition N m) hP d).val v) = i)).card := by
    rw [← hcell_union]
    rw [Finset.card_biUnion hdisj]
  exact hsum.trans (Allocation.pileCard (obsAlloc (twoPilePartition N m) hP d) i)

/-- The two cells of a fixed destination column partition the destination-`j`
card set. -/
theorem twoPile_obsTable_col_sum (N m : Nat) (hm : m ≤ N) (d x : Deck N) (j : Fin 2) :
    (∑ i : Fin 2, obsTable (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d x (i, j)) =
      (twoPilePartition N m j).card := by
  classical
  have hP := twoPilePartition_isPartition N m hm
  simp only [obsTable]
  have hdisj : (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint
      (fun i => cardCells (twoPilePartition N m) hP d (twoPilePartition N m)
        (obsAlloc (twoPilePartition N m) hP x) (i, j)) := by
    intro a _ b _ hab
    change Disjoint (cardCells (twoPilePartition N m) hP d (twoPilePartition N m)
        (obsAlloc (twoPilePartition N m) hP x) (a, j))
      (cardCells (twoPilePartition N m) hP d (twoPilePartition N m)
        (obsAlloc (twoPilePartition N m) hP x) (b, j))
    rw [Finset.disjoint_iff_ne]
    intro v hvA w hvB
    by_contra heq
    simp only [cardCells, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hvA hvB
    have hdest : a = b := by
      have h1 : (obsAlloc (twoPilePartition N m) hP d).val v = a := hvA.1
      have h2 : (obsAlloc (twoPilePartition N m) hP d).val w = b := hvB.1
      rw [heq] at h1
      exact h1.symm.trans h2
    exact hab hdest
  have hcell_union : Finset.biUnion (Finset.univ : Finset (Fin 2))
      (fun i => cardCells (twoPilePartition N m) hP d (twoPilePartition N m)
        (obsAlloc (twoPilePartition N m) hP x) (i, j)) =
    Finset.univ.filter (fun v => ((obsAlloc (twoPilePartition N m) hP x).val v) = j) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cardCells,
      Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, ⟨_, hd⟩⟩
      exact hd
    · intro hd
      exact ⟨(obsAlloc (twoPilePartition N m) hP d).val v, ⟨rfl, hd⟩⟩
  have hsum : (∑ i : Fin 2, (cardCells (twoPilePartition N m) hP d (twoPilePartition N m)
        (obsAlloc (twoPilePartition N m) hP x) (i, j)).card) =
      (Finset.univ.filter (fun v => ((obsAlloc (twoPilePartition N m) hP x).val v) = j)).card := by
    rw [← hcell_union]
    rw [Finset.card_biUnion hdisj]
  exact hsum.trans (Allocation.pileCard (obsAlloc (twoPilePartition N m) hP x) j)

/-- **The two-pile table characterization** — the observed two-pile table is
determined by its (1, 0) cell. -/
theorem twoPile_obsTable_eq (N m : Nat) (hm : m ≤ N) (d x : Deck N) :
    obsTable (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d x =
      twoPileTable N m ((obsTable (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
          (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d x ((1 : Fin 2), (0 : Fin 2)))) := by
  have hP := twoPilePartition_isPartition N m hm
  have hcard0 : (twoPilePartition N m (0 : Fin 2)).card = m := twoPilePartition_card N m hm _
  have hcard1 : (twoPilePartition N m (1 : Fin 2)).card = N - m := twoPilePartition_card N m hm _
  have hrow0 := twoPile_obsTable_row_sum N m hm d x (0 : Fin 2)
  have hrow1 := twoPile_obsTable_row_sum N m hm d x (1 : Fin 2)
  have hcol0 := twoPile_obsTable_col_sum N m hm d x (0 : Fin 2)
  have hcol1 := twoPile_obsTable_col_sum N m hm d x (1 : Fin 2)
  rw [hcard0] at hrow0 hcol0
  rw [hcard1] at hrow1 hcol1
  rw [Fin.sum_univ_two] at hrow0 hrow1 hcol0 hcol1
  have ht00 : obsTable (twoPilePartition N m) hP (twoPilePartition N m) hP d x ((0 : Fin 2), (0 : Fin 2)) =
      m - obsTable (twoPilePartition N m) hP (twoPilePartition N m) hP d x ((1 : Fin 2), (0 : Fin 2)) := by
    omega
  have ht01 : obsTable (twoPilePartition N m) hP (twoPilePartition N m) hP d x ((0 : Fin 2), (1 : Fin 2)) =
      obsTable (twoPilePartition N m) hP (twoPilePartition N m) hP d x ((1 : Fin 2), (0 : Fin 2)) := by
    omega
  have ht11 : obsTable (twoPilePartition N m) hP (twoPilePartition N m) hP d x ((1 : Fin 2), (1 : Fin 2)) =
      N - m - obsTable (twoPilePartition N m) hP (twoPilePartition N m) hP d x ((1 : Fin 2), (0 : Fin 2)) := by
    omega
  funext z
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := z
  have ha2 : a = 0 ∨ a = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega)
  have hb2 : b = 0 ∨ b = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega)
  rcases ha2 with rfl | rfl
  · rcases hb2 with rfl | rfl
    · simp only [twoPileTable]
      exact ht00
    · simp only [twoPileTable]
      exact ht01
  · rcases hb2 with rfl | rfl
    · simp only [twoPileTable]
      exact rfl
    · simp only [twoPileTable]
      exact ht11



/-- **The deck-level two-pile closed form** (D.5): the mass of `w_star` at the
observed table of *any* deck `x` is the closed form at `k = t_{1,0}(x)` — the
observed table is `twoPileTable N m k` by the characterization, so the mass is
the Fisher–Yates formula at that table. Uses the canonical `D_k` shell as the
carrier of the shell-membership argument. -/
theorem twoPile_wStarMass_obs (N m : Nat) (hm : m ≤ N) (d x : Deck N) (k : Nat)
    (hk : (obsTable (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d x)
        ((1 : Fin 2), (0 : Fin 2)) = k) :
    Dist.mass (wStarLaw (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
        (twoPilePartition N m) (twoPilePartition_isPartition N m hm) d)
      (Shufflemath.GenericQuotient.observe (obsTable (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) d) x) =
    (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat) / (Nat.choose N m : Rat) := by
  classical
  have hP := twoPilePartition_isPartition N m hm
  have ht := twoPile_obsTable_eq N m hm d x
  have hcol0 := twoPile_obsTable_col_sum N m hm d x (0 : Fin 2)
  have hrow1 := twoPile_obsTable_row_sum N m hm d x (1 : Fin 2)
  rw [twoPilePartition_card N m hm] at hcol0 hrow1
  rw [Fin.sum_univ_two] at hcol0 hrow1
  simp at hcol0 hrow1
  have hk0 : k ≤ m := by omega
  have hk1 : k ≤ N - m := by omega
  have hshell : x ∈ redistributionShell (twoPilePartition N m) hP
      (twoPilePartition N m) hP d (twoPileSwap N m k hm hk0 hk1) := by
    rw [shell_eq_filter_obsTable]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [twoPileSwap_movement_table N m k hm hk0 hk1]
    rw [hk] at ht
    exact ht
  have hPcard : (∏ i : Fin 2, Nat.factorial ((twoPilePartition N m i).card)) =
      Nat.factorial m * Nat.factorial (N - m) := twoPilePartition_prod_n N m hm
  have hreal : (∏ z : Fin 2 × Fin 2, Nat.factorial ((positionCells
        (twoPilePartition N m) hP (twoPilePartition N m) hP (twoPileSwap N m k hm hk0 hk1) z).card)) =
      (∏ z : Fin 2 × Fin 2, Nat.factorial (twoPileTable N m k z)) := by
    apply Finset.prod_congr rfl
    intro z _
    congr 1
    exact congrFun (twoPileSwap_movement_table N m k hm hk0 hk1) z
  rw [wStarLaw_mass_shell (twoPilePartition N m) hP (twoPilePartition N m) hP d
    (twoPileSwap N m k hm hk0 hk1) x hshell]
  rw [hreal, twoPile_table_prod_fact N m k, hPcard]
  push_cast
  exact twoPile_wStarMass_closed N m k hm hk0 hk1


/-! ### The two-pile random-size cut (D.5 headline)

Sampling `k` according to the Fisher–Yates law
`w_star(k) = choose(m,k) · choose(N−m,k) / choose(N,m)` makes the ideal row of
the one-cut redistribution schedule exactly the uniform deck law — the
two-pile specialization of `ideal_apply_wStarLaw`, i.e. the random-size cut
of the D.5 target. -/

/-- **The two-pile random-size cut** (D.5): the ideal row of the
redistribution schedule with `k ~ w_star` (the `k`-sampled-according-to-
`w_star` cut) is exactly the uniform deck law — the ideal error of the one-cut
protocol vanishes when `k ~ w_star`. Two-pile specialization of
`ideal_apply_wStarLaw`. -/
theorem twoPile_randomSizeCut_ideal_apply (N m : Nat) (hm : m ≤ N) (d : Deck N) :
    FiniteKernel.apply (wStarLaw (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) d)
      (idealFiberLaw (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) d) =
    GSR.uniformDist (Deck N) :=
  ideal_apply_wStarLaw (twoPilePartition N m)
    (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
    (twoPilePartition_isPartition N m hm) d

/-- **The two-pile random-size cut — the identity start** (D.5): the specialization
to the canonical `refl` start, the concrete form used by the D.6 constructive
representatives. -/
theorem twoPile_randomSizeCut_ideal_apply_refl (N m : Nat) (hm : m ≤ N) :
    FiniteKernel.apply (wStarLaw (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm)
        (Equiv.refl (Fin N) : Deck N))
      (idealFiberLaw (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
        (twoPilePartition_isPartition N m hm)
        (Equiv.refl (Fin N) : Deck N)) =
    GSR.uniformDist (Deck N) :=
  ideal_apply_wStarLaw (twoPilePartition N m)
    (twoPilePartition_isPartition N m hm) (twoPilePartition N m)
    (twoPilePartition_isPartition N m hm) (Equiv.refl (Fin N) : Deck N)

/-! ### The two-pile k-indexed carrier normalization (D.5, k-indexed carrier)

The two-pile Fisher–Yates law over the `k`-indexed carrier
(`range (min m (N - m) + 1)`, i.e. the `k ≤ min m (N - m)` values) has the
closed-form masses `choose(m,k) · choose(N−m,k) / choose(N,m)` (landed as
`twoPile_wStarMass_closed` / `wStarLaw_twoPile_mass_closed`).  Its
normalization — the sum over the carrier of those masses is `1` — is the
Vandermonde identity over the two-pile equal-capacities configuration, and is
the weighted-mixture leg of the k-indexed random-size cut: the mixture
`Σ_k w_star(k) · (fixed-k cut kernel)` is a genuine law whose ideal row is the
uniform deck (`twoPile_randomSizeCut_ideal_apply`). -/

/-- **The two-pile carrier normalization, Nat level** (D.5, k-indexed carrier):
the sum over the valid `k` values of `choose(m,k) · choose(N−m,k)` is exactly
`choose(N,m)` — the Vandermonde identity at the two-pile equal-capacities
configuration. -/
theorem twoPile_choose_carrier_sum_nat (N m : Nat) (hm : m ≤ N) :
    ∑ k ∈ Finset.range (min m (N - m) + 1),
      Nat.choose m k * Nat.choose (N - m) k = Nat.choose N m := by
  have hsubset : Finset.range (min m (N - m) + 1) ⊆ Finset.range (m + 1) :=
    (Finset.range_subset_range).mpr (by omega)
  have hvanish : ∀ i ∈ Finset.range (m + 1), i ∉ Finset.range (min m (N - m) + 1) →
      Nat.choose m i * Nat.choose (N - m) i = 0 := by
    intro i hi1 hi2
    have hle : i ≤ m := by
      have := Finset.mem_range.mp hi1
      omega
    have hmin : min m (N - m) < i := by
      by_contra hc
      exact hi2 (by simp only [Finset.mem_range]; omega)
    by_cases hcase : N - m < m
    · have hmin' : min m (N - m) = N - m := min_eq_right (by omega)
      have hzero : Nat.choose (N - m) i = 0 :=
        Nat.choose_eq_zero_of_lt (hmin' ▸ hmin)
      rw [hzero, mul_zero]
    · have hmin' : min m (N - m) = m := min_eq_left (by omega)
      have hzero : Nat.choose m i = 0 :=
        Nat.choose_eq_zero_of_lt (hmin' ▸ hmin)
      rw [hzero, zero_mul]
  have htrim : (∑ k ∈ Finset.range (min m (N - m) + 1),
      Nat.choose m k * Nat.choose (N - m) k) =
      ∑ i ∈ Finset.range (m + 1),
        Nat.choose m i * Nat.choose (N - m) i :=
    Finset.sum_subset hsubset (fun i hmem hn => hvanish i hmem hn)
  have hvandermonde : ∑ i ∈ Finset.range (m + 1),
        Nat.choose m i * Nat.choose (N - m) i = Nat.choose N m := by
    have hN : N = m + (N - m) := by omega
    have hv := Nat.add_choose_eq m (N - m) m
    rw [← hN] at hv
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => Nat.choose m a * Nat.choose (N - m) b) m] at hv
    -- hv : N.choose m = ∑ k ∈ range (m+1), choose m k * choose (N - m) (m - k)
    have hsub : (∑ i ∈ Finset.range (m + 1),
        Nat.choose m i * Nat.choose (N - m) i) =
        ∑ k ∈ Finset.range (m + 1),
          Nat.choose m k * Nat.choose (N - m) (m - k) := by
      apply Finset.sum_bij (fun i _ => m - i)
      · intro i hi
        have h1 : i < m + 1 := Finset.mem_range.mp hi
        simp only [Finset.mem_range]
        omega
      · intro i hi j hj hij
        have h1 : i < m + 1 := Finset.mem_range.mp hi
        have h2 : j < m + 1 := Finset.mem_range.mp hj
        omega
      · intro j hj
        have h2 : j < m + 1 := Finset.mem_range.mp hj
        have h2' : j ≤ m := by omega
        refine ⟨m - j, ?_, ?_⟩
        · simp only [Finset.mem_range]
          omega
        · rw [Nat.sub_sub_self h2']
      · intro i hi
        have h1 : i < m + 1 := Finset.mem_range.mp hi
        have h2 : i ≤ m := by omega
        rw [Nat.choose_symm (n := m) (k := i) h2, Nat.sub_sub_self h2]
    rw [← hsub] at hv
    exact hv.symm
  rw [htrim, hvandermonde]

/-- **The two-pile carrier normalization** (D.5, k-indexed carrier): the sum
over the valid `k` values of the closed-form Fisher–Yates masses
`choose(m,k) · choose(N−m,k) / choose(N,m)` is exactly `1` — the weighted-mixture
normalization of the k-indexed random-size cut over the two-pile
equal-capacities configuration. -/
theorem twoPile_choose_carrier_sum (N m : Nat) (hm : m ≤ N) :
    (∑ k ∈ Finset.range (min m (N - m) + 1),
      (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat) / (Nat.choose N m : Rat)) = 1 := by
  have hchoose : (Nat.choose N m : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hm)
  have hsumNat : ∑ k ∈ Finset.range (min m (N - m) + 1),
        (Nat.choose m k * Nat.choose (N - m) k : Nat) = Nat.choose N m :=
    twoPile_choose_carrier_sum_nat N m hm
  have hcast : (∑ k ∈ Finset.range (min m (N - m) + 1),
        (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat)) =
        ↑(∑ k ∈ Finset.range (min m (N - m) + 1),
          (Nat.choose m k * Nat.choose (N - m) k : Nat)) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.cast_mul]
  have hsumRat : (∑ k ∈ Finset.range (min m (N - m) + 1),
        (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat)) = (Nat.choose N m : Rat) := by
    have h1 := congrArg (fun x : Nat => (x : Rat)) hsumNat
    rw [hcast]
    exact h1
  have hdiv : (∑ k ∈ Finset.range (min m (N - m) + 1),
        (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat) / (Nat.choose N m : Rat)) =
      (∑ k ∈ Finset.range (min m (N - m) + 1),
        (Nat.choose m k : Rat) * (Nat.choose (N - m) k : Rat)) / (Nat.choose N m : Rat) := by
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
  rw [hdiv, hsumRat, div_self hchoose]

/-! ### The finite pre/post triangle upper bound (D.4)

The finite schedule `F_P ; D ; F_Q` — a finite pre-reset kernel, the
deterministic cut, a finite post-reset kernel — started at a deterministic
start, compared to the ideal composed law (source/destination fiber laws,
the same cut) and then to the uniform deck.  The triangle inequality gives
`TV(actual, U) ≤ δ_P + δ_Q + TV(ideal, U)`, with `TV(ideal, U) = 1 -
w_star(T)` for the identity start (`postResetLaw_eq_idealFiberLaw_refl` +
`ideal_tv_pointMass_eq_one_sub_wStarMass`), capped at 1. -/

/-- The finite actual composed law (the allocation-level `F_P ; D ; F_Q`):
the pre-cut source allocation is mapped through the finite pre-reset kernel,
the deterministic cut is applied, the destination observation classifies the
output, and the finite post-reset kernel is applied to the result. -/
noncomputable def finiteActualLaw (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N)
    (F_P : FiniteKernel (Allocation N p (fun i => (P i).card)) (Deck N))
    (F_Q : FiniteKernel (Allocation N q (fun j => (Q j).card)) (Deck N)) :
    Dist (Deck N) :=
  FiniteKernel.apply
    ((F_P (obsAlloc P hP d)).map
      (fun e => obsAlloc Q hQ (D.trans e)))
    F_Q

/-- **The pre/post triangle upper bound (D.4)**: for any finite pre-reset
kernel `F_P` within row error `δP` of the source fiber law and any finite
post-reset kernel `F_Q` within row error `δQ` of the destination fiber law,
the actual composed law started at `d` is at TV at most `δP + δQ +
TV(ideal, U)` from the uniform deck.  The ideal leg is carried as a
hypothesis — the identity-start corollary instantiates it with
`1 - w_star(T)`. -/
theorem tv_finiteActual_le_ideal_add_budgets
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N)
    (F_P : FiniteKernel (Allocation N p (fun i => (P i).card)) (Deck N))
    (F_Q : FiniteKernel (Allocation N q (fun j => (Q j).card)) (Deck N))
    (δP δQ : Rat) (H : Rat)
    (hP_bound : ∀ a, Dist.tv (F_P a)
      (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
        (obsAlloc_surj P hP) a) ≤ δP)
    (hQ_bound : ∀ a, Dist.tv (F_Q a)
      (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc Q hQ)
        (obsAlloc_surj Q hQ) a) ≤ δQ)
    (hIdeal : Dist.tv (postResetLaw P hP Q hQ d D) (GSR.uniformDist (Deck N)) ≤ H) :
    Dist.tv (finiteActualLaw P hP Q hQ d D F_P F_Q) (GSR.uniformDist (Deck N)) ≤
      δP + δQ + H := by
  have hstep : Dist.tv (finiteActualLaw P hP Q hQ d D F_P F_Q)
      (postResetLaw P hP Q hQ d D) ≤ δP + δQ := by
    haveI : Nonempty (Allocation N q fun j => (Q j).card) :=
      ⟨obsAlloc Q hQ (Equiv.refl (Fin N))⟩
    have hleg1 : Dist.tv ((F_P (obsAlloc P hP d)).map (fun e => obsAlloc Q hQ (D.trans e)))
          ((Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
            (obsAlloc_surj P hP) (obsAlloc P hP d)).map
          (fun e => obsAlloc Q hQ (D.trans e))) ≤ δP :=
      le_trans (Dist.tv_map_contraction _ _ (fun e => obsAlloc Q hQ (D.trans e)))
        (hP_bound (obsAlloc P hP d))
    have hleg2 : Dist.tv (FiniteKernel.apply ((F_P (obsAlloc P hP d)).map
          (fun e => obsAlloc Q hQ (D.trans e))) F_Q)
          (FiniteKernel.apply ((Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
            (obsAlloc_surj P hP) (obsAlloc P hP d)).map
          (fun e => obsAlloc Q hQ (D.trans e))) F_Q) ≤ δP :=
      le_trans (Dist.kernel_contraction F_Q _ _) hleg1
    have hleg3 : Dist.tv (FiniteKernel.apply ((Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
          (obsAlloc_surj P hP) (obsAlloc P hP d)).map
          (fun e => obsAlloc Q hQ (D.trans e))) F_Q)
          (postResetLaw P hP Q hQ d D) ≤ δQ :=
      apply_tv_of_row_bound F_Q
        (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc Q hQ) (obsAlloc_surj Q hQ))
        ((Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
          (obsAlloc_surj P hP) (obsAlloc P hP d)).map
          (fun e => obsAlloc Q hQ (D.trans e)))
        δQ (fun a => hQ_bound a)
    calc Dist.tv (finiteActualLaw P hP Q hQ d D F_P F_Q)
            (postResetLaw P hP Q hQ d D)
        ≤ Dist.tv (FiniteKernel.apply ((F_P (obsAlloc P hP d)).map
              (fun e => obsAlloc Q hQ (D.trans e))) F_Q)
            (FiniteKernel.apply ((Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
              (obsAlloc_surj P hP) (obsAlloc P hP d)).map
              (fun e => obsAlloc Q hQ (D.trans e))) F_Q)
            + Dist.tv (FiniteKernel.apply ((Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
              (obsAlloc_surj P hP) (obsAlloc P hP d)).map
              (fun e => obsAlloc Q hQ (D.trans e))) F_Q)
              (postResetLaw P hP Q hQ d D) :=
          Dist.tv_triangle _ _ _
      _ ≤ δP + δQ := add_le_add hleg2 hleg3
  exact le_trans (Dist.tv_triangle _ _ _) (add_le_add hstep hIdeal)


/-! ### The actual Deck→Deck finite pre/post law (§3.2 — L2d finite pre/post)

The allocation-conditioned `finiteActualLaw` above is a **surrogate**: its
pre/post kernels act on the discrete allocation space, not the deck.  The
actual finite pre/post protocol — the one the operational certificate is
about — acts on the full deck: an actual pre-reset kernel `F_P` (e.g. an
ordered local riffle), the deterministic cut `D`, and an actual post-reset
kernel `F_Q`.  This is an honest Deck→Deck composition — no fiber law is
applied — with its own triangle bound against the uniform deck.  The ideal
side is `H_P ; D ; H_Q` — the source fiber law, the cut, and the destination
fiber law. -/

/-- The source ideal reset kernel for an arbitrary partition: from any deck,
apply the uniform source-fiber law at that deck's source allocation.  This is
the Deck→Deck analogue of the allocation-level `fiberLaw (obsAlloc P hP)`. -/
noncomputable def sourceIdealResetKernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    FiniteKernel (Deck N) (Deck N) :=
  fun e => Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
    (obsAlloc_surj P hP) (obsAlloc P hP e)

/-- The destination ideal reset kernel for an arbitrary partition: from any
deck, apply the uniform destination-fiber law at that deck's destination
allocation. -/
noncomputable def destIdealResetKernel (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) :
    FiniteKernel (Deck N) (Deck N) :=
  fun e => Shufflemath.FiberDisintegration.fiberLaw (obsAlloc Q hQ)
    (obsAlloc_surj Q hQ) (obsAlloc Q hQ e)

/-- The actual Deck→Deck finite pre/post law (§3.2): the finite pre-reset
kernel `F_P`, the deterministic cut `D`, and the finite post-reset kernel
`F_Q`, starting from a deterministic deck `d`.  No ideal fiber law is applied. -/
noncomputable def actualFinitePrePostLaw (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N)
    (F_P : FiniteKernel (Deck N) (Deck N))
    (F_Q : FiniteKernel (Deck N) (Deck N)) :
    Dist (Deck N) :=
  FiniteKernel.apply
    ((FiniteKernel.apply (Dist.pointMass d) F_P).map
      (fun e => D.trans e))
    F_Q

/-- The actual ideal composed law `H_P ; D ; H_Q` — the source fiber law at
the start deck, the deterministic cut, and the destination fiber law — the
Deck→Deck analogue of the allocation-level `postResetLaw`. -/
noncomputable def actualFiniteIdealLaw (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) :
    Dist (Deck N) :=
  FiniteKernel.apply
    ((FiniteKernel.apply (Dist.pointMass d) (sourceIdealResetKernel P hP)).map
      (fun e => D.trans e))
    (destIdealResetKernel Q hQ)

/-- **The actual Deck→Deck finite pre/post triangle bound** (§3.2): for any
finite pre-reset kernel `F_P` within row error `δP` of the source ideal fiber
law and any finite post-reset kernel `F_Q` within row error `δQ` of the
destination ideal fiber law, the actual composed law started at `d` is at TV
at most `δP + δQ + TV(ideal, U)` from the uniform deck.  The ideal leg is
carried as a hypothesis — the same discipline as the allocation-level
`tv_finiteActual_le_ideal_add_budgets`. -/
theorem tv_actualFinitePrePost_le_ideal_add_budgets
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N)
    (F_P : FiniteKernel (Deck N) (Deck N))
    (F_Q : FiniteKernel (Deck N) (Deck N))
    (δP δQ : Rat) (H : Rat)
    (hP_bound : ∀ e, Dist.tv (F_P e) (sourceIdealResetKernel P hP e) ≤ δP)
    (hQ_bound : ∀ e, Dist.tv (F_Q e) (destIdealResetKernel Q hQ e) ≤ δQ)
    (hIdeal : Dist.tv (actualFiniteIdealLaw P hP Q hQ d D)
      (GSR.uniformDist (Deck N)) ≤ H) :
    Dist.tv (actualFinitePrePostLaw P hP Q hQ d D F_P F_Q)
      (GSR.uniformDist (Deck N)) ≤ δP + δQ + H := by
  have hstep : Dist.tv (actualFinitePrePostLaw P hP Q hQ d D F_P F_Q)
      (actualFiniteIdealLaw P hP Q hQ d D) ≤ δP + δQ := by
    have hleg1 : Dist.tv (FiniteKernel.apply (Dist.pointMass d) F_P)
        (FiniteKernel.apply (Dist.pointMass d) (sourceIdealResetKernel P hP)) ≤ δP :=
      apply_tv_of_row_bound F_P (sourceIdealResetKernel P hP) (Dist.pointMass d) δP hP_bound
    have hleg2 : Dist.tv
        ((FiniteKernel.apply (Dist.pointMass d) F_P).map (fun e => D.trans e))
        ((FiniteKernel.apply (Dist.pointMass d) (sourceIdealResetKernel P hP)).map
          (fun e => D.trans e)) ≤ δP :=
      le_trans (Dist.tv_map_contraction _ _ _) hleg1
    have hleg3 : Dist.tv
        (FiniteKernel.apply
          ((FiniteKernel.apply (Dist.pointMass d) F_P).map (fun e => D.trans e))
          F_Q)
        (FiniteKernel.apply
          ((FiniteKernel.apply (Dist.pointMass d) (sourceIdealResetKernel P hP)).map
            (fun e => D.trans e))
          F_Q) ≤ δP :=
      le_trans (Dist.kernel_contraction F_Q _ _) hleg2
    have hleg4 : Dist.tv
        (FiniteKernel.apply
          ((FiniteKernel.apply (Dist.pointMass d) (sourceIdealResetKernel P hP)).map
            (fun e => D.trans e))
          F_Q)
        (actualFiniteIdealLaw P hP Q hQ d D) ≤ δQ :=
      apply_tv_of_row_bound F_Q (destIdealResetKernel Q hQ) _ δQ hQ_bound
    calc Dist.tv (actualFinitePrePostLaw P hP Q hQ d D F_P F_Q)
            (actualFiniteIdealLaw P hP Q hQ d D)
        ≤ Dist.tv
            (FiniteKernel.apply
              ((FiniteKernel.apply (Dist.pointMass d) F_P).map (fun e => D.trans e))
              F_Q)
            (FiniteKernel.apply
              ((FiniteKernel.apply (Dist.pointMass d) (sourceIdealResetKernel P hP)).map
                (fun e => D.trans e))
              F_Q)
          + Dist.tv
            (FiniteKernel.apply
              ((FiniteKernel.apply (Dist.pointMass d) (sourceIdealResetKernel P hP)).map
                (fun e => D.trans e))
              F_Q)
            (actualFiniteIdealLaw P hP Q hQ d D) :=
          Dist.tv_triangle _ _ _
      _ ≤ δP + δQ := add_le_add hleg3 hleg4
  exact le_trans (Dist.tv_triangle _ _ _) (add_le_add hstep hIdeal)

/-! ### The projection lower bound for the actual Deck→Deck law (§3.2, D.4)

Data processing through the destination observation: the actual composed law's
TV from the uniform deck is at least the allocation-level TV it presents at
the destination partition. -/

/-- **Actual-schedule projection lower bound** (§3.2 / D.4): the TV of the
destination-allocation law of the actual Deck→Deck pre/post law, compared to
the uniform allocation law, lower-bounds the deck-level TV from the uniform
deck. -/
theorem actualFinitePrePostLaw_tv_ge_projection
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N)
    (F_P : FiniteKernel (Deck N) (Deck N))
    (F_Q : FiniteKernel (Deck N) (Deck N)) :
    Dist.tv ((actualFinitePrePostLaw P hP Q hQ d D F_P F_Q).map (obsAlloc Q hQ))
      (uniformAlloc (sum_card_isPartition Q hQ))
      ≤ Dist.tv (actualFinitePrePostLaw P hP Q hQ d D F_P F_Q) (GSR.uniformDist (Deck N)) := by
  have h1 := Dist.tv_map_contraction
    (actualFinitePrePostLaw P hP Q hQ d D F_P F_Q)
    (GSR.uniformDist (Deck N))
    (obsAlloc Q hQ)
  rw [uniformDeck_pushforward_eq_uniformAlloc_isPartition Q hQ] at h1
  exact h1


/-! ### The ideal-row identity at the identity start (D.4 bridge)

At the identity start, the post-reset law — the composed ideal schedule
`H_P ; D ; H_Q` (source fiber law, deterministic cut, destination fiber law)
— is exactly the ideal shell kernel's row at the cut's observed table.  The
identity start is what makes card cells equal position cells pointwise, so
the fiber of the observation at the cut equals the shell of the movement
table. -/

/-- **The identity-start simplification**: at the identity start, the card
cells of a destination allocation are exactly the position cells of the
destination deck. -/
theorem cardCells_refl (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (x : Deck N)
    (z : Fin p × Fin q) :
    cardCells P hP (Equiv.refl (Fin N)) Q (obsAlloc Q hQ x) z =
      positionCells P hP Q hQ x z := by
  ext v
  simp only [cardCells, positionCells, obsAlloc, Equiv.refl_symm, Equiv.refl_apply]
  rfl

/-- **The identity-start `obsTable` is the position-cell table**: at the
identity start, the observed table of a deck is exactly the position-cell
cardinalities of the deck. -/
theorem obsTable_refl (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (x : Deck N) :
    obsTable P hP Q hQ (Equiv.refl (Fin N)) x =
      (fun z => (positionCells P hP Q hQ x z).card) := by
  funext z
  show (cardCells P hP (Equiv.refl (Fin N)) Q (obsAlloc Q hQ x) z).card =
    (positionCells P hP Q hQ x z).card
  rw [cardCells_refl]

/-- **The shell membership iff (identity start)**: at the identity start, the
deck `y` is in the shell of the movement table of `D` iff the observed table
of `y` equals the observed table of `D`. -/
theorem shell_iff_obsTable_refl (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (D : Deck N) (y : Deck N) :
    y ∈ redistributionShell P hP Q hQ (Equiv.refl (Fin N)) D ↔
      obsTable P hP Q hQ (Equiv.refl (Fin N)) y =
        obsTable P hP Q hQ (Equiv.refl (Fin N)) D := by
  constructor
  · intro hy
    simp only [redistributionShell, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    funext z
    rw [obsTable_refl P hP Q hQ y, obsTable_refl P hP Q hQ D]
    have hz := hy z
    rw [cardCells_refl P hP Q hQ y z] at hz
    exact hz.symm
  · intro hy
    simp only [redistributionShell, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [obsTable_refl P hP Q hQ y, obsTable_refl P hP Q hQ D] at hy
    intro z
    have hz := congrFun hy z
    rw [cardCells_refl P hP Q hQ y z]
    exact hz.symm

/-- **The fiberSet of the observation at the cut equals the shell** (identity
start): the decks whose observed table equals the movement table of the cut
are exactly the shell. -/
theorem fiberSet_observed_refl (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (D : Deck N) :
    Shufflemath.FiberDisintegration.fiberSet
        (fun y => Shufflemath.GenericQuotient.observe
          (obsTable P hP Q hQ (Equiv.refl (Fin N))) y)
        (Shufflemath.GenericQuotient.observe
          (obsTable P hP Q hQ (Equiv.refl (Fin N))) D) =
      redistributionShell P hP Q hQ (Equiv.refl (Fin N)) D := by
  ext y
  simp only [Shufflemath.FiberDisintegration.fiberSet, Finset.mem_filter,
    redistributionShell, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hy
    have hee : obsTable P hP Q hQ (Equiv.refl (Fin N)) y =
        obsTable P hP Q hQ (Equiv.refl (Fin N)) D := by
      have h1 := congrArg Subtype.val hy
      show obsTable P hP Q hQ (Equiv.refl (Fin N)) y =
        obsTable P hP Q hQ (Equiv.refl (Fin N)) D
      exact h1
    intro z
    have hz := congrFun hee z
    exact hz.symm
  · intro hy
    have hee : obsTable P hP Q hQ (Equiv.refl (Fin N)) y =
        obsTable P hP Q hQ (Equiv.refl (Fin N)) D := by
      rw [obsTable_refl P hP Q hQ y, obsTable_refl P hP Q hQ D]
      funext z
      have hz := hy z
      rw [cardCells_refl P hP Q hQ y z] at hz
      exact hz.symm
    apply Subtype.ext
    exact hee

/-- **The ideal-row identity (identity start)**: at the identity start, the
post-reset law — the composed ideal schedule `H_P ; D ; H_Q` — is exactly the
fiber-law row of the cut's observed table,
`apply (pointMass (observe D)) (idealFiberLaw ...)`.  The identity start is
what makes card cells equal position cells pointwise, so the fiber of the
observation at the cut equals the shell of the movement table. -/
theorem postResetLaw_eq_idealFiberLaw_refl (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (D : Deck N) :
    postResetLaw P hP Q hQ (Equiv.refl (Fin N)) D =
      FiniteKernel.apply (Dist.pointMass
        (Shufflemath.GenericQuotient.observe
          (obsTable P hP Q hQ (Equiv.refl (Fin N))) D))
        (idealFiberLaw P hP Q hQ (Equiv.refl (Fin N))) := by
  classical
  ext x
  rw [FiniteKernel.apply_pointMass]
  show Dist.mass (postResetLaw P hP Q hQ (Equiv.refl (Fin N)) D) x =
    Dist.mass (Shufflemath.FiberDisintegration.fiberLaw
      (Shufflemath.GenericQuotient.observe
        (obsTable P hP Q hQ (Equiv.refl (Fin N))))
      (Shufflemath.GenericQuotient.observe_surjective
        (obsTable P hP Q hQ (Equiv.refl (Fin N))))
      (Shufflemath.GenericQuotient.observe
        (obsTable P hP Q hQ (Equiv.refl (Fin N))) D)) x
  rw [Shufflemath.FiberDisintegration.fiberLaw_mass]
  by_cases hcell : ∀ z, (positionCells P hP Q hQ D z).card =
      (cardCells P hP (Equiv.refl (Fin N)) Q (obsAlloc Q hQ x) z).card
  · -- the shell case: both sides are the constant shell mass
    have hx : x ∈ redistributionShell P hP Q hQ (Equiv.refl (Fin N)) D := by
      simp only [redistributionShell, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcell
    have hcells : (∏ z : Fin p × Fin q, Nat.factorial ((cardCells P hP
          (Equiv.refl (Fin N)) Q (obsAlloc Q hQ x) z).card)) =
        ∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) := by
      apply Finset.prod_congr rfl
      intro z _
      congr 1
      exact (hcell z).symm
    have htop : Dist.mass (postResetLaw P hP Q hQ (Equiv.refl (Fin N)) D) x =
        ((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat) /
          ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) /
          ((∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) : Rat) := by
      rw [postReset_mass_card P hP Q hQ (Equiv.refl (Fin N)) D x hcell]
      rw [hcells]
    have hee : obsTable P hP Q hQ (Equiv.refl (Fin N)) x =
        obsTable P hP Q hQ (Equiv.refl (Fin N)) D :=
      (shell_iff_obsTable_refl P hP Q hQ D x).mp hx
    have hdef : Shufflemath.GenericQuotient.observe
        (obsTable P hP Q hQ (Equiv.refl (Fin N))) x =
      Shufflemath.GenericQuotient.observe
        (obsTable P hP Q hQ (Equiv.refl (Fin N))) D := by
      apply Subtype.ext
      exact hee
    have hcard_eq : ((redistributionShell P hP Q hQ (Equiv.refl (Fin N)) D).card : Rat) *
        ((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat) =
        ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) *
          ((∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) : Rat) :=
      redistributionShell_card_mul P hP Q hQ (Equiv.refl (Fin N)) D
    have hXn : ((∏ z : Fin p × Fin q, Nat.factorial ((positionCells P hP Q hQ D z).card) : Nat) : Rat) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.prod_pos (fun z _ => Nat.factorial_pos _)))
    have hN : ((∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.prod_pos (fun i _ => Nat.factorial_pos _)))
    have hM : ((∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) : Rat) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.prod_pos (fun j _ => Nat.factorial_pos _)))
    have hcard_ne : ((redistributionShell P hP Q hQ (Equiv.refl (Fin N)) D).card : Rat) ≠ 0 := by
      by_contra h
      rw [h, zero_mul] at hcard_eq
      have hsl : (↑(∏ i : Fin p, Nat.factorial ((P i).card) : Nat) : Rat) *
          (↑(∏ j : Fin q, Nat.factorial ((Q j).card) : Nat) : Rat) ≠ 0 := mul_ne_zero hN hM
      rw [hcard_eq] at hsl
      exact hsl rfl
    rw [htop, ite_eq_left hdef, fiberSet_observed_refl P hP Q hQ D]
    field_simp [hcard_ne, hXn, hN, hM]
    exact (mul_comm _ _).trans hcard_eq
  · -- the non-shell case: both sides are zero
    obtain ⟨z, hz⟩ := not_forall.mp hcell
    have htop : Dist.mass (postResetLaw P hP Q hQ (Equiv.refl (Fin N)) D) x = 0 :=
      postReset_mass_zero_of_card_ne P hP Q hQ (Equiv.refl (Fin N)) D x ⟨z, hz⟩
    have hxout : ¬(Shufflemath.GenericQuotient.observe
          (obsTable P hP Q hQ (Equiv.refl (Fin N))) x =
        Shufflemath.GenericQuotient.observe
          (obsTable P hP Q hQ (Equiv.refl (Fin N))) D) := by
      intro h
      have hee : obsTable P hP Q hQ (Equiv.refl (Fin N)) x =
          obsTable P hP Q hQ (Equiv.refl (Fin N)) D := by
        have h1 := congrArg Subtype.val h
        show obsTable P hP Q hQ (Equiv.refl (Fin N)) x =
          obsTable P hP Q hQ (Equiv.refl (Fin N)) D
        exact h1
      rw [obsTable_refl P hP Q hQ x, obsTable_refl P hP Q hQ D] at hee
      have hz2 := congrFun hee z
      have hz4 : (positionCells P hP Q hQ D z).card =
          (cardCells P hP (Equiv.refl (Fin N)) Q (obsAlloc Q hQ x) z).card := by
        rw [cardCells_refl P hP Q hQ x z]
        exact hz2.symm
      exact (hz hz4).elim
    rw [htop, ite_eq_right hxout]

/-! ### The finite pre/post triangle upper bound corollary (identity start)

Instantiate the triangle bound's ideal leg with the ideal-row identity:
`TV(postResetLaw refl D, U) = 1 - w_star(observe D)`. -/

theorem tv_finiteActual_le_one_sub_wStar_add_budgets_refl
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (D : Deck N)
    (F_P : FiniteKernel (Allocation N p (fun i => (P i).card)) (Deck N))
    (F_Q : FiniteKernel (Allocation N q (fun j => (Q j).card)) (Deck N))
    (δP δQ : Rat)
    (hP_bound : ∀ a, Dist.tv (F_P a)
      (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
        (obsAlloc_surj P hP) a) ≤ δP)
    (hQ_bound : ∀ a, Dist.tv (F_Q a)
      (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc Q hQ)
        (obsAlloc_surj Q hQ) a) ≤ δQ) :
    Dist.tv (finiteActualLaw P hP Q hQ (Equiv.refl (Fin N)) D F_P F_Q)
        (GSR.uniformDist (Deck N)) ≤
      δP + δQ + (1 - Dist.mass (wStarLaw P hP Q hQ (Equiv.refl (Fin N)))
        (Shufflemath.GenericQuotient.observe
          (obsTable P hP Q hQ (Equiv.refl (Fin N))) D)) := by
  apply tv_finiteActual_le_ideal_add_budgets P hP Q hQ (Equiv.refl (Fin N)) D F_P F_Q δP δQ
    (1 - Dist.mass (wStarLaw P hP Q hQ (Equiv.refl (Fin N)))
      (Shufflemath.GenericQuotient.observe
        (obsTable P hP Q hQ (Equiv.refl (Fin N))) D))
  · exact hP_bound
  · exact hQ_bound
  · rw [postResetLaw_eq_idealFiberLaw_refl P hP Q hQ D,
      ideal_tv_pointMass_eq_one_sub_wStarMass]


/-- **The finite pre/post triangle upper bound, capped at 1**: the generic
(non-identity-start) instantiation of the triangle bound — the ideal leg is
carried trivially by `Dist.tv_le_one` — gives
`TV(finiteActualLaw …) ≤ δP + δQ + 1` for any deterministic start.  The
identity-start corollary above sharpens the cap to `1 - w_star(observe D)`. -/
theorem tv_finiteActual_le_ideal_add_budgets_capped
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N)
    (F_P : FiniteKernel (Allocation N p (fun i => (P i).card)) (Deck N))
    (F_Q : FiniteKernel (Allocation N q (fun j => (Q j).card)) (Deck N))
    (δP δQ : Rat)
    (hP_bound : ∀ a, Dist.tv (F_P a)
      (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
        (obsAlloc_surj P hP) a) ≤ δP)
    (hQ_bound : ∀ a, Dist.tv (F_Q a)
      (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc Q hQ)
        (obsAlloc_surj Q hQ) a) ≤ δQ) :
    Dist.tv (finiteActualLaw P hP Q hQ d D F_P F_Q)
        (GSR.uniformDist (Deck N)) ≤
      δP + δQ + 1 :=
  tv_finiteActual_le_ideal_add_budgets P hP Q hQ d D F_P F_Q δP δQ 1
    hP_bound hQ_bound (Dist.tv_le_one _ _)


/-- **The pre/post triangle upper bound at a general start**: the ideal leg
is the exact membership-TV identity (fiber-lift invariance — `TV` of the
composed ideal law to the uniform deck equals `TV` of the pre-cut
destination-allocation law to the marginal of the uniform deck), not the
trivial cap-1 bound.  For any deterministic start, the actual composed law
is at TV at most `δP + δQ + TV(membership law, marginal)` from the uniform
deck — the general-start sharpening of `tv_finiteActual_le_ideal_add_budgets_capped`. -/
theorem tv_finiteActual_le_ideal_add_budgets_membership
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N)
    (F_P : FiniteKernel (Allocation N p (fun i => (P i).card)) (Deck N))
    (F_Q : FiniteKernel (Allocation N q (fun j => (Q j).card)) (Deck N))
    (δP δQ : Rat)
    (hP_bound : ∀ a, Dist.tv (F_P a)
      (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
        (obsAlloc_surj P hP) a) ≤ δP)
    (hQ_bound : ∀ a, Dist.tv (F_Q a)
      (Shufflemath.FiberDisintegration.fiberLaw (obsAlloc Q hQ)
        (obsAlloc_surj Q hQ) a) ≤ δQ) :
    Dist.tv (finiteActualLaw P hP Q hQ d D F_P F_Q)
        (GSR.uniformDist (Deck N)) ≤
      δP + δQ +
        Dist.tv (precutDestAllocLaw P hP Q hQ d D)
          (Shufflemath.FiberDisintegration.marginalLaw (obsAlloc Q hQ)) := by
  apply tv_finiteActual_le_ideal_add_budgets P hP Q hQ d D F_P F_Q δP δQ
    (Dist.tv (precutDestAllocLaw P hP Q hQ d D)
      (Shufflemath.FiberDisintegration.marginalLaw (obsAlloc Q hQ)))
  · exact hP_bound
  · exact hQ_bound
  · exact le_of_eq (postResetLaw_tv_eq_precutDestAllocLaw_tv P hP Q hQ d D)

/-- **The projection lower bound (D.4)**: for any deterministic observation,
the actual composed law's TV to the uniform deck is at least the TV of its
projection (data processing — pushing two laws through the same deterministic
map cannot increase their total variation).  Instantiated with the
destination-allocation observation, the finite-actual law is at TV at least
the TV of its destination-allocation projection to the uniform allocation
law — a lower bound that every triangle upper bound must dominate. -/
theorem finiteActualLaw_tv_ge_projection
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N)
    (F_P : FiniteKernel (Allocation N p (fun i => (P i).card)) (Deck N))
    (F_Q : FiniteKernel (Allocation N q (fun j => (Q j).card)) (Deck N)) :
    Dist.tv ((finiteActualLaw P hP Q hQ d D F_P F_Q).map (obsAlloc Q hQ))
        (uniformAlloc (sum_card_isPartition Q hQ))
      ≤ Dist.tv (finiteActualLaw P hP Q hQ d D F_P F_Q) (GSR.uniformDist (Deck N)) := by
  have h1 := Shufflemath.Dist.tv_map_contraction (finiteActualLaw P hP Q hQ d D F_P F_Q)
    (GSR.uniformDist (Deck N)) (obsAlloc Q hQ)
  rw [uniformDeck_pushforward_eq_uniformAlloc_isPartition Q hQ] at h1
  exact h1

/-! ### Two-pile regression pins (D.7 regression checklist)

For `N = 4, m = 2`, the two-pile closed form evaluates to
`w_star(k) = choose(2,k) * choose(2,k) / choose(4,2) = (1/6, 2/3, 1/6)`
for `k = 0, 1, 2`, so the fixed-`k` ideal TV is `5/6, 1/3, 5/6` respectively
— the exact numbers the D.7 failure checklist asks for. -/

/-- `w_star(0) = 1/6` at `N = 4, m = 2` (k = 0). -/
theorem twoPile_wStarMass_closed_N4_m2_k0 :
    (Nat.choose 2 0 : Rat) * (Nat.choose 2 0 : Rat) / (Nat.choose 4 2 : Rat) = 1 / 6 := by
  norm_num [Nat.choose]

/-- `w_star(1) = 2/3` at `N = 4, m = 2` (k = 1). -/
theorem twoPile_wStarMass_closed_N4_m2_k1 :
    (Nat.choose 2 1 : Rat) * (Nat.choose 2 1 : Rat) / (Nat.choose 4 2 : Rat) = 2 / 3 := by
  norm_num [Nat.choose]

/-- `w_star(2) = 1/6` at `N = 4, m = 2` (k = 2). -/
theorem twoPile_wStarMass_closed_N4_m2_k2 :
    (Nat.choose 2 2 : Rat) * (Nat.choose 2 2 : Rat) / (Nat.choose 4 2 : Rat) = 1 / 6 := by
  norm_num [Nat.choose]

/-- Fixed-`k = 0` ideal TV at `N = 4, m = 2`: `1 - 1/6 = 5/6`. -/
theorem ideal_tv_twoPile_N4_m2_k0 :
    1 - (Nat.choose 2 0 : Rat) * (Nat.choose 2 0 : Rat) / (Nat.choose 4 2 : Rat) = 5 / 6 := by
  norm_num [Nat.choose]

/-- Fixed-`k = 1` ideal TV at `N = 4, m = 2`: `1 - 2/3 = 1/3`. -/
theorem ideal_tv_twoPile_N4_m2_k1 :
    1 - (Nat.choose 2 1 : Rat) * (Nat.choose 2 1 : Rat) / (Nat.choose 4 2 : Rat) = 1 / 3 := by
  norm_num [Nat.choose]

/-- Fixed-`k = 2` ideal TV at `N = 4, m = 2`: `1 - 1/6 = 5/6`. -/
theorem ideal_tv_twoPile_N4_m2_k2 :
    1 - (Nat.choose 2 2 : Rat) * (Nat.choose 2 2 : Rat) / (Nat.choose 4 2 : Rat) = 5 / 6 := by
  norm_num [Nat.choose]

/-! ### The literal k-indexed two-pile random-size cut (§3.1 — L2c)

The **actual** hypergeometric-size mixture of concrete `twoPileSwap` kernels:
the k-carrier `Fin (min m (N - m) + 1)` with the Fisher–Yates masses
`wK(k) = choose(m,k) · choose(N−m,k) / choose(N,m)`, and the per-`k` kernel
being the fixed-`k` positional block swap.  The mixture law (join over the
carrier) of the pre-cut destination-allocation laws has at every destination
allocation `A` the uniform mass `1/choose(N,m)` — the actual pre-cut +
sampled-cut membership law, independent of the start deck `d`.  Only the `k`
matching the observed table contributes, collapsing `wK`'s denominator against
the per-`k` closed-form mass.  This is the literal mixture the matrix row L2c
asks for; the D.5 headline (`twoPile_randomSizeCut_ideal_apply`) is the
shell-level specialization over the `w_star` carrier, a different (coarser)
statement. -/

/-- The k-carrier for the two-pile random-size cut: the valid `k` values
`0 ≤ k ≤ min m (N - m)`. -/
abbrev TwoPileK (N m : Nat) : Type := Fin (min m (N - m) + 1)

/-- The two-pile fixed-`k` positional block swap as a `Deck N` — the
deterministic positional cut at valid `k`. -/
noncomputable def twoPileCut (N m : Nat) (hm : m ≤ N) (k : TwoPileK N m) : Deck N :=
  twoPileSwap N m k.val hm
    (by have h := k.isLt; have hmin := min_le_left m (N - m); omega)
    (by have h := k.isLt; have hmin := min_le_right m (N - m); omega)

/-- The zero-size two-pile cut (as a `Deck N`) is the identity deck — the
`k = 0` endpoint of the literal k-carrier cut. -/
theorem twoPileCut_zero (N m : Nat) (hm : m ≤ N) (hmin : 0 < min m (N - m) + 1) :
    twoPileCut N m hm ⟨0, hmin⟩ = Equiv.refl (Fin N) := by
  unfold twoPileCut
  exact twoPileSwap_zero_eq_refl N m hm (by omega) (by omega)

/-- The two-pile Fisher–Yates law over the k-carrier — the literal k-indexed
`wK`: `wK(k) = choose(m,k) · choose(N−m,k) / choose(N,m)`. -/
noncomputable def twoPileWK (N m : Nat) (hm : m ≤ N) : Dist (TwoPileK N m) :=
  Dist.ofFun
    (fun k => (Nat.choose m k.val : Rat) * (Nat.choose (N - m) k.val : Rat) / (Nat.choose N m : Rat))
    (fun k => by positivity)
    (by
      have hsum : (∑ k : TwoPileK N m, (Nat.choose m k.val : Rat) * (Nat.choose (N - m) k.val : Rat) / (Nat.choose N m : Rat)) =
          ∑ i ∈ Finset.range (min m (N - m) + 1), (Nat.choose m i : Rat) * (Nat.choose (N - m) i : Rat) / (Nat.choose N m : Rat) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (Nat.choose m i : Rat) * (Nat.choose (N - m) i : Rat) / (Nat.choose N m : Rat)) (min m (N - m) + 1)]
      rw [hsum]
      exact twoPile_choose_carrier_sum N m hm)

/-- The mass of the k-carrier law — the closed form of `wK`. -/
theorem twoPileWK_mass (N m : Nat) (hm : m ≤ N) (k : TwoPileK N m) :
    Dist.mass (twoPileWK N m hm) k =
      (Nat.choose m k.val : Rat) * (Nat.choose (N - m) k.val : Rat) / (Nat.choose N m : Rat) :=
  Dist.mass_ofFun _ _ _ k

/-- The literal k-indexed two-pile random-size cut mixture: the k-sampled law
of the fixed-`k` positional block swap, as a pre-cut destination allocation
law — the join (mixture) over `wK` of the per-`k` `precutDestAllocLaw`. -/
noncomputable def twoPilePrecutMixture (N m : Nat) (hm : m ≤ N) (d : Deck N) :
    Dist (Allocation N 2 (fun j => (twoPilePartition N m j).card)) :=
  FiniteKernel.apply (twoPileWK N m hm)
    (fun k => precutDestAllocLaw (twoPilePartition N m)
      (twoPilePartition_isPartition N m hm)
      (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      d (twoPileCut N m hm k))

/-- **The actual hypergeometric-size mixture membership law** (§3.1): for every
start deck `d` and destination allocation `A`, the literal k-indexed
random-size cut mixture has uniform mass `1/choose(N,m)` at `A` — the
whole-mixture identity (only the `k` matching the observed table contributes,
collapsing `wK`'s denominator against the per-`k` closed-form mass). -/
theorem twoPile_randomCut_mixture_mass (N m : Nat) (hm : m ≤ N)
    (d : Deck N) (A : Allocation N 2 (fun j => (twoPilePartition N m j).card)) :
    Dist.mass (twoPilePrecutMixture N m hm d) A = 1 / (Nat.choose N m : Rat) := by
  classical
  have hP := twoPilePartition_isPartition N m hm
  -- A deck x realizing the destination allocation A (obsAlloc_surj).
  obtain ⟨x, hx⟩ := obsAlloc_surj (twoPilePartition N m) hP A
  -- k0 := (1, 0) cell of the observed table at x
  set k0 : Nat := obsTable (twoPilePartition N m) hP (twoPilePartition N m) hP d x
      ((1 : Fin 2), (0 : Fin 2)) with hk0def
  -- The whole-table identification: cardCells (d, A) = twoPileTable N m k0.
  have htab : ∀ z, (cardCells (twoPilePartition N m) hP d (twoPilePartition N m) A z).card =
      twoPileTable N m k0 z := by
    intro z
    have h1 : (cardCells (twoPilePartition N m) hP d (twoPilePartition N m) A z).card =
        obsTable (twoPilePartition N m) hP (twoPilePartition N m) hP d x z := by
      rw [← hx]
      rfl
    rw [h1]
    exact congrFun (twoPile_obsTable_eq N m hm d x) z
  -- k0 bounds via the observed table's row/column sums.
  have hcol0 := twoPile_obsTable_col_sum N m hm d x (0 : Fin 2)
  have hrow1 := twoPile_obsTable_row_sum N m hm d x (1 : Fin 2)
  rw [twoPilePartition_card N m hm] at hcol0 hrow1
  rw [Fin.sum_univ_two] at hcol0 hrow1
  simp at hcol0 hrow1
  have hk0le : k0 ≤ m := by omega
  have hk0gt : k0 ≤ N - m := by omega
  have hkProof : k0 < min m (N - m) + 1 := by omega
  -- per-k piecewise mass
  have hcase : ∀ k : TwoPileK N m,
      Dist.mass (precutDestAllocLaw (twoPilePartition N m) hP (twoPilePartition N m) hP
        d (twoPileCut N m hm k)) A =
        if k.val = k0 then 1 / ((Nat.choose m k0 : Rat) * (Nat.choose (N - m) k0 : Rat)) else 0 := by
    intro k
    have hk0le' : k.val ≤ m := by
      have h := k.isLt
      have hmin := min_le_left m (N - m)
      omega
    have hk1le' : k.val ≤ N - m := by
      have h := k.isLt
      have hmin := min_le_right m (N - m)
      omega
    by_cases hkeq : k.val = k0
    · -- matching case
      rw [ite_eq_left hkeq]
      have hmove := congrFun (twoPileSwap_movement_table N m k.val hm hk0le' hk1le')
      have hCard : ∀ z, (positionCells (twoPilePartition N m) hP (twoPilePartition N m) hP
          (twoPileSwap N m k.val hm hk0le' hk1le') z).card =
          (cardCells (twoPilePartition N m) hP d (twoPilePartition N m) A z).card := by
        intro z
        rw [hmove z, hkeq]
        exact (htab z).symm
      have hmass := twoPile_preReset_mass_closed N m k.val hm hk0le' hk1le'
        d (twoPileSwap N m k.val hm hk0le' hk1le') A hCard
        (twoPileSwap_movement_table N m k.val hm hk0le' hk1le')
      unfold twoPileCut
      rw [hmass, hkeq]
    · -- mismatch case: zero mass
      rw [ite_eq_right hkeq]
      unfold twoPileCut
      apply precutDestAllocLaw_mass_mismatch (twoPilePartition N m) hP (twoPilePartition N m) hP d
        (twoPileSwap N m k.val hm _ _) A
      refine ⟨((1 : Fin 2), (0 : Fin 2)), ?_⟩
      show (positionCells (twoPilePartition N m) hP (twoPilePartition N m) hP
          (twoPileSwap N m k.val hm _ _) ((1 : Fin 2), (0 : Fin 2))).card ≠
          (cardCells (twoPilePartition N m) hP d (twoPilePartition N m) A ((1 : Fin 2), (0 : Fin 2))).card
      rw [congrFun (twoPileSwap_movement_table N m k.val hm _ _) ((1 : Fin 2), (0 : Fin 2)), htab]
      show twoPileTable N m k.val ((1 : Fin 2), (0 : Fin 2)) ≠ twoPileTable N m k0 ((1 : Fin 2), (0 : Fin 2))
      rw [show twoPileTable N m k.val ((1 : Fin 2), (0 : Fin 2)) = k.val by simp [twoPileTable],
        show twoPileTable N m k0 ((1 : Fin 2), (0 : Fin 2)) = k0 by simp [twoPileTable]]
      exact hkeq
  -- the mixture sum
  unfold twoPilePrecutMixture
  rw [FiniteKernel.apply_mass]
  have hsum : (∑ k : TwoPileK N m, Dist.mass (twoPileWK N m hm) k * Dist.mass
        (precutDestAllocLaw (twoPilePartition N m) hP (twoPilePartition N m) hP
          d (twoPileCut N m hm k)) A) =
      ∑ k : TwoPileK N m, Dist.mass (twoPileWK N m hm) k *
        (if k.val = k0 then 1 / ((Nat.choose m k0 : Rat) * (Nat.choose (N - m) k0 : Rat)) else 0) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hcase k]
  rw [hsum]
  -- collapse to the single contributing k
  have hsumCollapse : (∑ k : TwoPileK N m, Dist.mass (twoPileWK N m hm) k *
        (if k.val = k0 then 1 / ((Nat.choose m k0 : Rat) * (Nat.choose (N - m) k0 : Rat)) else 0)) =
      Dist.mass (twoPileWK N m hm) ⟨k0, hkProof⟩ / ((Nat.choose m k0 : Rat) * (Nat.choose (N - m) k0 : Rat)) := by
    rw [Finset.sum_eq_single ⟨k0, hkProof⟩
      (fun k _ hk => by rw [ite_eq_right (fun h => hk (Fin.ext h)), mul_zero])
      (by intro h; exact absurd (Finset.mem_univ _) h)]
    rw [Fin.val_mk, ite_eq_left rfl]
    ring
  rw [hsumCollapse, twoPileWK_mass]
  have hA : (Nat.choose m k0 : Rat) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk0le).ne'
  have hB : (Nat.choose (N - m) k0 : Rat) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk0gt).ne'
  have hD : (Nat.choose N m : Rat) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  field_simp

end Shufflemath.FiniteDeck
