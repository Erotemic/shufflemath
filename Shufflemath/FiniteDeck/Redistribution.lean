module

public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.HistogramCounts

@[expose] public section

/-!
# Redistribution: the source/destination cell-owner equivalence

This module lands the first milestone of the D.2 pre-reset-count arc
(`docs/planning/proof-strategies/2026-11-28-D-redistribution-by-cell-fibers.md`):
the pointwise owner-pair equivalence between the two side conditions
(source allocation equals the fixed start, and the destination allocation
after the pullback equals the target) and the simultaneous cell-image
condition, plus the named owner equations that witness it.

The full D.2 counting step (nested-subtype packaging, reindex to `Fin (p*q)`,
and `multiPile_card`) is intentionally NOT in this module yet — see the
handoff entry for what remains (L2b, "cell-partition image equivalence"
beyond this pointwise bridge).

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

end Shufflemath.FiniteDeck
