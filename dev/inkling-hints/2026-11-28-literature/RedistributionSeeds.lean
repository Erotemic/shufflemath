module

public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.HistogramCounts

@[expose] public section

namespace Shufflemath.FiniteDeck.LiteratureSeeds

-- UNCOMPILED candidates for D.2. The target count then reuses multiPile_card.
open Classical
variable {N p q : Nat}

/-- Read source owner at a card x(z), without unfolding the whole allocation. -/
theorem source_owner_seed (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (x : Deck N) (z : Fin N) :
    (obsAlloc P hP x).val (x z) = pileOwner P hP z := by
  change pileOwner P hP (x.symm (x z)) = _
  rw [Equiv.symm_apply_apply]

/-- The post-cut destination owner of a card at old position z. D is pullback. -/
theorem dest_owner_seed (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (D x : Deck N) (z : Fin N) :
    (obsAlloc Q hQ (D.trans x)).val (x z) = pileOwner Q hQ (D.symm z) := by
  change pileOwner Q hQ ((D.trans x).symm (x z)) = _
  have h : (D.trans x).symm (x z) = D.symm z := by
    apply (D.trans x).injective
    rw [Equiv.apply_symm_apply]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [h]

/-- Simultaneous source and destination allocation conditions are exactly one
    cell-owner condition. Reuse `cell_image_iff` to turn this into a MultiFiber. -/
theorem twoAllocations_iff_cells_seed
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D x : Deck N) (A : Allocation N q (fun j => (Q j).card)) :
    (obsAlloc P hP x = obsAlloc P hP d ∧ obsAlloc Q hQ (D.trans x) = A) ↔
      (∀ z : Fin N,
        ((obsAlloc P hP d).val (x z), A.val (x z)) =
          (pileOwner P hP z, pileOwner Q hQ (D.symm z))) := by
  constructor
  · rintro ⟨h1, h2⟩ z
    apply Prod.ext
    · rw [← h1, source_owner_seed]
    · rw [← h2, dest_owner_seed]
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
      have he := dest_owner_seed Q hQ D x (x.symm y)
      rw [Equiv.apply_symm_apply] at he
      exact he.trans ht.symm

/- Next steps:
   f z = (pileOwner P hP z, pileOwner Q hQ (D.symm z))
   g y = ((obsAlloc P hP d).val y, A.val y)
   By cell_image_iff f g x, twoAllocations_iff_cells_seed is equivalent to
   forall cell z, (univ.filter (fun v => f v = z)).image x =
                  univ.filter (fun v => g v = z).
   Reindex to Fin (p*q) using Fintype.equivFin, then use multiPile_card.
   If one corresponding cell size differs, no such x exists.
   See D.2 for the exact pre-cut mass proof.
-/
end Shufflemath.FiniteDeck.LiteratureSeeds
