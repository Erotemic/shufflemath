module

public import Shufflemath.FiniteDeck.MultiPileFiber
public import Shufflemath.FiniteDeck.UniformTransport
public import Shufflemath.ReversibleQuotient

-- Only what the results use; the full file is `Earlier/FiniteDeck/AllocationProjection.lean`.

@[expose] public section

namespace Shufflemath.FiniteDeck

open Classical

/-!
# B1 — general allocation counts and the uniform deck projection

The `obsAlloc` observation maps a deck `d` to its allocation relative to a
position partition `P`: the owner of card `x` is the pile containing the position
`d.symm x`.  The module proves:

* the per-pile images of `d` under `P` are exactly the pile-card sets of the
  observed allocation (`obsAlloc_pileCard`), and `obsAlloc d = A` iff the
  per-pile images of `d` equal the per-pile card sets of `A` (`obsAlloc_eq_iff`);
* the deck fiber over any allocation is in bijection with the multi-pile fiber
  (`obsAlloc_fiber_equiv`), and therefore has constant cardinality
  `∏ i, (|P i|)!` (`card_fiber_obsAlloc`);
* the general card identity (`allocation_card_mul`):
    `card (Allocation N p n) · ∏ i, (n i)! = N!`;
* the uniform deck pushforward is the uniform law over allocations
  (`uniformDeck_pushforward_eq_uniformAlloc`), via the reversible-quotient
  uniform-projection formula.
-/

variable {N p : Nat}

/-- The pile `i` filter of the deck-observation map is exactly the image of the
    position pile `P i` under the deck — the pile-card set of the observed
    allocation. -/
theorem obsAlloc_image_eq (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (i : Fin p) :
    Finset.univ.filter (fun x => pileOwner P hP (d.symm x) = i) = (P i).image d := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [pileOwner_iff P hP (d.symm x) i, Finset.mem_image]
  constructor
  · intro h
    exact ⟨d.symm x, h, Equiv.apply_symm_apply d x⟩
  · rintro ⟨y, hy, hyx⟩
    have h1 : d.symm x = y := by rw [← hyx]; exact Equiv.symm_apply_apply d y
    rw [h1]
    exact hy

/-- The deck-observation observation map: the card-owner function of `d`
    relative to the position partition `P` — pile of the position `d.symm x`. -/
noncomputable def obsAlloc (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) : Allocation N p (fun i => (P i).card) :=
  ⟨fun x => pileOwner P hP (d.symm x), by
    classical
    intro i
    rw [obsAlloc_image_eq P hP d i, Finset.card_image_of_injective _ d.injective]⟩

/-- The `i`-th pile of `obsAlloc d` is exactly `(P i).image d`. -/
theorem obsAlloc_pileCard (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (i : Fin p) :
    pileCard (obsAlloc P hP d) i = (P i).image d := by
  exact obsAlloc_image_eq P hP d i

/-- `obsAlloc d = A` iff each per-pile image of `d` is the corresponding
    pile-card set of `A`. -/
theorem obsAlloc_eq_iff (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (A : Allocation N p (fun i => (P i).card)) :
    obsAlloc P hP d = A ↔ ∀ i, (P i).image d = pileCard A i := by
  classical
  constructor
  · intro h
    intro i
    have h' := congrArg (fun X : Allocation N p (fun i => (P i).card) => pileCard X i) h
    exact obsAlloc_pileCard P hP d i ▸ h'
  · intro h
    apply Subtype.ext
    funext x
    have hx_mem : x ∈ pileCard A (A.val x) := by simp [pileCard]
    have h_image : (P (A.val x)).image d = pileCard A (A.val x) := h (A.val x)
    have h_mem : x ∈ (P (A.val x)).image d := h_image.symm ▸ hx_mem
    rw [Finset.mem_image] at h_mem
    rcases h_mem with ⟨y, hy, hyx⟩
    have h1 : d.symm x = y := by rw [← hyx]; exact Equiv.symm_apply_apply d y
    exact (pileOwner_iff P hP (d.symm x) (A.val x)).mpr (h1.symm ▸ hy)

/-- The fiber of `obsAlloc` over `A` — the decks whose observation is `A` —
    is in bijection with the multi-pile fiber realizing the card allocation. -/
noncomputable def obsAlloc_fiber_equiv (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card)) :
    {d : Deck N // obsAlloc P hP d = A} ≃ MultiFiber N p P (fun i => pileCard A i) := by
  classical
  exact {
    toFun := fun ⟨d, hd⟩ => ⟨d, (obsAlloc_eq_iff P hP d A).mp hd⟩
    invFun := fun ⟨d, hd⟩ => ⟨d, (obsAlloc_eq_iff P hP d A).mpr hd⟩
    left_inv := fun ⟨d, hd⟩ => rfl
    right_inv := fun ⟨d, hd⟩ => rfl }

/-- The per-pile card sets of any allocation form a genuine partition. -/
theorem pileCard_partition (P : Fin p → Finset (Fin N)) (A : Allocation N p (fun i => (P i).card)) :
    IsPartition (fun i => pileCard A i) := by
  classical
  constructor
  · intro x
    exact ⟨A.val x, by simp [pileCard]⟩
  · intro i j x h1 h2
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    exact h1'.2.symm.trans h2'.2

/-- The fiber of `obsAlloc` over any allocation has constant cardinality
    `∏ i, (|P i|)!` — via the equiv with the multi-pile fiber plus pileCard_card. -/
theorem card_fiber_obsAlloc (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card)) :
    Fintype.card {d : Deck N // obsAlloc P hP d = A} =
      (Finset.univ : Finset (Fin p)).prod (fun i => Nat.factorial ((P i).card)) := by
  classical
  rw [Fintype.card_congr (obsAlloc_fiber_equiv P hP A)]
  rw [multiPile_card N p P (fun i => pileCard A i) hP (pileCard_partition P A)
    (fun i => (A.property i).symm)]
  apply Finset.prod_congr rfl
  intro i _
  rw [pileCard_card A i]

/-- **Surjectivity of `obsAlloc`**: every allocation of the target capacities
is realized by some deck — the fiber over any allocation has constant
positive cardinality `∏ i, (|P i|)!` (`card_fiber_obsAlloc`), so it cannot be
empty. This discharges the `Surjective (obsAlloc P hP)` hypothesis throughout
the redistribution theory (`redistributionShell_card_mul`,
`redistributionShell_stationary_mass`, `wStarLaw_mass_shell`, and the pre/post
reset mass lemmas), so the ideal shell law and the Fisher–Yates law are
unconditional. -/
theorem obsAlloc_surj (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    Function.Surjective (obsAlloc P hP) := by
  intro A
  have hpos : 0 < Fintype.card {d : Deck N // obsAlloc P hP d = A} := by
    rw [card_fiber_obsAlloc P hP A]
    exact Finset.prod_pos (fun i _ => Nat.factorial_pos _)
  obtain ⟨d, hd⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨d, hd⟩

end Shufflemath.FiniteDeck
