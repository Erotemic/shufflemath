module

public import Shufflemath.FiniteDeck.TransferSlot
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.UniformTransport

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open Classical

variable {N p : Nat} {n : Fin p → Nat} {i j : Fin p} {t : Nat}

/-!
# The conditional transfer bridge (G7 B3.1, observation side)

This file connects the two faces of the G7 transfer:

* the **deck-level** transfer (`transferDeck`, built from the position-level slot
  permutation `transferSlotEquiv` in `TransferSlot.lean`), and
* the **allocation-level** transfer (`transferAllocation` / `transferOwner` in
  `UniformTransport.lean`, the uniform-choice / set-valued view).

The moved prefix of the old source block is a fixed `t`-subset of *positions*
(`movedPositions`), and the cards it carries are a fixed `t`-subset of the cards
(`movedCards`).  The two key theorems are the honest observation-side bridge:

* `transfer_obsAlloc_owner` — the owner of card `x` under the transferred deck,
  observed at the new layout, is exactly the transferred-owner function;
* `transfer_obsAlloc_eq` — the transferred deck, observed at the new layout, is
  the transferred allocation (the per-pile image form `transferDeck_image_eq`
  is the working identity behind it).

This is the per-deck observation law that the deck-level `act` kernels induces on
the destination-allocation carrier — the observation-side content of the G7
B3.1 conditional transfer bridge.  It is proved directly by case analysis on the
old block of the card's position (source-remainder / destination / other), with
the moved/drawn case folded in as the first-`t` source sub-case; no
`native_decide`, no `Deck 99` enumeration.
-/

/-- The first `t` positions of the source block (old partition) — the
    positions whose cards are moved into the destination pile. -/
noncomputable def movedPositions (N p : Nat) (n : Fin p → Nat) (i : Fin p) (t : Nat) :
    Finset (Fin N) :=
  (blockCap N p n i).filter (fun u => u.val < prefixCap p n i + t)

/-- The moved card subset of the deck `d`: the cards at the first `t`
    positions of the old source block. -/
noncomputable def movedCards (N p : Nat) (n : Fin p → Nat) (i : Fin p) (t : Nat)
    (d : Deck N) : Finset (Fin N) :=
  (movedPositions N p n i t).image d

/-- The moved positions are exactly the half-open value interval
    `[prefixCap n i, prefixCap n i + t)`, so they have cardinality `t`. -/
theorem movedPositions_card (hsum : (∑ k, n k) = N) (ht : t ≤ n i) :
    (movedPositions N p n i t).card = t := by
  set a := prefixCap p n i with ha
  set b := a + t with hb
  have hbN : b ≤ N := by
    have := prefixCap_le_total N p n hsum i
    omega
  have hinj : Function.Injective (fun (x : Fin N) => x.val) := by
    intro x y h; exact Fin.ext h
  have hcard_inj : (movedPositions N p n i t).card =
      (Finset.image (·.val) (movedPositions N p n i t)).card := by
    rw [← (Finset.card_image_of_injective (movedPositions N p n i t) hinj)]
  have himg : Finset.image (·.val) (movedPositions N p n i t) =
      (Finset.range N).filter (fun v => a ≤ v ∧ v < b) := by
    dsimp only [movedPositions, ha, hb]
    ext v
    constructor
    · intro hv
      obtain ⟨x, hxmem, hxeq⟩ := Finset.mem_image.mp hv
      have hP : a ≤ x.val ∧ x.val < b := by
        have h1 := Finset.mem_filter.mp hxmem
        have h2 := (memBlockCap_iff N p n i x).mp h1.1
        exact ⟨h2.1, h1.2⟩
      have hvN : v < N := by rw [← hxeq]; exact x.isLt
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvN, ⟨?_, ?_⟩⟩
      · rw [← hxeq]; exact hP.1
      · rw [← hxeq]; exact hP.2
    · intro hv
      have hmem : v < N ∧ a ≤ v ∧ v < b := by
        have h1 := Finset.mem_filter.mp hv
        exact ⟨Finset.mem_range.mp h1.1, h1.2.1, h1.2.2⟩
      obtain ⟨hvn, hA, hB⟩ := hmem
      refine Finset.mem_image.mpr ⟨Fin.mk v hvn, ?_, rfl⟩
      have hblk : Fin.mk v hvn ∈ blockCap N p n i := by
        have hbound : b ≤ prefixCap p n i + n i := by
          have := ht
          omega
        exact (memBlockCap_iff N p n i (Fin.mk v hvn)).mpr ⟨hA, Nat.lt_of_lt_of_le hB hbound⟩
      exact Finset.mem_filter.mpr ⟨hblk, hB⟩
  have h2 : (Finset.range N).filter (fun v => a ≤ v ∧ v < b) =
      Finset.range b \ Finset.range a := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    constructor
    · rintro ⟨hNv, hav, hvb⟩
      exact ⟨hvb, Nat.not_lt.2 hav⟩
    · rintro ⟨hvb, hnotva⟩
      exact ⟨Nat.lt_of_lt_of_le hvb hbN, Nat.not_lt.1 hnotva, hvb⟩
  rw [hcard_inj, himg, h2, Finset.card_sdiff_of_subset (Finset.range_subset_range.mpr (by omega)),
      Finset.card_range, Finset.card_range]
  simp only [hb, Nat.add_sub_cancel_left]

/-- The moved card subset is exactly `t` cards. -/
theorem movedCards_card (hsum : (∑ k, n k) = N) (ht : t ≤ n i) (d : Deck N) :
    (movedCards N p n i t d).card = t := by
  rw [movedCards, Finset.card_image_of_injective _ (Equiv.injective d),
    movedPositions_card hsum ht]

/-- Membership in the moved card subset: card `x` is moved iff its position
    `d.symm x` is one of the first `t` positions of the old source block. -/
theorem movedCards_mem (d : Deck N) (x : Fin N) :
    x ∈ movedCards N p n i t d ↔ d.symm x ∈ movedPositions N p n i t := by
  constructor
  · intro h
    rw [movedCards, Finset.mem_image] at h
    obtain ⟨pos, hpos, hposx⟩ := h
    have h : d.symm x = pos := by
      have hpos : d.symm (d pos) = pos := Equiv.symm_apply_apply d pos
      rw [hposx] at hpos
      exact hpos
    rw [h]; exact hpos
  · intro h
    refine Finset.mem_image.mpr ⟨d.symm x, h, ?_⟩
    exact Equiv.apply_symm_apply d x

/-- The moved positions are a subset of the old source block. -/
theorem movedPositions_subset (N p : Nat) (n : Fin p → Nat) (i : Fin p) (t : Nat) :
    movedPositions N p n i t ⊆ blockCap N p n i := by
  intro x hx
  exact (Finset.mem_filter.mp hx).1

/-- The equiv's inverse is the explicit inverse slot map. -/
theorem slotEquiv_symm_eq (hsum : (∑ k, n k) = N) (hij : i ≠ j) (ht : t ≤ n i) (v : Fin N) :
    (transferSlotEquiv hsum hij ht).symm v = transferSlotInv hsum hij ht v := by
  have h : (transferSlotEquiv hsum hij ht) ((transferSlotEquiv hsum hij ht).symm v) =
      (transferSlotEquiv hsum hij ht) (transferSlotInv hsum hij ht v) := by
    rw [(transferSlotEquiv hsum hij ht).apply_symm_apply, transferSlotEquiv_apply,
      slotNat_slotInv]
  exact (transferSlotEquiv hsum hij ht).injective h

/-- The moved card subset stays inside the source pile of the fiber deck
    (image-equality form). -/
theorem movedCards_subset_pileCard (d : Deck N) (A : Allocation N p n)
    (hA : ∀ k, (blockCap N p n k).image d = pileCard A k) :
    movedCards N p n i t d ⊆ pileCard A i := by
  intro x hx
  rw [movedCards_mem] at hx
  have hpos : d.symm x ∈ blockCap N p n i := movedPositions_subset N p n i t hx
  have himg : x ∈ (blockCap N p n i).image d := by
    refine Finset.mem_image.mpr ⟨d.symm x, hpos, ?_⟩
    exact Equiv.apply_symm_apply d x
  rw [hA i] at himg
  exact himg

/-- The transferred deck: the old deck `d` with the slot positions of the
    block-partition layout at capacities `n` replaced by the layout at
    capacities `transferCap n i j t`. -/
noncomputable def transferDeck (hsum : (∑ k, n k) = N) (hij : i ≠ j) (ht : t ≤ n i)
    (d : Deck N) : Deck N :=
  (transferSlotEquiv hsum hij ht).trans d

/-- The pointwise owner identity: the new deck's observed allocation owner
    equals the transferred owner function. -/
theorem transfer_obsAlloc_owner (hsum : (∑ k, n k) = N) (hij : i ≠ j) (ht : t ≤ n i)
    (d : Deck N) (A : Allocation N p n)
    (hA : ∀ k, (blockCap N p n k).image d = pileCard A k) :
    ∀ x, pileOwner (blockCap N p (transferCap n i j t))
      (blockIsPartition N p (transferCap n i j t) (transferCap_sum hsum ht hij))
      ((transferDeck hsum hij ht d).symm x)
      = transferOwner A (movedCards N p n i t d) j x := by
  intro x
  set v := d.symm x
  have hsymm : (transferDeck hsum hij ht d).symm x = transferSlotInv hsum hij ht v := by
    simp only [transferDeck, Equiv.symm_trans_apply]
    rw [slotEquiv_symm_eq]
  rw [hsymm]
  -- helper: old block membership of v gives A.val x = k
  have x_owner_eq (k : Fin p) (hk : v ∈ blockCap N p n k) : A.val x = k := by
    have himg : x ∈ (blockCap N p n k).image d :=
      Finset.mem_image.mpr ⟨v, hk, Equiv.apply_symm_apply d x⟩
    rw [hA k] at himg
    exact (Finset.mem_filter.mp himg).2
  by_cases hmove : v ∈ movedPositions N p n i t
  · -- moved: RHS = j; LHS = pile j (destination-first-t slot)
    have hI : v ∈ blockCap N p n i := (Finset.mem_filter.mp hmove).1
    have hw : v.val < prefixCap p n i + t := (Finset.mem_filter.mp hmove).2
    have hxU : x ∈ movedCards N p n i t d := movedCards_mem d x |>.mpr hmove
    simp only [transferOwner]
    rw [ite_eq_left hxU]
    have hval : (transferSlotInv hsum hij ht v).val =
        prefixCap p (transferCap n i j t) j + (v.val - prefixCap p n i) :=
      slotInv_val_source_drawn hsum hij ht v hI hw
    have hpos : (transferSlotInv hsum hij ht v) ∈ blockCap N p (transferCap n i j t) j := by
      rw [memBlockCap_iff, hval]
      have hpi : prefixCap p n i ≤ v.val := (memBlockCap_iff N p n i v).mp hI |>.1
      have hjT : transferCap n i j t j = n j + t := by
        rw [transferCap, ite_eq_right (fun h => hij (h.symm)), ite_eq_left rfl]
      rw [hjT]
      exact ⟨by omega, by omega⟩
    exact (pileOwner_iff _ _ _ _).mpr hpos
  · -- not moved: RHS = A.val x
    have hxU_not : x ∉ movedCards N p n i t d :=
      fun hx => hmove (movedCards_mem d x |>.mp hx)
    simp only [transferOwner]
    rw [ite_eq_right hxU_not]
    by_cases hI : v ∈ blockCap N p n i
    · -- old source remainder: owner = i; new owner = i
      have x_owner : A.val x = i := x_owner_eq i hI
      have hw_le : prefixCap p n i + t ≤ v.val := by
        by_contra hc
        have hc' : v.val < prefixCap p n i + t := Nat.lt_of_not_le hc
        exact hmove (Finset.mem_filter.mpr ⟨hI, hc'⟩)
      have hval : (transferSlotInv hsum hij ht v).val =
          prefixCap p (transferCap n i j t) i + (v.val - prefixCap p n i - t) :=
        slotInv_val_source_rem hsum hij ht v hI hw_le
      have hpos : (transferSlotInv hsum hij ht v) ∈ blockCap N p (transferCap n i j t) i := by
        rw [memBlockCap_iff, hval]
        have hpi : prefixCap p n i ≤ v.val := (memBlockCap_iff N p n i v).mp hI |>.1
        have h4 : v.val < prefixCap p n i + n i := (memBlockCap_iff N p n i v).mp hI |>.2
        have hiT : transferCap n i j t i = n i - t := by
          rw [transferCap, ite_eq_left rfl]
        rw [hiT]
        exact ⟨by omega, by omega⟩
      rw [x_owner]
      exact (pileOwner_iff _ _ _ _).mpr hpos
    · by_cases hJ : v ∈ blockCap N p n j
      · -- old destination: owner = j; new owner = j
        have x_owner : A.val x = j := x_owner_eq j hJ
        have hval : (transferSlotInv hsum hij ht v).val =
            prefixCap p (transferCap n i j t) j + t + (v.val - prefixCap p n j) :=
          slotInv_val_dest hsum hij ht v hJ
        have hpos : (transferSlotInv hsum hij ht v) ∈ blockCap N p (transferCap n i j t) j := by
          rw [memBlockCap_iff, hval]
          have hpj : prefixCap p n j ≤ v.val := (memBlockCap_iff N p n j v).mp hJ |>.1
          have h4 : v.val < prefixCap p n j + n j := (memBlockCap_iff N p n j v).mp hJ |>.2
          have hjT : transferCap n i j t j = n j + t := by
            rw [transferCap, ite_eq_right (fun h => hij (h.symm)), ite_eq_left rfl]
          rw [hjT]
          exact ⟨by omega, by omega⟩
        rw [x_owner]
        exact (pileOwner_iff _ _ _ _).mpr hpos
      · -- other block k: owner = k; new owner = k
        have hk_cover : ∃ k : Fin p, v ∈ blockCap N p n k := blockCover N p n hsum v
        set k := Classical.choose hk_cover
        have hk : v ∈ blockCap N p n k := Classical.choose_spec hk_cover
        have hk_ne_i : k ≠ i := by
          intro hkI
          rw [hkI] at hk
          exact hI hk
        have hk_ne_j : k ≠ j := by
          intro hkJ
          rw [hkJ] at hk
          exact hJ hk
        have x_owner : A.val x = k := x_owner_eq k hk
        have hval : (transferSlotInv hsum hij ht v).val =
            prefixCap p (transferCap n i j t) k + (v.val - prefixCap p n k) :=
          slotInv_val_other hsum hij ht v hI hJ
        have hpos : (transferSlotInv hsum hij ht v) ∈ blockCap N p (transferCap n i j t) k := by
          rw [memBlockCap_iff, hval]
          have pk : prefixCap p n k ≤ v.val := (memBlockCap_iff N p n k v).mp hk |>.1
          have h4 : v.val < prefixCap p n k + n k := (memBlockCap_iff N p n k v).mp hk |>.2
          have hkT : transferCap n i j t k = n k := by
            rw [transferCap, ite_eq_right hk_ne_i, ite_eq_right hk_ne_j]
          rw [hkT]
          exact ⟨by omega, by omega⟩
        rw [x_owner]
        exact (pileOwner_iff _ _ _ _).mpr hpos

/-- The per-pile image form of the transferred deck: the new pile-`k` card set
    equals the transfer-owner filter. This is the honest "destination allocation"
    bridge: the transferred deck observed at the new layout is exactly the
    transfer allocation. -/
theorem transferDeck_image_eq (hsum : (∑ k, n k) = N) (hij : i ≠ j) (ht : t ≤ n i)
    (d : Deck N) (A : Allocation N p n)
    (hA : ∀ k, (blockCap N p n k).image d = pileCard A k) (k : Fin p) :
    (blockCap N p (transferCap n i j t) k).image (transferDeck hsum hij ht d)
    = Finset.univ.filter (fun x => transferOwner A (movedCards N p n i t d) j x = k) := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← transfer_obsAlloc_owner hsum hij ht d A hA x]
    have hxu_symm : (transferDeck hsum hij ht d).symm x = u := by
      rw [← hxu]; exact Equiv.symm_apply_apply _ u
    rw [hxu_symm]
    exact (pileOwner_iff _ _ _ _).mpr hu
  · intro h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [← transfer_obsAlloc_owner hsum hij ht d A hA x] at h
    refine Finset.mem_image.mpr ⟨(transferDeck hsum hij ht d).symm x, ?_, ?_⟩
    · exact (pileOwner_iff _ _ _ _).mp h
    · exact Equiv.apply_symm_apply _ _

/-- The allocation-level bridge: the transferred deck, observed at the new
    layout, is the transferred allocation. This is the conditional transfer
    bridge — the per-deck observation law that the deck-level transfer action
    induces on the destination-allocation carrier. -/
theorem transfer_obsAlloc_eq (hsum : (∑ k, n k) = N) (hij : i ≠ j) (ht : t ≤ n i)
    (d : Deck N) (A : Allocation N p n)
    (hA : ∀ k, (blockCap N p n k).image d = pileCard A k)
    (hU : movedCards N p n i t d ∈ (pileCard A i).powersetCard t) :
    obsAlloc (blockCap N p (transferCap n i j t))
      (blockIsPartition N p (transferCap n i j t) (transferCap_sum hsum ht hij))
      (transferDeck hsum hij ht d)
    = ⟨transferOwner A (movedCards N p n i t d) j, by
        intro k
        have h1 : (Finset.univ.filter (fun x => transferOwner A (movedCards N p n i t d) j x = k)).card
            = transferCap n i j t k :=
          transfer_capacity A i j t (movedCards N p n i t d) hU hij k
        have h2 : (blockCap N p (transferCap n i j t) k).card = transferCap n i j t k :=
          blockCap_card N p (transferCap n i j t) (transferCap_sum hsum ht hij) k
        show (Finset.univ.filter (fun x => transferOwner A (movedCards N p n i t d) j x = k)).card
          = (blockCap N p (transferCap n i j t) k).card
        rw [h1, h2]⟩ := by
  refine (obsAlloc_eq_iff _ _ _ _).mpr fun k => ?_
  exact transferDeck_image_eq hsum hij ht d A hA k

end Shufflemath.FiniteDeck
