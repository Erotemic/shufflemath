module

public import Shufflemath.FiniteDeck.TransferBridge
public import Shufflemath.FiniteDeck.BoundaryFiber
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.PositionSwapCommute
public import Shufflemath.FiberDisintegration
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open Classical

variable {N p : Nat} {n : Fin p → Nat}

/-!
# Fiber-uniform moved-subset law (G7 B3.1 law side)

The law-side content of the G7 conditional transfer bridge (guide §5.3 Batch B):
under a **fiber-uniform** input deck law, the observation of the transferred deck
at the new layout is exactly the **transfer kernel** applied to the source
allocation (pushed through the block-partition allocation equivalence).

* `movedFiber` — the fiber decks with moved subset exactly `U`;
* `movedFiber_card_eq` — **per-subset fiber count is constant in the moved
  subset** (the card perm between two `t`-subsets of the source pile is a
  bijection between the two moved-subset fibers);
* `fiberLaw_subset_mass` — the mass of a subset of a fiber under the fiber law;
* `fiber_card_eq_sum_movedFiber` — the fiber cardinality is the sum of the
  per-subset fiber cardinalities over all transfer choices;
* `movedCards_as_transferChoice` / `fiber_eq_plain` / `obsNew_transferDeck_eq`
  — the per-deck glue lemmas (the moved subset of a fiber deck is the
  transfer choice it realizes; the fiber predicate in transported form is the
  plain image equality; the transferred deck's new-layout observation is the
  transferred allocation of its moved subset);
* `fiberUniform_transfer_pushforward` — **headline**: the fiber-uniform input
  law pushed forward through the transfer observation equals the transfer
  kernel applied to `A` (transported along the new-layout allocation
  equivalence).

No `native_decide`, no `Deck 99` enumeration; standard axioms only.
-/

/-- The fiber decks with moved subset exactly `U`. -/
abbrev movedFiber (N p : Nat) (n : Fin p → Nat) (i : Fin p) (t : Nat)
    (A : Allocation N p n) (U : Finset (Fin N)) : Type :=
  {d : Deck N // (∀ k, (blockCap N p n k).image d = pileCard A k) ∧
    movedCards N p n i t d = U}

noncomputable instance fintypeMovedFiber (N p : Nat) (n : Fin p → Nat)
    (i : Fin p) (t : Nat) (A : Allocation N p n) (U : Finset (Fin N)) :
    Fintype (movedFiber N p n i t A U) :=
  Fintype.subtype (Finset.univ.filter (fun d => (∀ k, (blockCap N p n k).image d = pileCard A k) ∧ movedCards N p n i t d = U))
    (fun _ => by simp [Finset.mem_filter, Finset.mem_univ])

/-- The card perm preserves the source pile as a set (image = itself). -/
theorem movedPerm_image_src (A : Allocation N p n) (i : Fin p)
    (U V : Finset (Fin N)) (hU : U ⊆ pileCard A i) (hV : V ⊆ pileCard A i)
    (hcard : U.card = V.card) :
    (pileCard A i).image (blockPerm (pileCard A i) U V hU hV hcard) = pileCard A i := by
  have hpre : ∀ w, (w ∈ pileCard A i) ↔ (blockPerm (pileCard A i) U V hU hV hcard w ∈ pileCard A i) := fun w =>
    blockPerm_preservesB (pileCard A i) U V hU hV hcard w
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hpre y).mp hy
  · intro hx
    have h1 : blockPerm (pileCard A i) U V hU hV hcard ((blockPerm (pileCard A i) U V hU hV hcard).symm x) ∈ pileCard A i :=
      Equiv.apply_symm_apply _ _ ▸ hx
    have hsymm : (blockPerm (pileCard A i) U V hU hV hcard).symm x ∈ pileCard A i := (hpre _).mpr h1
    exact ⟨(blockPerm (pileCard A i) U V hU hV hcard).symm x, hsymm, Equiv.apply_symm_apply _ _⟩

/-- The card perm preserves every pile as a set. -/
theorem movedPerm_image_pileCard (A : Allocation N p n) (i : Fin p)
    (U V : Finset (Fin N)) (hU : U ⊆ pileCard A i) (hV : V ⊆ pileCard A i)
    (hcard : U.card = V.card) (k : Fin p) :
    (pileCard A k).image (blockPerm (pileCard A i) U V hU hV hcard) = pileCard A k := by
  by_cases hk : k = i
  · rw [hk]
    exact movedPerm_image_src A i U V hU hV hcard
  · have hdisj : Disjoint (pileCard A i) (pileCard A k) :=
      pileCard_disjoint A (i := i) (j := k) (fun h => hk (h.symm))
    have hfix : ∀ x ∈ pileCard A k, blockPerm (pileCard A i) U V hU hV hcard x = x := by
      intro x hx
      have hxS : x ∉ pileCard A i := fun hxSi => (hdisj.forall_ne_finset hxSi hx) rfl
      have hfixw := blockPermFn_fix_outside (pileCard A i) U V hU hV hcard hxS
      rw [blockPerm_apply]
      exact hfixw
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hfix y hy]
      exact hy
    · intro hx
      exact ⟨x, hx, hfix x hx⟩

/-- `φ` maps `U` onto `V`. -/
theorem movedPerm_image_UV (A : Allocation N p n) (i : Fin p)
    (U V : Finset (Fin N)) (hU : U ⊆ pileCard A i) (hV : V ⊆ pileCard A i)
    (hcard : U.card = V.card) :
    U.image (blockPerm (pileCard A i) U V hU hV hcard) = V := by
  have hsub : U.image (blockPerm (pileCard A i) U V hU hV hcard) ⊆ V := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [blockPerm_apply]
    exact blockPermFn_mem_X_of_mem_X' (pileCard A i) U V hU hV hcard hx
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injective _ (Equiv.injective (blockPerm (pileCard A i) U V hU hV hcard)), hcard]

/-- The permuted deck has moved subset `V`. -/
theorem movedCards_trans_movedPerm (hsum : (∑ k, n k) = N)
    (A : Allocation N p n) (i : Fin p) (t : Nat)
    (U V : Finset (Fin N)) (hU : U ⊆ pileCard A i) (hV : V ⊆ pileCard A i)
    (hcard : U.card = V.card)
    (d : Deck N) (hU_d : movedCards N p n i t d = U) :
    movedCards N p n i t (d.trans (blockPerm (pileCard A i) U V hU hV hcard)) = V := by
  have h2 := img_comp N (blockPerm (pileCard A i) U V hU hV hcard) d (movedPositions N p n i t)
  have hMC2 : movedCards N p n i t (d.trans (blockPerm (pileCard A i) U V hU hV hcard)) =
      (movedPositions N p n i t).image (d.trans (blockPerm (pileCard A i) U V hU hV hcard)) := rfl
  rw [hMC2, h2]
  have hMC : movedCards N p n i t d = (movedPositions N p n i t).image d := rfl
  rw [← hMC, hU_d]
  exact movedPerm_image_UV A i U V hU hV hcard

/-- The permuted deck stays in the fiber. -/
theorem fiber_trans_movedPerm (hsum : (∑ k, n k) = N)
    (A : Allocation N p n) (i : Fin p) (t : Nat)
    (U V : Finset (Fin N)) (hU : U ⊆ pileCard A i) (hV : V ⊆ pileCard A i)
    (hcard : U.card = V.card)
    (d : Deck N) (hA : ∀ k, (blockCap N p n k).image d = pileCard A k) :
    ∀ k, (blockCap N p n k).image (d.trans (blockPerm (pileCard A i) U V hU hV hcard)) = pileCard A k := by
  intro k
  have h1 := img_comp N (blockPerm (pileCard A i) U V hU hV hcard) d (blockCap N p n k)
  rw [h1, hA k]
  exact movedPerm_image_pileCard A i U V hU hV hcard k

/-- The inverse card perm preserves the source pile as a set. -/
theorem movedPerm_symm_image_src (A : Allocation N p n) (i : Fin p)
    (U V : Finset (Fin N)) (hU : U ⊆ pileCard A i) (hV : V ⊆ pileCard A i)
    (hcard : U.card = V.card) :
    (pileCard A i).image ((blockPerm (pileCard A i) U V hU hV hcard).symm) = pileCard A i := by
  have hpre : ∀ w, (w ∈ pileCard A i) ↔ (blockPerm (pileCard A i) U V hU hV hcard w ∈ pileCard A i) := fun w =>
    blockPerm_preservesB (pileCard A i) U V hU hV hcard w
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply (hpre _).mpr
    rw [Equiv.apply_symm_apply]
    exact hy
  · intro hx
    have hfy : blockPerm (pileCard A i) U V hU hV hcard x ∈ pileCard A i := (hpre x).mp hx
    exact ⟨blockPerm (pileCard A i) U V hU hV hcard x, hfy, Equiv.symm_apply_apply _ _⟩

/-- The inverse card perm preserves every pile as a set. -/
theorem movedPerm_symm_image_pileCard (A : Allocation N p n) (i : Fin p)
    (U V : Finset (Fin N)) (hU : U ⊆ pileCard A i) (hV : V ⊆ pileCard A i)
    (hcard : U.card = V.card) (k : Fin p) :
    (pileCard A k).image ((blockPerm (pileCard A i) U V hU hV hcard).symm) = pileCard A k := by
  set φ := blockPerm (pileCard A i) U V hU hV hcard
  by_cases hk : k = i
  · rw [hk]
    exact movedPerm_symm_image_src A i U V hU hV hcard
  · have hdisj : Disjoint (pileCard A i) (pileCard A k) :=
      pileCard_disjoint A (i := i) (j := k) (fun h => hk (h.symm))
    have hfix : ∀ x ∈ pileCard A k, φ.symm x = x := by
      intro x hx
      have hxS : x ∉ pileCard A i := fun hxSi => (hdisj.forall_ne_finset hxSi hx) rfl
      have hfixw := blockPermFnInv_fix_outside (pileCard A i) U V hU hV hcard hxS
      rw [← blockPermFnInv_apply_symm]
      exact hfixw
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hfix y hy]
      exact hy
    · intro hx
      exact ⟨x, hx, hfix x hx⟩

/-- `φ.symm` maps `V` onto `U`. -/
theorem movedPerm_symm_image_UV (A : Allocation N p n) (i : Fin p)
    (U V : Finset (Fin N)) (hU : U ⊆ pileCard A i) (hV : V ⊆ pileCard A i)
    (hcard : U.card = V.card) :
    V.image ((blockPerm (pileCard A i) U V hU hV hcard).symm) = U := by
  have h1 : (U.image (blockPerm (pileCard A i) U V hU hV hcard)).image ((blockPerm (pileCard A i) U V hU hV hcard).symm) = U :=
    img_symm_img N (blockPerm (pileCard A i) U V hU hV hcard) U
  rw [movedPerm_image_UV A i U V hU hV hcard] at h1
  exact h1

/-- The permuted deck stays in the fiber under the inverse card perm. -/
theorem fiber_trans_movedPerm_symm (hsum : (∑ k, n k) = N)
    (A : Allocation N p n) (i : Fin p) (t : Nat)
    (U V : Finset (Fin N)) (hU : U ⊆ pileCard A i) (hV : V ⊆ pileCard A i)
    (hcard : U.card = V.card)
    (d : Deck N) (hA : ∀ k, (blockCap N p n k).image d = pileCard A k) :
    ∀ k, (blockCap N p n k).image (d.trans (blockPerm (pileCard A i) U V hU hV hcard).symm) = pileCard A k := by
  intro k
  have h1 := img_comp N (blockPerm (pileCard A i) U V hU hV hcard).symm d (blockCap N p n k)
  rw [h1, hA k]
  exact movedPerm_symm_image_pileCard A i U V hU hV hcard k

/-- The moved subset after the inverse card perm is `U`. -/
theorem movedCards_trans_movedPerm_symm (hsum : (∑ k, n k) = N)
    (A : Allocation N p n) (i : Fin p) (t : Nat)
    (U V : Finset (Fin N)) (hU : U ⊆ pileCard A i) (hV : V ⊆ pileCard A i)
    (hcard : U.card = V.card)
    (d : Deck N) (hU_d : movedCards N p n i t d = V) :
    movedCards N p n i t (d.trans (blockPerm (pileCard A i) U V hU hV hcard).symm) = U := by
  have hMC2 : movedCards N p n i t (d.trans (blockPerm (pileCard A i) U V hU hV hcard).symm) =
      (movedPositions N p n i t).image (d.trans (blockPerm (pileCard A i) U V hU hV hcard).symm) := rfl
  have h2 := img_comp N (blockPerm (pileCard A i) U V hU hV hcard).symm d (movedPositions N p n i t)
  rw [hMC2, h2]
  have hMC : (movedPositions N p n i t).image d = movedCards N p n i t d := rfl
  rw [hMC, hU_d]
  exact movedPerm_symm_image_UV A i U V hU hV hcard

/-- The per-subset fiber card is constant in the moved subset: the card permutation
between the two move-subset fibers is a bijection. -/
theorem movedFiber_card_eq (hsum : (∑ k, n k) = N)
    (A : Allocation N p n) (i : Fin p) (t : Nat)
    (U V : Finset (Fin N))
    (hU_sub : U ⊆ pileCard A i) (hV_sub : V ⊆ pileCard A i)
    (hUT : U.card = t) (hVT : V.card = t) :
    Fintype.card (movedFiber N p n i t A U) = Fintype.card (movedFiber N p n i t A V) := by
  classical
  have hcard : U.card = V.card := by rw [hUT, hVT]
  have hpre : ∀ w, (w ∈ pileCard A i) ↔ (blockPerm (pileCard A i) U V hU_sub hV_sub hcard w ∈ pileCard A i) := fun w =>
    blockPerm_preservesB (pileCard A i) U V hU_sub hV_sub hcard w
  set φ := blockPerm (pileCard A i) U V hU_sub hV_sub hcard
  have e : movedFiber N p n i t A U ≃ movedFiber N p n i t A V :=
    { toFun := fun ⟨d, hA, hU_d⟩ =>
        ⟨d.trans φ, fiber_trans_movedPerm hsum A i t U V hU_sub hV_sub hcard d hA,
          movedCards_trans_movedPerm hsum A i t U V hU_sub hV_sub hcard d hU_d⟩
      invFun := fun ⟨d', hA', hV_d⟩ =>
        ⟨d'.trans φ.symm,
          fiber_trans_movedPerm_symm hsum A i t U V hU_sub hV_sub hcard d' hA',
          movedCards_trans_movedPerm_symm hsum A i t U V hU_sub hV_sub hcard d' hV_d⟩
      left_inv := fun ⟨d, hA, hU_d⟩ => Subtype.ext (by
        apply Equiv.ext
        intro p
        simp [Equiv.trans_apply])
      right_inv := fun ⟨d', hA', hV_d⟩ => Subtype.ext (by
        apply Equiv.ext
        intro p
        simp [Equiv.trans_apply]) }
  exact Fintype.card_congr e


/-- The moved card subset of a fiber deck is a transfer choice. -/
theorem movedCards_mem_powersetCard (hsum : (∑ k, n k) = N) (i : Fin p) (t : Nat)
    (ht : t ≤ n i)
    (A : Allocation N p n) (d : Deck N)
    (hA : ∀ k, (blockCap N p n k).image d = pileCard A k) :
    movedCards N p n i t d ∈ (pileCard A i).powersetCard t := by
  have h1 := movedCards_subset_pileCard (i := i) (t := t) d A hA
  have h2 := movedCards_card hsum ht d
  exact Finset.mem_powersetCard.mpr ⟨h1, h2⟩

/-- The mass of a subset of the fiber under the fiber law. -/
theorem fiberLaw_subset_mass {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty β]
    (observe : β → α) (hsurj : Function.Surjective observe)
    (x : α) (s : Finset β) (hs : s ⊆ FiberDisintegration.fiberSet observe x) :
    (∑ b ∈ s, Dist.mass (FiberDisintegration.fiberLaw observe hsurj x) b) =
      (s.card : Rat) * ((FiberDisintegration.fiberSet observe x).card : Rat)⁻¹ := by
  classical
  have h1 : ∀ b ∈ s, Dist.mass (FiberDisintegration.fiberLaw observe hsurj x) b =
      ((FiberDisintegration.fiberSet observe x).card : Rat)⁻¹ := by
    intro b hb
    have hb' : b ∈ FiberDisintegration.fiberSet observe x := hs hb
    have hb'' : observe b = x := by
      simp only [FiberDisintegration.fiberSet] at hb'
      rw [Finset.mem_filter] at hb'
      exact hb'.2
    simp only [FiberDisintegration.fiberLaw_mass, hb'', if_true]
  calc
    (∑ b ∈ s, Dist.mass (FiberDisintegration.fiberLaw observe hsurj x) b) =
      ∑ b ∈ s, ((FiberDisintegration.fiberSet observe x).card : Rat)⁻¹ := by
      apply Finset.sum_congr rfl
      intro b hb
      exact h1 b hb
    _ = (s.card : Rat) * ((FiberDisintegration.fiberSet observe x).card : Rat)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- `allocationEquiv` preserves the pile card set — owner-preserving. -/
theorem pileCard_allocationEquiv {N p : Nat} {n : Fin p → Nat} (hsum : (∑ i, n i) = N)
    (A : Allocation N p n) (i : Fin p) :
    pileCard (allocationEquiv hsum A) i = pileCard A i := by
  ext x
  simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and]
  have hval : ∀ x, (allocationEquiv hsum A).val x = A.val x := fun x => rfl
  rw [hval x]

/-- The fiber-partition sum: the fiber cardinality of `A` is the sum of the
per-subset fiber cardinalities over all transfer choices. -/
theorem fiber_card_eq_sum_movedFiber (hsum : (∑ k, n k) = N) (i : Fin p) (t : Nat) (ht : t ≤ n i)
    (A : Allocation N p n)
    (hsurj : Function.Surjective (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))) :
    (Finset.univ.filter (fun (d : Deck N) => ∀ k, (blockCap N p n k).image d = pileCard A k)).card =
      ∑ U : TransferChoices A i t, Fintype.card (movedFiber N p n i t A U.1) := by
  classical
  haveI : Nonempty {d : Deck N // ∀ k, (blockCap N p n k).image d = pileCard A k} := by
    obtain ⟨d, hd⟩ := hsurj (allocationEquiv hsum A)
    have h1 := (obsAlloc_eq_iff _ _ _ _).mp hd
    have hd' : ∀ k, (blockCap N p n k).image d = pileCard A k := by
      intro k
      have hk := h1 k
      rw [pileCard_allocationEquiv hsum A k] at hk
      exact hk
    exact ⟨⟨d, hd'⟩⟩
  have hproof : ∀ d : {d : Deck N // ∀ k, (blockCap N p n k).image d = pileCard A k}, movedCards N p n i t d.1 ∈ (pileCard A i).powersetCard t := by
    intro d
    exact movedCards_mem_powersetCard hsum i t ht A d.1 d.2
  have hsum_fiber := FiberDisintegration.sum_fiber_card
    (observe := fun d : {d : Deck N // ∀ k, (blockCap N p n k).image d = pileCard A k} => (⟨movedCards N p n i t d.1, hproof d⟩ : TransferChoices A i t))
  have hcard_fiber : (Fintype.card {d : Deck N // ∀ k, (blockCap N p n k).image d = pileCard A k} : Rat) =
      ∑ U : TransferChoices A i t, (Fintype.card {d : {d : Deck N // ∀ k, (blockCap N p n k).image d = pileCard A k} // (⟨movedCards N p n i t d.1, hproof d⟩ : TransferChoices A i t) = U} : Rat) := by
    rw [← hsum_fiber]
    apply Finset.sum_congr rfl
    intro U _
    rw [Fintype.card_subtype]
    simp only [FiberDisintegration.fiberSet]
  have hcard_moved : ∀ U : TransferChoices A i t,
      Fintype.card {d : {d : Deck N // ∀ k, (blockCap N p n k).image d = pileCard A k} // (⟨movedCards N p n i t d.1, hproof d⟩ : TransferChoices A i t) = U} =
        Fintype.card (movedFiber N p n i t A U.1) := by
    intro U
    have e : {d : {d : Deck N // ∀ k, (blockCap N p n k).image d = pileCard A k} // (⟨movedCards N p n i t d.1, hproof d⟩ : TransferChoices A i t) = U} ≃
        movedFiber N p n i t A U.1 := by
      refine {
        toFun := fun d => ⟨d.1.1, d.1.2, congrArg Subtype.val d.2⟩
        invFun := fun ⟨d, hA, hU_d⟩ => ⟨⟨d, hA⟩, Subtype.ext hU_d⟩
        left_inv := fun ⟨d, hd⟩ => Subtype.ext rfl
        right_inv := fun ⟨d, hA, hU_d⟩ => Subtype.ext rfl }
    exact Fintype.card_congr e
  have hF : (Fintype.card {d : Deck N // ∀ k, (blockCap N p n k).image d = pileCard A k} : Rat) =
      ∑ U : TransferChoices A i t, (Fintype.card (movedFiber N p n i t A U.1) : Rat) := by
    rw [hcard_fiber]
    apply Finset.sum_congr rfl
    intro U _
    rw [hcard_moved U]
  have hfilter_eq : (Finset.univ.filter (fun (d : Deck N) => ∀ k, (blockCap N p n k).image d = pileCard (allocationEquiv hsum A) k)) =
      (Finset.univ.filter (fun (d : Deck N) => ∀ k, (blockCap N p n k).image d = pileCard A k)) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      intro k
      have hk := h k
      rw [pileCard_allocationEquiv hsum A k] at hk
      exact hk
    · intro h
      intro k
      have hk := h k
      rw [pileCard_allocationEquiv hsum A k]
      exact hk
  have hF' : (Finset.univ.filter (fun (d : Deck N) => ∀ k, (blockCap N p n k).image d = pileCard (allocationEquiv hsum A) k)).card =
      ∑ U : TransferChoices A i t, Fintype.card (movedFiber N p n i t A U.1) := by
    rw [hfilter_eq]
    rw [← Fintype.card_subtype]
    exact_mod_cast hF
  exact hF'


/-- The moved card subset of a fiber deck is a transfer choice for the plain
allocation (moved subset belongs to the source pile's `t`-subsets). -/
theorem movedCards_as_transferChoice (hsum : (∑ k, n k) = N) (i : Fin p) (t : Nat)
    (ht : t ≤ n i) (A : Allocation N p n) (d : Deck N)
    (hA : ∀ k, (blockCap N p n k).image d = pileCard A k) :
    (⟨movedCards N p n i t d, movedCards_mem_powersetCard hsum i t ht A d hA⟩ : TransferChoices A i t).val =
      movedCards N p n i t d := rfl

/-- The fiber predicate equality: `obsOld d = allocationEquiv hsum A` iff the per-pile
image equality with the plain allocation. -/
theorem fiber_eq_plain (hsum : (∑ k, n k) = N) (A : Allocation N p n) (d : Deck N) :
    (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) d = allocationEquiv hsum A) ↔
      ∀ k, (blockCap N p n k).image d = pileCard A k := by
  rw [obsAlloc_eq_iff]
  constructor
  · intro h
    intro k
    have hk := h k
    rw [pileCard_allocationEquiv hsum A k] at hk
    exact hk
  · intro h
    intro k
    have hk := h k
    rw [pileCard_allocationEquiv hsum A k]
    exact hk

/-- The transferred allocation identity: the new-layout observed allocation of
the transferred deck is the (plain) transfer allocation of the moved subset,
transported along the new-layout allocation equiv. -/
theorem obsNew_transferDeck_eq (hsum : (∑ k, n k) = N) (hij : i ≠ j) (ht : t ≤ n i)
    (A : Allocation N p n) (d : Deck N)
    (hA : ∀ k, (blockCap N p n k).image d = pileCard A k) :
    obsAlloc (blockCap N p (transferCap n i j t))
        (blockIsPartition N p (transferCap n i j t) (transferCap_sum hsum ht hij))
        (transferDeck hsum hij ht d)
    = allocationEquiv (transferCap_sum hsum ht hij)
        (transferAllocation A (movedCards N p n i t d) j t
          (movedCards_mem_powersetCard hsum i t ht A d hA) hij) := by
  have h1 := transfer_obsAlloc_eq hsum hij ht d A hA
      (movedCards_mem_powersetCard hsum i t ht A d hA)
  rw [h1]
  apply Subtype.ext
  rfl

/-- The fiber-uniform input law pushed forward through the transfer observation is
exactly the transfer kernel applied to the source allocation (transporting the
kernel's output along the new-layout allocation equivalence). This is the
**B3.1 law-side bridge**. -/
theorem fiberUniform_transfer_pushforward (i j : Fin p) (t : Nat)
    (hsum : (∑ k, n k) = N)
    (hij : i ≠ j) (ht : t ≤ n i)
    (A : Allocation N p n)
    (hsurj : Function.Surjective (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum))) :
    ((FiberDisintegration.fiberLaw (obsAlloc (blockCap N p n) (blockIsPartition N p n hsum)) hsurj (allocationEquiv hsum A)).map
      (fun d => obsAlloc (blockCap N p (transferCap n i j t))
        (blockIsPartition N p (transferCap n i j t) (transferCap_sum hsum ht hij))
        (transferDeck hsum hij ht d)))
    = (transferKernel i j t hij ht A).map (allocationEquiv (transferCap_sum hsum ht hij)) := by
  classical
  set obsOld := obsAlloc (blockCap N p n) (blockIsPartition N p n hsum) with hobsOld
  set obsNew := obsAlloc (blockCap N p (transferCap n i j t)) (blockIsPartition N p (transferCap n i j t) (transferCap_sum hsum ht hij)) with hobsNew
  set f := fun d => obsNew (transferDeck hsum hij ht d) with hf
  ext y
  change Dist.mass ((FiberDisintegration.fiberLaw obsOld hsurj (allocationEquiv hsum A)).map f) y =
    Dist.mass ((transferKernel i j t hij ht A).map (allocationEquiv (transferCap_sum hsum ht hij))) y
  haveI : Nonempty (TransferChoices A i t) := TransferChoices.nonempty A i t ht
  have hcomp : (transferKernel i j t hij ht A).map (allocationEquiv (transferCap_sum hsum ht hij)) =
      (GSR.uniformDist (TransferChoices A i t)).map
        (fun U => allocationEquiv (transferCap_sum hsum ht hij)
          (transferAllocation A U.1 j t U.2 hij)) := by
    rw [transferKernel]
    rw [Convexity.StdSimplex.map_map]
  have hinj : Function.Injective (fun U : TransferChoices A i t =>
      allocationEquiv (transferCap_sum hsum ht hij) (transferAllocation A U.1 j t U.2 hij)) := by
    intro W₁ W₂ h
    have h1 : transferAllocation A W₁.1 j t W₁.2 hij = transferAllocation A W₂.1 j t W₂.2 hij :=
      (Equiv.injective (allocationEquiv (transferCap_sum hsum ht hij))) h
    exact transferAllocation_injective A i j t hij h1
  by_cases hB : ∃ U : TransferChoices A i t,
      allocationEquiv (transferCap_sum hsum ht hij)
        (transferAllocation A U.1 j t U.2 hij) = y
  · obtain ⟨U₀, hU₀⟩ := hB
    have hEquiv : {d : Deck N // f d = y ∧ obsOld d = allocationEquiv hsum A} ≃ movedFiber N p n i t A U₀.1 := by
      refine {
        toFun := fun ⟨d, hd⟩ => ⟨d, (fiber_eq_plain hsum A d).mp hd.2, ?_⟩
        invFun := fun ⟨d, hA, hU_d⟩ => ⟨d, ⟨?_, (fiber_eq_plain hsum A d).mpr hA⟩⟩
        left_inv := fun ⟨d, hd⟩ => Subtype.ext rfl
        right_inv := fun ⟨d, hA, hU_d⟩ => Subtype.ext rfl }
      · -- movedCards d = U₀.1
        have h1 : obsNew (transferDeck hsum hij ht d) = y := hd.1
        have h2 : obsNew (transferDeck hsum hij ht d) =
            allocationEquiv (transferCap_sum hsum ht hij)
              (transferAllocation A (movedCards N p n i t d) j t
                (movedCards_mem_powersetCard hsum i t ht A d ((fiber_eq_plain hsum A d).mp hd.2)) hij) :=
          obsNew_transferDeck_eq hsum hij ht A d ((fiber_eq_plain hsum A d).mp hd.2)
        have h3 : allocationEquiv (transferCap_sum hsum ht hij)
            (transferAllocation A (movedCards N p n i t d) j t
              (movedCards_mem_powersetCard hsum i t ht A d ((fiber_eq_plain hsum A d).mp hd.2)) hij) = y :=
          h2.symm.trans h1
        have h4 : allocationEquiv (transferCap_sum hsum ht hij)
            (transferAllocation A (movedCards N p n i t d) j t
              (movedCards_mem_powersetCard hsum i t ht A d ((fiber_eq_plain hsum A d).mp hd.2)) hij) =
            allocationEquiv (transferCap_sum hsum ht hij) (transferAllocation A U₀.1 j t U₀.2 hij) :=
          h3.trans hU₀.symm
        have hinj : Function.Injective (allocationEquiv (transferCap_sum hsum ht hij)) := Equiv.injective _
        have h5 : transferAllocation A (movedCards N p n i t d) j t
            (movedCards_mem_powersetCard hsum i t ht A d ((fiber_eq_plain hsum A d).mp hd.2)) hij =
            transferAllocation A U₀.1 j t U₀.2 hij := hinj h4
        have h6 : (⟨movedCards N p n i t d, movedCards_mem_powersetCard hsum i t ht A d ((fiber_eq_plain hsum A d).mp hd.2)⟩ : TransferChoices A i t) = U₀ :=
          transferAllocation_injective A i j t hij h5
        exact congrArg Subtype.val h6
      · -- f d = y
        have h1 : obsNew (transferDeck hsum hij ht d) =
            allocationEquiv (transferCap_sum hsum ht hij)
              (transferAllocation A (movedCards N p n i t d) j t
                (movedCards_mem_powersetCard hsum i t ht A d hA) hij) :=
          obsNew_transferDeck_eq hsum hij ht A d hA
        have hprop : transferAllocation A (movedCards N p n i t d) j t
            (movedCards_mem_powersetCard hsum i t ht A d hA) hij =
            transferAllocation A U₀.1 j t U₀.2 hij := by
          have hval : (transferAllocation A (movedCards N p n i t d) j t
              (movedCards_mem_powersetCard hsum i t ht A d hA) hij).val =
            (transferAllocation A U₀.1 j t U₀.2 hij).val := by
            simp only [transferAllocation]
            rw [hU_d]
          exact Subtype.ext hval
        show obsNew (transferDeck hsum hij ht d) = y
        rw [h1, hprop, hU₀]
    have hcard_filter : (Finset.univ.filter (fun d => f d = y ∧ obsOld d = allocationEquiv hsum A)).card =
        Fintype.card (movedFiber N p n i t A U₀.1) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr hEquiv
    -- LHS mass
    have hLHS : Dist.mass ((FiberDisintegration.fiberLaw obsOld hsurj (allocationEquiv hsum A)).map f) y =
        (Fintype.card (movedFiber N p n i t A U₀.1) : Rat) * ((FiberDisintegration.fiberSet obsOld (allocationEquiv hsum A)).card : Rat)⁻¹ := by
      rw [Dist.map_mass_eq_univ_fiber]
      simp only [FiberDisintegration.fiberLaw_mass]
      have hsum_eq : (Finset.univ : Finset (Deck N)).sum (fun d =>
          if f d = y then (if obsOld d = allocationEquiv hsum A then ((FiberDisintegration.fiberSet obsOld (allocationEquiv hsum A)).card : Rat)⁻¹ else 0) else 0) =
          (Finset.univ.filter (fun d => f d = y ∧ obsOld d = allocationEquiv hsum A)).card * ((FiberDisintegration.fiberSet obsOld (allocationEquiv hsum A)).card : Rat)⁻¹ := by
        rw [← FiberDisintegration.sum_if_constant]
        apply Finset.sum_congr rfl
        intro d _
        by_cases h1 : f d = y
        · rw [if_pos h1]
          by_cases h2 : obsOld d = allocationEquiv hsum A
          · rw [if_pos h2, if_pos ⟨h1, h2⟩]
          · rw [if_neg h2, if_neg (fun ⟨_, h2'⟩ => h2 h2')]
        · rw [if_neg h1, if_neg (fun ⟨h1', _⟩ => h1 h1')]
      rw [hsum_eq, hcard_filter]
    -- fiberSet card
    have hfiberSetCard : (FiberDisintegration.fiberSet obsOld (allocationEquiv hsum A)).card =
        ∑ U : TransferChoices A i t, Fintype.card (movedFiber N p n i t A U.1) := by
      have hfilter : (Finset.univ.filter (fun d => obsOld d = allocationEquiv hsum A)) =
          (Finset.univ.filter (fun (d : Deck N) => ∀ k, (blockCap N p n k).image d = pileCard A k)) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fiber_eq_plain hsum A d
      rw [FiberDisintegration.fiberSet, hfilter, fiber_card_eq_sum_movedFiber hsum i t ht A hsurj]
    have hfiberSetCard' : (FiberDisintegration.fiberSet obsOld (allocationEquiv hsum A)).card =
        Fintype.card (TransferChoices A i t) * Fintype.card (movedFiber N p n i t A U₀.1) := by
      rw [hfiberSetCard]
      have hEach : ∀ U : TransferChoices A i t,
          Fintype.card (movedFiber N p n i t A U.1) = Fintype.card (movedFiber N p n i t A U₀.1) := by
        intro U
        exact movedFiber_card_eq hsum A i t U.1 U₀.1
          (Finset.mem_powersetCard.mp U.2).1 (Finset.mem_powersetCard.mp U₀.2).1
          (Finset.mem_powersetCard.mp U.2).2 (Finset.mem_powersetCard.mp U₀.2).2
      calc (∑ U : TransferChoices A i t, Fintype.card (movedFiber N p n i t A U.1)) =
          ∑ _U : TransferChoices A i t, Fintype.card (movedFiber N p n i t A U₀.1) :=
            Finset.sum_congr rfl (fun U _ => by rw [hEach U])
        _ = Fintype.card (TransferChoices A i t) * Fintype.card (movedFiber N p n i t A U₀.1) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            exact rfl
    -- RHS mass
    have hRHS : Dist.mass ((transferKernel i j t hij ht A).map (allocationEquiv (transferCap_sum hsum ht hij))) y =
        (Fintype.card (TransferChoices A i t) : Rat)⁻¹ := by
      rw [hcomp]
      rw [GSR.map_injective_uniform_mass _ hinj y]
      rw [ite_eq_left ⟨U₀, hU₀⟩]
    -- arithmetic
    have hcardMF : (Fintype.card (movedFiber N p n i t A U₀.1) : Rat) ≠ 0 := by
      have h1 : (Fintype.card (TransferChoices A i t) * Fintype.card (movedFiber N p n i t A U₀.1) : Nat) =
          (FiberDisintegration.fiberSet obsOld (allocationEquiv hsum A)).card := hfiberSetCard'.symm
      have h2 : (FiberDisintegration.fiberSet obsOld (allocationEquiv hsum A)).card ≠ 0 :=
        Nat.ne_of_gt (FiberDisintegration.fiber_card_pos obsOld hsurj (allocationEquiv hsum A))
      rw [← h1] at h2
      rw [Nat.mul_ne_zero_iff] at h2
      exact_mod_cast h2.2
    have hcardTC : (Fintype.card (TransferChoices A i t) : Rat) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (TransferChoices A i t) ≠ 0)
    rw [hLHS, hRHS, hfiberSetCard', Nat.cast_mul, mul_inv_rev]
    have hcardMF' : (Fintype.card (movedFiber N p n i t A U₀.1) : Rat) ≠ 0 := by exact_mod_cast hcardMF
    have harith : (Fintype.card (movedFiber N p n i t A U₀.1) : Rat) *
        ((Fintype.card (movedFiber N p n i t A U₀.1) : Rat)⁻¹ * (Fintype.card (TransferChoices A i t) : Rat)⁻¹) =
        (Fintype.card (TransferChoices A i t) : Rat)⁻¹ := by
      have hne : (Fintype.card (movedFiber N p n i t A U₀.1) : Rat) ≠ 0 := hcardMF'
      field_simp
    exact harith
  · -- unreachable: no transfer choice maps `y`, so both sides are 0.
    have hempty : (Finset.univ.filter (fun d => f d = y ∧ obsOld d = allocationEquiv hsum A)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ho : obsOld d = allocationEquiv hsum A
      · intro ⟨hf_d, _⟩
        have hUsub : movedCards N p n i t d ∈ Finset.powersetCard t (pileCard A i) :=
          movedCards_mem_powersetCard hsum i t ht A d ((fiber_eq_plain hsum A d).mp ho)
        have hreach : allocationEquiv (transferCap_sum hsum ht hij)
            (transferAllocation A (movedCards N p n i t d) j t hUsub hij) = y := by
          have h1 : obsNew (transferDeck hsum hij ht d) = y := hf_d
          have h2 := obsNew_transferDeck_eq hsum hij ht A d ((fiber_eq_plain hsum A d).mp ho)
          exact h2.symm.trans h1
        exact absurd ⟨⟨movedCards N p n i t d, hUsub⟩, hreach⟩ hB
      · exact fun h => ho h.2
    have hLHS0 : Dist.mass ((FiberDisintegration.fiberLaw obsOld hsurj (allocationEquiv hsum A)).map f) y = 0 := by
      rw [Dist.map_mass_eq_univ_fiber]
      simp only [FiberDisintegration.fiberLaw_mass]
      have hsum_eq : (Finset.univ : Finset (Deck N)).sum (fun d =>
          if f d = y then (if obsOld d = allocationEquiv hsum A then ((FiberDisintegration.fiberSet obsOld (allocationEquiv hsum A)).card : Rat)⁻¹ else 0) else 0) =
          (Finset.univ.filter (fun d => f d = y ∧ obsOld d = allocationEquiv hsum A)).card *
            ((FiberDisintegration.fiberSet obsOld (allocationEquiv hsum A)).card : Rat)⁻¹ := by
        rw [← FiberDisintegration.sum_if_constant]
        apply Finset.sum_congr rfl
        intro d _
        by_cases h1 : f d = y
        · rw [if_pos h1]
          by_cases h2 : obsOld d = allocationEquiv hsum A
          · rw [if_pos h2, if_pos ⟨h1, h2⟩]
          · rw [if_neg h2, if_neg (fun ⟨_, h2'⟩ => h2 h2')]
        · rw [if_neg h1, if_neg (fun ⟨h1', _⟩ => h1 h1')]
      rw [hsum_eq, hempty]
      simp [Finset.card_empty]
    have hRHS0 : Dist.mass ((transferKernel i j t hij ht A).map (allocationEquiv (transferCap_sum hsum ht hij))) y = 0 := by
      rw [hcomp]
      rw [GSR.map_injective_uniform_mass _ hinj y]
      rw [ite_eq_right hB]
    rw [hLHS0, hRHS0]

end FiniteDeck
end Shufflemath
