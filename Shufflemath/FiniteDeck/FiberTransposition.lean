module

public import Shufflemath.FiniteDeck.PhysicalFixedPair
public import Shufflemath.FiniteDeck.BoundaryFiber
public import Shufflemath.FiniteDeck.IdealResetCut
public import Shufflemath.FiberDisintegration
public import Shufflemath.GSR

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open Classical

variable {N p : Nat}
noncomputable def fiberTranspositionRaw (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card))
    (i j : Fin p) (hij : i ≠ j)
    (W_i W_i' : Finset (Fin N)) (W_j W_j' : Finset (Fin N))
    (hWi : W_i ⊆ pileCard A i) (hWi' : W_i' ⊆ pileCard A i)
    (hWj : W_j ⊆ pileCard A j) (hWj' : W_j' ⊆ pileCard A j)
    (hri : Finset.card W_i = Finset.card W_i')
    (hrj : Finset.card W_j = Finset.card W_j') : Fin N → Fin N := fun x =>
  (blockPerm (pileCard A j) W_j W_j' hWj hWj' hrj)
    ((blockPerm (pileCard A i) W_i W_i' hWi hWi' hri) x)

/-- The card-level transposition as an equiv. -/
noncomputable def fiberTransposition (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card))
    (i j : Fin p) (hij : i ≠ j)
    (W_i W_i' : Finset (Fin N)) (W_j W_j' : Finset (Fin N))
    (hWi : W_i ⊆ pileCard A i) (hWi' : W_i' ⊆ pileCard A i)
    (hWj : W_j ⊆ pileCard A j) (hWj' : W_j' ⊆ pileCard A j)
    (hri : Finset.card W_i = Finset.card W_i')
    (hrj : Finset.card W_j = Finset.card W_j') : Equiv.Perm (Fin N) :=
  Equiv.ofBijective
    (fiberTranspositionRaw P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj)
    ⟨fun x y h => by
      have h3 : (blockPerm (pileCard A i) W_i W_i' hWi hWi' hri) x =
                (blockPerm (pileCard A i) W_i W_i' hWi hWi' hri) y := by
        exact (Equiv.injective _) h
      exact (Equiv.injective _) h3,
     fun y => ⟨(blockPerm (pileCard A i) W_i W_i' hWi hWi' hri).symm
                ((blockPerm (pileCard A j) W_j W_j' hWj hWj' hrj).symm y),
              by
                show fiberTranspositionRaw P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj
                  ((blockPerm (pileCard A i) W_i W_i' hWi hWi' hri).symm
                   ((blockPerm (pileCard A j) W_j W_j' hWj hWj' hrj).symm y)) = y
                simp only [fiberTranspositionRaw, Equiv.apply_symm_apply]⟩⟩

/-- Perm-level form of the fix-outside lemma. -/
theorem blockPerm_fix_outside_perm (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) {w : Fin n} (hw : w ∉ B) :
    blockPerm B X' X hX' hX hcard w = w := by
  rw [blockPerm_apply]
  exact blockPermFn_fix_outside B X' X hX' hX hcard hw

/-- The total identity: the sum over all card-set pairs of the preimage card
    equals the total fiber card. -/
theorem pick_fiber_total (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card))
    (i j : Fin p) (k : Nat)
    (z : physicalPick P i k × physicalPick P j k) :
    ∑ W : Finset (Fin N) × Finset (Fin N),
      (Finset.univ.filter
        (fun d' => obsAlloc P hP d' = A ∧ z.1.1.image d' = W.1 ∧ z.2.1.image d' = W.2)).card
    = (Finset.univ.filter (fun d' => obsAlloc P hP d' = A)).card := by
  classical
  have hLHS : ∀ W : Finset (Fin N) × Finset (Fin N),
    (Finset.univ.filter
      (fun d' => obsAlloc P hP d' = A ∧ z.1.1.image d' = W.1 ∧ z.2.1.image d' = W.2)).card
    = ∑ d' ∈ Finset.univ, if (obsAlloc P hP d' = A ∧ z.1.1.image d' = W.1 ∧ z.2.1.image d' = W.2) then 1 else 0 := by
    intro W
    rw [Finset.card_filter]
  have hRHS : (Finset.univ.filter (fun d' => obsAlloc P hP d' = A)).card
    = ∑ d' ∈ Finset.univ, if obsAlloc P hP d' = A then 1 else 0 := by
    rw [Finset.card_filter]
  have h_LHS : ∑ W : Finset (Fin N) × Finset (Fin N),
      (Finset.univ.filter
        (fun d' => obsAlloc P hP d' = A ∧ z.1.1.image d' = W.1 ∧ z.2.1.image d' = W.2)).card
    = ∑ W : Finset (Fin N) × Finset (Fin N),
        ∑ d' ∈ Finset.univ, if (obsAlloc P hP d' = A ∧ z.1.1.image d' = W.1 ∧ z.2.1.image d' = W.2) then 1 else 0 :=
    Finset.sum_congr rfl (fun W _ => hLHS W)
  rw [h_LHS, Finset.sum_comm, hRHS]
  apply Finset.sum_congr rfl
  intro d' _
  by_cases hA : obsAlloc P hP d' = A
  · have hpair : ∀ W : Finset (Fin N) × Finset (Fin N),
        (if (obsAlloc P hP d' = A ∧ z.1.1.image d' = W.1 ∧ z.2.1.image d' = W.2) then 1 else 0) =
        (if (z.1.1.image d', z.2.1.image d') = W then 1 else 0) := by
      intro W
      have hcond_equiv : (obsAlloc P hP d' = A ∧ z.1.1.image d' = W.1 ∧ z.2.1.image d' = W.2) ↔
          (z.1.1.image d', z.2.1.image d') = W := by
        constructor
        · intro ⟨h1, h2, h3⟩
          apply Prod.ext
          · exact h2
          · exact h3
        · intro h
          have h2 := congrArg Prod.fst h
          have h3 := congrArg Prod.snd h
          simp only [Prod.fst, Prod.snd] at h2 h3
          exact ⟨hA, h2, h3⟩
      simp only [hcond_equiv]
    simp only [hpair]
    rw [Finset.sum_ite_eq Finset.univ]
    · simp [hA]
    


  · simp [hA]

theorem fiberTransposition_apply (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card))
    (i j : Fin p) (hij : i ≠ j)
    (W_i W_i' : Finset (Fin N)) (W_j W_j' : Finset (Fin N))
    (hWi : W_i ⊆ pileCard A i) (hWi' : W_i' ⊆ pileCard A i)
    (hWj : W_j ⊆ pileCard A j) (hWj' : W_j' ⊆ pileCard A j)
    (hri : Finset.card W_i = Finset.card W_i')
    (hrj : Finset.card W_j = Finset.card W_j') (x : Fin N) :
    fiberTransposition P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj x =
      (blockPerm (pileCard A j) W_j W_j' hWj hWj' hrj)
        ((blockPerm (pileCard A i) W_i W_i' hWi hWi' hri) x) := rfl


/-- τ fixes everything outside the picked piles. -/
theorem fiberTransposition_fixes_outside (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card))
    (i j : Fin p) (hij : i ≠ j)
    (W_i W_i' : Finset (Fin N)) (W_j W_j' : Finset (Fin N))
    (hWi : W_i ⊆ pileCard A i) (hWi' : W_i' ⊆ pileCard A i)
    (hWj : W_j ⊆ pileCard A j) (hWj' : W_j' ⊆ pileCard A j)
    (hri : Finset.card W_i = Finset.card W_i')
    (hrj : Finset.card W_j = Finset.card W_j') (x : Fin N)
    (hxout : x ∉ pileCard A i ∧ x ∉ pileCard A j) :
    fiberTransposition P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj x = x := by
  show fiberTranspositionRaw P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj x = x
  simp only [fiberTranspositionRaw, blockPerm_apply]
  rw [blockPermFn_fix_outside (pileCard A i) W_i W_i' hWi hWi' hri hxout.1]
  rw [blockPermFn_fix_outside (pileCard A j) W_j W_j' hWj hWj' hrj hxout.2]

theorem fiberTransposition_image_Wi (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card))
    (i j : Fin p) (hij : i ≠ j)
    (W_i W_i' : Finset (Fin N)) (W_j W_j' : Finset (Fin N))
    (hWi : W_i ⊆ pileCard A i) (hWi' : W_i' ⊆ pileCard A i)
    (hWj : W_j ⊆ pileCard A j) (hWj' : W_j' ⊆ pileCard A j)
    (hri : Finset.card W_i = Finset.card W_i')
    (hrj : Finset.card W_j = Finset.card W_j') :
    W_i.image (fiberTransposition P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj) = W_i' := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    rw [← hxy]
    have hXi : x ∈ W_i := hx
    -- τ_i(x) ∈ W_i'
    have h1 : (blockPerm (pileCard A i) W_i W_i' hWi hWi' hri) x ∈ W_i' := by
      simp only [blockPerm_apply]
      rw [blockPermFn_apply_of_mem_X' (pileCard A i) W_i W_i' hWi hWi' hri hXi]
      exact (equivXX W_i W_i' hri ⟨x, hXi⟩).2
    -- τ_j fixes τ_i(x)
    have h2 : (blockPerm (pileCard A j) W_j W_j' hWj hWj' hrj) ((blockPerm (pileCard A i) W_i W_i' hWi hWi' hri) x) =
              (blockPerm (pileCard A i) W_i W_i' hWi hWi' hri) x := by
      have hxout : (blockPerm (pileCard A i) W_i W_i' hWi hWi' hri) x ∉ pileCard A j := by
        have hmem : (blockPerm (pileCard A i) W_i W_i' hWi hWi' hri) x ∈ W_i' := h1
        exact (Finset.disjoint_left.mp (pileCard_disjoint A hij)) (hWi' hmem)
      rw [blockPerm_fix_outside_perm (pileCard A j) W_j W_j' hWj hWj' hrj hxout]
    rw [fiberTransposition_apply P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj x]
    rw [h2]
    exact h1
  · rw [Finset.card_image_of_injective _ (Equiv.injective _), hri]

theorem fiberTransposition_preserves_pileCard (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card))
    (i j : Fin p) (hij : i ≠ j)
    (W_i W_i' : Finset (Fin N)) (W_j W_j' : Finset (Fin N))
    (hWi : W_i ⊆ pileCard A i) (hWi' : W_i' ⊆ pileCard A i)
    (hWj : W_j ⊆ pileCard A j) (hWj' : W_j' ⊆ pileCard A j)
    (hri : Finset.card W_i = Finset.card W_i')
    (hrj : Finset.card W_j = Finset.card W_j') (ℓ : Fin p) :
    (pileCard A ℓ).image (fiberTransposition P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj) = pileCard A ℓ := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    rw [← hxy]
    rw [fiberTransposition_apply P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj x]
    by_cases hℓi : ℓ = i
    · rw [hℓi] at hx ⊢
      have hxpile : x ∈ pileCard A i := hx
      have h1 : (blockPerm (pileCard A i) W_i W_i' hWi hWi' hri) x ∈ pileCard A i :=
        (blockPerm_preservesB (pileCard A i) W_i W_i' hWi hWi' hri x).mp hxpile
      have hxout : (blockPerm (pileCard A i) W_i W_i' hWi hWi' hri) x ∉ pileCard A j :=
        Finset.disjoint_left.mp (pileCard_disjoint A hij) h1
      rw [blockPerm_fix_outside_perm (pileCard A j) W_j W_j' hWj hWj' hrj hxout]
      exact h1
    · by_cases hℓj : ℓ = j
      · rw [hℓj] at hx ⊢
        have hxpile : x ∈ pileCard A j := hx
        have hxout : x ∉ pileCard A i :=
          Finset.disjoint_right.mp (pileCard_disjoint A hij) hxpile
        rw [blockPerm_fix_outside_perm (pileCard A i) W_i W_i' hWi hWi' hri hxout]
        exact (blockPerm_preservesB (pileCard A j) W_j W_j' hWj hWj' hrj x).mp hxpile
      · -- ℓ ∉ {i, j}
        have hxnoti : x ∉ pileCard A i :=
          Finset.disjoint_left.mp (pileCard_disjoint A hℓi) hx
        rw [blockPerm_fix_outside_perm (pileCard A i) W_i W_i' hWi hWi' hri hxnoti]
        have hxnotj : x ∉ pileCard A j :=
          Finset.disjoint_left.mp (pileCard_disjoint A hℓj) hx
        rw [blockPerm_fix_outside_perm (pileCard A j) W_j W_j' hWj hWj' hrj hxnotj]
        exact hx
  · rw [Finset.card_image_of_injective _ (Equiv.injective _)]

theorem fiberTransposition_image_Wj (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card))
    (i j : Fin p) (hij : i ≠ j)
    (W_i W_i' : Finset (Fin N)) (W_j W_j' : Finset (Fin N))
    (hWi : W_i ⊆ pileCard A i) (hWi' : W_i' ⊆ pileCard A i)
    (hWj : W_j ⊆ pileCard A j) (hWj' : W_j' ⊆ pileCard A j)
    (hri : Finset.card W_i = Finset.card W_i')
    (hrj : Finset.card W_j = Finset.card W_j') :
    W_j.image (fiberTransposition P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj) = W_j' := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    rw [← hxy]
    have hWjx : x ∈ W_j := hx
    have hxmem : x ∈ pileCard A j := hWj hWjx
    have hxout : x ∉ pileCard A i :=
      Finset.disjoint_right.mp (pileCard_disjoint A hij) hxmem
    rw [fiberTransposition_apply P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj x]
    rw [blockPerm_fix_outside_perm (pileCard A i) W_i W_i' hWi hWi' hri hxout]
    have h1 : (blockPerm (pileCard A j) W_j W_j' hWj hWj' hrj) x ∈ W_j' := by
      simp only [blockPerm_apply]
      rw [blockPermFn_apply_of_mem_X' (pileCard A j) W_j W_j' hWj hWj' hrj hWjx]
      exact (equivXX W_j W_j' hrj ⟨x, hWjx⟩).2
    exact h1
  · rw [Finset.card_image_of_injective _ (Equiv.injective _), hrj]

theorem image_trans_image (S : Finset (Fin N)) (τ : Equiv.Perm (Fin N)) (d : Deck N) :
    S.image (fun x => (d.trans τ) x) = (S.image d).image τ := by
  ext y
  simp only [Finset.mem_image, Equiv.trans_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨d x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

theorem image_symm_preserves (τ : Equiv.Perm (Fin N)) (S : Finset (Fin N))
    (h : S.image τ = S) : S.image τ.symm = S := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, hτ⟩ := Finset.mem_image.mp hy
    have hx2 : x ∈ S.image τ := h.symm ▸ hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_image.mp hx2
    have hzy : y = z := by
      have h1 : τ.symm (τ z) = z := τ.symm_apply_apply z
      rw [hxz, hτ] at h1
      exact h1
    rw [hzy]
    exact hz
  · rw [Finset.card_image_of_injective _ (Equiv.injective _)]

theorem obsAlloc_trans (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card)) (τ : Equiv.Perm (Fin N))
    (hpreserve : ∀ ℓ, (pileCard A ℓ).image τ = pileCard A ℓ)
    (d' : Deck N) (hA : obsAlloc P hP d' = A) :
    obsAlloc P hP (d'.trans τ) = A := by
  rw [obsAlloc_eq_iff]
  intro ℓ
  have hAℓ : (P ℓ).image d' = pileCard A ℓ :=
    (obsAlloc_eq_iff P hP d' A |>.mp hA) ℓ
  rw [image_trans_image, hAℓ, hpreserve ℓ]

theorem deck_trans_injective (τ : Equiv.Perm (Fin N)) (d e : Deck N) :
    d.trans τ = e.trans τ → d = e := by
  intro h
  apply Equiv.ext
  intro x
  have h2 : τ (d x) = τ (e x) := by
    have hxy := congrArg (fun f => f x) h
    rw [Equiv.trans_apply] at hxy
    exact hxy
  exact τ.injective h2

noncomputable def cardPreimage (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card))
    (i j : Fin p) (k : Nat)
    (z : physicalPick P i k × physicalPick P j k)
    (W_i : Finset (Fin N)) (W_j : Finset (Fin N)) : Type :=
  {d' : Deck N // obsAlloc P hP d' = A ∧ z.1.1.image d' = W_i ∧ z.2.1.image d' = W_j}

theorem image_trans_picks (τ : Equiv.Perm (Fin N))
    (z : physicalPick P i k × physicalPick P j k)
    (d' : Deck N) (W_i : Finset (Fin N)) (W_i' : Finset (Fin N))
    (h1 : z.1.1.image d' = W_i) (hWi : W_i.image τ = W_i') :
    z.1.1.image (d'.trans τ) = W_i' := by
  rw [image_trans_image, h1, hWi]

theorem image_trans_picks_symm (τ : Equiv.Perm (Fin N))
    (z : physicalPick P i k × physicalPick P j k)
    (d' : Deck N) (W_i' : Finset (Fin N)) (W_i : Finset (Fin N))
    (h1 : z.1.1.image d' = W_i') (hWi : W_i'.image τ.symm = W_i) :
    z.1.1.image (d'.trans τ.symm) = W_i := by
  rw [image_trans_image, h1, hWi]

theorem image_symm_of_image (τ : Equiv.Perm (Fin N)) (W W' : Finset (Fin N))
    (h : W.image τ = W') : W'.image τ.symm = W := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hτ⟩ := Finset.mem_image.mp hy
    have hx2 : x ∈ W.image τ := h.symm ▸ hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_image.mp hx2
    have hzy : y = z := by
      have h1 : τ.symm (τ z) = z := τ.symm_apply_apply z
      rw [hxz, hτ] at h1
      exact h1
    rw [hzy]
    exact hz
  · intro hy
    exact Finset.mem_image.mpr ⟨τ y, by rw [← h]; exact Finset.mem_image.mpr ⟨y, hy, rfl⟩, τ.symm_apply_apply y⟩


theorem image_trans_pick (τ : Equiv.Perm (Fin N))
    (U : Finset (Fin N)) (d' : Deck N) (W : Finset (Fin N)) (W' : Finset (Fin N))
    (h1 : U.image d' = W) (hW : W.image τ = W') :
    U.image (d'.trans τ) = W' := by
  rw [image_trans_image, h1, hW]

theorem image_trans_pick_symm (τ : Equiv.Perm (Fin N))
    (U : Finset (Fin N)) (d' : Deck N) (W' : Finset (Fin N)) (W : Finset (Fin N))
    (h1 : U.image d' = W') (hW : W'.image τ.symm = W) :
    U.image (d'.trans τ.symm) = W := by
  rw [image_trans_image, h1, hW]


/-- The constancy bijection: card-picks `W_i, W_j` → `W_i', W_j'` map decks bijectively. -/

noncomputable def constancyEquiv (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card))
    (i j : Fin p) (hij : i ≠ j) (k : Nat)
    (z : physicalPick P i k × physicalPick P j k)
    (W_i W_i' : Finset (Fin N)) (W_j W_j' : Finset (Fin N))
    (hWi : W_i ⊆ pileCard A i) (hWi' : W_i' ⊆ pileCard A i)
    (hWj : W_j ⊆ pileCard A j) (hWj' : W_j' ⊆ pileCard A j)
    (hri : Finset.card W_i = Finset.card W_i')
    (hrj : Finset.card W_j = Finset.card W_j') :
    cardPreimage P hP A i j k z W_i W_j ≃ cardPreimage P hP A i j k z W_i' W_j' := by
  classical
  let τ := fiberTransposition P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj
  have hpreserve : ∀ ℓ, (pileCard A ℓ).image τ = pileCard A ℓ :=
    fun ℓ => fiberTransposition_preserves_pileCard P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj ℓ
  have hpreserve_symm : ∀ ℓ, (pileCard A ℓ).image τ.symm = pileCard A ℓ :=
    fun ℓ => image_symm_preserves τ (pileCard A ℓ) (hpreserve ℓ)
  have hWi_image : W_i.image τ = W_i' :=
    fiberTransposition_image_Wi P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj
  have hWj_image : W_j.image τ = W_j' :=
    fiberTransposition_image_Wj P hP A i j hij W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj
  have hWi_symm : W_i'.image τ.symm = W_i := image_symm_of_image τ W_i W_i' hWi_image
  have hWj_symm : W_j'.image τ.symm = W_j := image_symm_of_image τ W_j W_j' hWj_image
  exact Equiv.ofBijective
    (fun d' => ⟨d'.1.trans τ,
      let hA := d'.2.1
      let h1 := d'.2.2.1
      let h2 := d'.2.2.2
      ⟨obsAlloc_trans P hP A τ hpreserve d'.1 hA,
       image_trans_pick τ z.1.1 d'.1 W_i W_i' h1 hWi_image,
       image_trans_pick τ z.2.1 d'.1 W_j W_j' h2 hWj_image⟩⟩)
    ⟨fun a b h => by
      apply Subtype.ext
      exact deck_trans_injective τ _ _ (Subtype.ext_iff.mp h),
     fun c => ⟨⟨c.1.trans τ.symm,
        let hA := c.2.1
        let h1 := c.2.2.1
        let h2 := c.2.2.2
        ⟨obsAlloc_trans P hP A τ.symm hpreserve_symm c.1 hA,
         image_trans_pick_symm τ z.1.1 c.1 W_i' W_i h1 hWi_symm,
         image_trans_pick_symm τ z.2.1 c.1 W_j' W_j h2 hWj_symm⟩⟩, by
       apply Subtype.ext
       show (c.1.trans τ.symm).trans τ = c.1
       apply Equiv.ext
       intro x
       simp only [Equiv.trans_apply]
       exact τ.apply_symm_apply (c.1 x)⟩⟩

theorem pick_card_constancy (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (A : Allocation N p (fun i => (P i).card))
    (i j : Fin p) (hij : i ≠ j) (k : Nat)
    (z : physicalPick P i k × physicalPick P j k)
    (W_i W_i' : Finset (Fin N)) (W_j W_j' : Finset (Fin N))
    (hWi : W_i ⊆ pileCard A i) (hWi' : W_i' ⊆ pileCard A i)
    (hWj : W_j ⊆ pileCard A j) (hWj' : W_j' ⊆ pileCard A j)
    (hri : Finset.card W_i = Finset.card W_i')
    (hrj : Finset.card W_j = Finset.card W_j') :
    Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧ z.1.1.image d' = W_i ∧ z.2.1.image d' = W_j} =
    Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧ z.1.1.image d' = W_i' ∧ z.2.1.image d' = W_j'} := by
  classical
  refine Fintype.card_congr (constancyEquiv P hP A i j hij k z W_i W_i' W_j W_j' hWi hWi' hWj hWj' hri hrj)

/-- **The reset-before-cut observation square.** The ideal reset followed by the
deterministic position swap, pushed through the allocation observation, is the same
kernel as the allocation observation followed by the allocation-level fixed-pair kernel.
The deterministic swap commutes with the lumpability observation. -/
theorem fixedPositionSwap_afterReset_obs_square
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (hki : k ≤ (P i).card) (hkj : k ≤ (P j).card)
    (z : physicalPick P i k × physicalPick P j k) :
    FiniteKernel.comp (FiniteKernel.comp (sourceIdealResetKernel P hP)
      (FiniteKernel.deterministic (fun d : Deck N => (physicalSwapEquiv P hP i j k hij z).trans d)))
      (FiniteKernel.deterministic (obsAlloc P hP)) =
    FiniteKernel.comp (FiniteKernel.deterministic (obsAlloc P hP))
      (fun A => fixedPairKernel A i j k hij hki hkj) := by
  classical
  funext e
  change FiniteKernel.apply
      (FiniteKernel.apply (sourceIdealResetKernel P hP e)
        (FiniteKernel.deterministic (fun d : Deck N => (physicalSwapEquiv P hP i j k hij z).trans d)))
      (FiniteKernel.deterministic (obsAlloc P hP)) =
    FiniteKernel.apply (Dist.pointMass (obsAlloc P hP e))
      (fun A => fixedPairKernel A i j k hij hki hkj)
  rw [GSR.apply_deterministic, GSR.apply_deterministic]
  rw [Convexity.StdSimplex.map_map]
  ext B
  change Dist.mass (Convexity.StdSimplex.map
      (fun d' => obsAlloc P hP (Equiv.trans (physicalSwapEquiv P hP i j k hij z) d'))
      (sourceIdealResetKernel P hP e)) B =
    Dist.mass (FiniteKernel.apply (Dist.pointMass (obsAlloc P hP e))
      (fun A => fixedPairKernel A i j k hij hki hkj)) B
  rw [Dist.map_mass_eq_univ_fiber, FiniteKernel.apply_pointMass]
  simp only [sourceIdealResetKernel, FiberDisintegration.fiberLaw_mass]
  set A := obsAlloc P hP e with hAe
  set Cf := (FiberDisintegration.fiberSet (obsAlloc P hP) A).card with hCf
  have hif : ∀ d' : Deck N, (if obsAlloc P hP (Equiv.trans (physicalSwapEquiv P hP i j k hij z) d') = B then
      (if obsAlloc P hP d' = A then (Cf : Rat)⁻¹ else 0) else 0) =
      (if (obsAlloc P hP d' = A ∧ obsAlloc P hP (Equiv.trans (physicalSwapEquiv P hP i j k hij z) d') = B)
        then (Cf : Rat)⁻¹ else 0) := by
    intro d'
    by_cases h1 : obsAlloc P hP (Equiv.trans (physicalSwapEquiv P hP i j k hij z) d') = B
    · by_cases h2 : obsAlloc P hP d' = A
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  rw [show (∑ d' : Deck N, (if obsAlloc P hP (Equiv.trans (physicalSwapEquiv P hP i j k hij z) d') = B then
      (if obsAlloc P hP d' = A then (Cf : Rat)⁻¹ else 0) else 0)) =
      ∑ d' : Deck N, (if (obsAlloc P hP d' = A ∧ obsAlloc P hP (Equiv.trans (physicalSwapEquiv P hP i j k hij z) d') = B)
        then (Cf : Rat)⁻¹ else 0) from Finset.sum_congr rfl (fun d' _ => hif d')]
  rw [FiberDisintegration.sum_if_constant _ _ _]
  -- now: ↑{d' | obsAlloc d' = A ∧ obsAlloc(swap d') = B}.card * (↑Cf)⁻¹ = (fixedPairKernel A ...).mass B
  -- handle the two cases
  by_cases hExists : ∃ z', fixedPairAlloc A i j k hij z' = B
  · -- B in range
    obtain ⟨z₀, hz₀⟩ := hExists
    -- the filter equals the constraint set {d' : obsAlloc d' = A ∧ picks d' = z₀}
    have hset : Finset.univ.filter
        (fun d' => obsAlloc P hP d' = A ∧ obsAlloc P hP (Equiv.trans (physicalSwapEquiv P hP i j k hij z) d') = B) =
        Finset.univ.filter
        (fun d' => obsAlloc P hP d' = A ∧
          positionCardPick P hP d' i k z.1 = z₀.1 ∧ positionCardPick P hP d' j k z.2 = z₀.2) := by
      apply Finset.filter_congr
      intro d' _
      constructor
      · intro ⟨hA2, hB⟩
        have hswap := obsAlloc_physicalSwap P hP d' i j k hij z
        rw [hA2] at hswap
        have hfb : fixedPairAlloc A i j k hij
            (positionCardPick P hP d' i k z.1, positionCardPick P hP d' j k z.2) = B := by
          rw [← hswap]; exact hB
        have hzeq : (positionCardPick P hP d' i k z.1, positionCardPick P hP d' j k z.2) = z₀ :=
          fixedPairAlloc_injective A i j k hij (hfb.trans hz₀.symm)
        exact ⟨hA2, congrArg Prod.fst hzeq, congrArg Prod.snd hzeq⟩
      · intro ⟨hA2, hz1, hz2⟩
        have hswap := obsAlloc_physicalSwap P hP d' i j k hij z
        rw [hA2] at hswap
        rw [hz1, hz2, hz₀] at hswap
        exact ⟨hA2, hswap⟩
    rw [hset]
    have hfilter_eq : Finset.univ.filter
        (fun d' => obsAlloc P hP d' = A ∧
          positionCardPick P hP d' i k z.1 = z₀.1 ∧ positionCardPick P hP d' j k z.2 = z₀.2) =
        Finset.univ.filter
        (fun d' => obsAlloc P hP d' = A ∧
          z.1.1.image d' = mapPick A i z₀.1 ∧ z.2.1.image d' = mapPick A j z₀.2) := by
      apply Finset.filter_congr
      intro d' _
      constructor
      · intro ⟨hA2, hz1, hz2⟩
        have hmap1 : z.1.1.image d' = mapPick A i z₀.1 := by
          have hmap := mapPick_positionCardPick P hP d' i k z.1
          rw [hA2] at hmap
          rw [hz1] at hmap
          exact hmap.symm
        have hmap2 : z.2.1.image d' = mapPick A j z₀.2 := by
          have hmap := mapPick_positionCardPick P hP d' j k z.2
          rw [hA2] at hmap
          rw [hz2] at hmap
          exact hmap.symm
        exact ⟨hA2, hmap1, hmap2⟩
      · intro ⟨hA2, hmap1, hmap2⟩
        have hmap1' := mapPick_positionCardPick P hP d' i k z.1
        rw [hA2] at hmap1'
        have hz1 : positionCardPick P hP d' i k z.1 = z₀.1 := by
          apply (mapPick_injective A i k)
          rw [hmap1', hmap1]
        have hmap2' := mapPick_positionCardPick P hP d' j k z.2
        rw [hA2] at hmap2'
        have hz2 : positionCardPick P hP d' j k z.2 = z₀.2 := by
          apply (mapPick_injective A j k)
          rw [hmap2', hmap2]
        exact ⟨hA2, hz1, hz2⟩
    have hset_card := congrArg Finset.card hfilter_eq
    rw [hset_card]
    -- the constrained card via the total identity + constancy
    have hsum_picks : ∑ uv : Pick ((P i).card) k × Pick ((P j).card) k,
        Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
          z.2.1.image d' = mapPick A j uv.2} = Cf := by
      classical
      have hsubtype : ∀ uv : Pick ((P i).card) k × Pick ((P j).card) k,
          Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
            z.2.1.image d' = mapPick A j uv.2} =
          (Finset.univ.filter (fun d' => obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
            z.2.1.image d' = mapPick A j uv.2)).card := by
        intro uv
        rw [Fintype.card_subtype]
      rw [show ∑ uv : Pick ((P i).card) k × Pick ((P j).card) k,
          Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
            z.2.1.image d' = mapPick A j uv.2} =
        ∑ uv : Pick ((P i).card) k × Pick ((P j).card) k,
          (Finset.univ.filter (fun d' => obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
            z.2.1.image d' = mapPick A j uv.2)).card from
        Finset.sum_congr rfl (fun uv _ => hsubtype uv)]
      rw [show ∑ uv : Pick ((P i).card) k × Pick ((P j).card) k,
          (Finset.univ.filter (fun d' => obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
            z.2.1.image d' = mapPick A j uv.2)).card =
        ∑ uv : Pick ((P i).card) k × Pick ((P j).card) k,
          ∑ d' : Deck N, if (obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
            z.2.1.image d' = mapPick A j uv.2) then 1 else 0 from
        Finset.sum_congr rfl (fun uv _ => by
          rw [Finset.card_filter])]
      rw [Finset.sum_comm]
      have hinner : ∀ d' : Deck N,
          (∑ uv : Pick ((P i).card) k × Pick ((P j).card) k,
            if (obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
                z.2.1.image d' = mapPick A j uv.2)
            then 1 else 0) = (if obsAlloc P hP d' = A then 1 else 0) := by
        intro d'
        by_cases hA : obsAlloc P hP d' = A
        · have hmap1 : mapPick A i (positionCardPick P hP d' i k z.1) = z.1.1.image d' := by
            have := mapPick_positionCardPick P hP d' i k z.1
            rw [hA] at this
            exact this
          have hmap2 : mapPick A j (positionCardPick P hP d' j k z.2) = z.2.1.image d' := by
            have := mapPick_positionCardPick P hP d' j k z.2
            rw [hA] at this
            exact this
          have huniq : ∀ uv : Pick ((P i).card) k × Pick ((P j).card) k,
              (obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
                z.2.1.image d' = mapPick A j uv.2) →
              uv = (positionCardPick P hP d' i k z.1, positionCardPick P hP d' j k z.2) := by
            intro uv ⟨_, h1, h2⟩
            have hu : uv.1 = positionCardPick P hP d' i k z.1 := by
              have hm : mapPick A i uv.1 = mapPick A i (positionCardPick P hP d' i k z.1) := by
                rw [← h1, hmap1]
              exact mapPick_injective A i k hm
            have hv : uv.2 = positionCardPick P hP d' j k z.2 := by
              have hm : mapPick A j uv.2 = mapPick A j (positionCardPick P hP d' j k z.2) := by
                rw [← h2, hmap2]
              exact mapPick_injective A j k hm
            exact Prod.ext hu hv
          have hsum1 : (∑ uv : Pick ((P i).card) k × Pick ((P j).card) k,
              if (obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
                  z.2.1.image d' = mapPick A j uv.2) then 1 else 0) = 1 := by
            have hmem : (positionCardPick P hP d' i k z.1, positionCardPick P hP d' j k z.2) ∈
                (Finset.univ : Finset (Pick ((P i).card) k × Pick ((P j).card) k)) :=
              Finset.mem_univ _
            rw [Finset.sum_eq_single _ (fun uv hu hnot => by
              by_cases hcond : obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
                z.2.1.image d' = mapPick A j uv.2
              · exact absurd (huniq uv hcond) hnot
              · simp [hcond]) (fun hnotmem => by exact (hnotmem hmem).elim)]
            simp [hA, hmap1.symm, hmap2.symm]
          rw [hsum1]
          simp [hA]
        · simp [hA]
      rw [show (∑ d' : Deck N, (∑ uv : Pick ((P i).card) k × Pick ((P j).card) k,
            if (obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
                z.2.1.image d' = mapPick A j uv.2) then 1 else 0))
          = ∑ d' : Deck N, (if obsAlloc P hP d' = A then 1 else 0) from
        Finset.sum_congr rfl (fun d' _ => hinner d')]
      rw [← Finset.card_filter]
      rfl
    -- now the constrained card = Cf / num_pairs
    have hcard_canon : Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧
        z.1.1.image d' = mapPick A i z₀.1 ∧ z.2.1.image d' = mapPick A j z₀.2} *
        Fintype.card (Pick ((P i).card) k × Pick ((P j).card) k) = Cf := by
      have hsum_eq : ∑ uv : Pick ((P i).card) k × Pick ((P j).card) k,
          Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
            z.2.1.image d' = mapPick A j uv.2}
        = Fintype.card (Pick ((P i).card) k × Pick ((P j).card) k) *
          Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧
            z.1.1.image d' = mapPick A i z₀.1 ∧ z.2.1.image d' = mapPick A j z₀.2} := by
        have hcong : ∀ uv : Pick ((P i).card) k × Pick ((P j).card) k,
            Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
              z.2.1.image d' = mapPick A j uv.2} =
            Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i z₀.1 ∧
              z.2.1.image d' = mapPick A j z₀.2} := fun uv =>
          pick_card_constancy P hP A i j hij k z
            (mapPick A i uv.1) (mapPick A i z₀.1) (mapPick A j uv.2) (mapPick A j z₀.2)
            (mapPick_subset A i uv.1) (mapPick_subset A i z₀.1)
            (mapPick_subset A j uv.2) (mapPick_subset A j z₀.2)
            (by rw [mapPick_card A i uv.1, mapPick_card A i z₀.1])
            (by rw [mapPick_card A j uv.2, mapPick_card A j z₀.2])
        calc ∑ uv : Pick ((P i).card) k × Pick ((P j).card) k,
            Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i uv.1 ∧
              z.2.1.image d' = mapPick A j uv.2}
          = ∑ uv : Pick ((P i).card) k × Pick ((P j).card) k,
            Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i z₀.1 ∧
              z.2.1.image d' = mapPick A j z₀.2} :=
            Finset.sum_congr rfl (fun uv _ => hcong uv)
          _ = Fintype.card (Pick ((P i).card) k × Pick ((P j).card) k) *
            Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i z₀.1 ∧
              z.2.1.image d' = mapPick A j z₀.2} := by
            rw [Finset.sum_const, Finset.card_univ]
            rfl
      rw [mul_comm, ← hsum_eq, ← hsum_picks]
    have hset_card_subtype : (Finset.univ.filter
        (fun d' => obsAlloc P hP d' = A ∧ z.1.1.image d' = mapPick A i z₀.1 ∧
          z.2.1.image d' = mapPick A j z₀.2)).card =
        Fintype.card {d' : Deck N // obsAlloc P hP d' = A ∧
          z.1.1.image d' = mapPick A i z₀.1 ∧ z.2.1.image d' = mapPick A j z₀.2} := by
      rw [Fintype.card_subtype]
    have hset_card_swap : (Finset.univ.filter
        (fun d' => obsAlloc P hP d' = A ∧
          obsAlloc P hP (Equiv.trans (physicalSwapEquiv P hP i j k hij z) d') = B)).card =
        (Finset.univ.filter
          (fun d' => obsAlloc P hP d' = A ∧
            positionCardPick P hP d' i k z.1 = z₀.1 ∧ positionCardPick P hP d' j k z.2 = z₀.2)).card :=
      congrArg Finset.card hset
    -- the final arithmetic
    have hmass_lhs : (Finset.univ.filter (fun d' => obsAlloc P hP d' = A ∧
        z.1.1.image d' = mapPick A i z₀.1 ∧ z.2.1.image d' = mapPick A j z₀.2)).card * (↑Cf)⁻¹ =
        (Fintype.card (Pick ((P i).card) k × Pick ((P j).card) k) : Rat)⁻¹ := by
      have hCf_pos : (0 : Rat) < (Cf : Rat) := by
        have hpos : (0 : Nat) < Cf := by
          have hh := FiberDisintegration.fiber_card_pos (obsAlloc P hP) (obsAlloc_surj P hP) A
          rw [hCf]
          exact hh
        exact_mod_cast hpos
      have hconst : ((Finset.univ.filter (fun d' => obsAlloc P hP d' = A ∧
          z.1.1.image d' = mapPick A i z₀.1 ∧ z.2.1.image d' = mapPick A j z₀.2)).card : Rat) =
          (Cf : Rat) / (Fintype.card (Pick ((P i).card) k × Pick ((P j).card) k) : Rat) := by
        have h := hcard_canon
        rw [← hset_card_subtype] at h
        have h2 : ((Finset.univ.filter (fun d' => obsAlloc P hP d' = A ∧
            z.1.1.image d' = mapPick A i z₀.1 ∧ z.2.1.image d' = mapPick A j z₀.2)).card : Rat) *
            (Fintype.card (Pick ((P i).card) k × Pick ((P j).card) k) : Rat) = (Cf : Rat) := by
          exact_mod_cast h
        have hnnum : (Fintype.card (Pick ((P i).card) k × Pick ((P j).card) k) : Rat) ≠ 0 := by
          have hne : Nonempty (Pick ((P i).card) k × Pick ((P j).card) k) :=
            ⟨((Pick.nonempty _ _ hki).some, (Pick.nonempty _ _ hkj).some)⟩
          exact_mod_cast (Fintype.card_ne_zero (α := Pick ((P i).card) k × Pick ((P j).card) k))
        rw [div_eq_mul_inv]
        field_simp
        exact h2
      calc ((Finset.univ.filter (fun d' => obsAlloc P hP d' = A ∧
            z.1.1.image d' = mapPick A i z₀.1 ∧ z.2.1.image d' = mapPick A j z₀.2)).card : Rat) * (↑Cf)⁻¹
        = (Cf : Rat) / (Fintype.card (Pick ((P i).card) k × Pick ((P j).card) k) : Rat) * (↑Cf)⁻¹ := by
            rw [hconst]
        _ = (Fintype.card (Pick ((P i).card) k × Pick ((P j).card) k) : Rat)⁻¹ := by
            field_simp
    rw [hmass_lhs]
    -- RHS
    rw [fixedPairKernel_mass]
    rw [if_pos ⟨z₀, hz₀⟩]
  · -- B not in range
    have hnot_in_range : ¬ ∃ z', fixedPairAlloc A i j k hij z' = B := hExists
    have hfilter_empty : Finset.univ.filter
        (fun d' => obsAlloc P hP d' = A ∧ obsAlloc P hP (Equiv.trans (physicalSwapEquiv P hP i j k hij z) d') = B) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d' hmem
      simp only [Finset.mem_filter, Finset.mem_univ] at hmem
      obtain ⟨_, hcond⟩ := hmem
      obtain ⟨hA2, hB⟩ := hcond
      have hswap := obsAlloc_physicalSwap P hP d' i j k hij z
      rw [hA2] at hswap
      have hfb : fixedPairAlloc A i j k hij
          (positionCardPick P hP d' i k z.1, positionCardPick P hP d' j k z.2) = B := by
        rw [← hswap]; exact hB
      exact absurd ⟨_, hfb⟩ hnot_in_range
    rw [hfilter_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    rw [fixedPairKernel_mass]
    rw [if_neg hnot_in_range]
end FiniteDeck
end Shufflemath
