module

public import Shufflemath.FiniteDeck.TieRankCoupling

@[expose] public section

namespace Shufflemath

open Shufflemath.FiniteDeck

/-!
## Boundary fiber uniformity — the joint `(R, J)` law on a boundary block

This module lands the joint-law strengthening of the §4.3 exact uniform-source
expectation layer (`TieRankCoupling.lean`): the tie-broken selected set, restricted
to a boundary block, is **uniform over its `t`-subsets** (`t = k − L(j)`).

Facts:

* `boundarySet` / `boundarySel` — the boundary block for label `j` (the positions
  whose label is `j`) and the tie-broken selected set restricted to it;
* `blockPerm` — the positional permutation that maps the block `B` onto itself while
  carrying an `t`-subset `X' ⊆ B` onto an `t`-subset `X ⊆ B` (`equivXX`/`equivBX` on
  `X'→X` and on `B\X'→B\X`, identity elsewhere);
* `boundarySel_trans_mem` — boundary-restricted selected-set membership is
  equivariant under boundary-block-preserving permutations (`τ` fixes the boundary label);
* `fiber_map_blockPerm` — the image of the fiber of `X` (the permutations `σ` with
  `boundarySel σ = X`) under `σ ↦ (blockPerm X' X).trans σ` is the fiber of `X'`;
* `boundarySel_fiber_card_const` — **the joint `(R, J)` law**: the fiber card is
  constant over `t`-subsets of the boundary block (`σ ↦ τ.trans σ` is a bijection
  between the two fibers).

Standard axioms only.
-/

variable {n a : Nat}

/-- The boundary block for label `j`: positions with label `j`. -/
def boundarySet (ell : Fin n → Fin a) (j : Fin a) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun x => ell x = j

/-- The tie-broken selected set restricted to the boundary block. -/
noncomputable def boundarySel (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    (j : Fin a) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (tieRankSelected n a hn k ell σ).filter fun x => ell x = j

theorem boundarySet_mem_iff {ell : Fin n → Fin a} {j : Fin a} {x : Fin n} :
    x ∈ boundarySet ell j ↔ ell x = j := by
  simp [boundarySet]

/-- The X' → X same-card equivalence. -/
noncomputable def equivXX (X' X : Finset (Fin n)) (hcard : Finset.card X' = Finset.card X) :
    ↥X' ≃ ↥X := Finset.equivOfCardEq hcard

/-- The (B \ X') → (B \ X) same-card equivalence. -/
noncomputable def equivBX (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) : ↥(B \ X') ≃ ↥(B \ X) :=
  Finset.equivOfCardEq (by
    rw [Finset.card_sdiff_of_subset hX', Finset.card_sdiff_of_subset hX, hcard])

/-- The raw function of the block permutation. -/
noncomputable def blockPermFn (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) (x : Fin n) : Fin n :=
  if h : x ∈ X' then
    (equivXX X' X hcard ⟨x, h⟩).1
  else if h : x ∈ B \ X' then
    (equivBX B X' X hX' hX hcard ⟨x, h⟩).1
  else x

theorem blockPermFn_apply_of_mem_X' (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) {x : Fin n} (hx : x ∈ X') :
    blockPermFn B X' X hX' hX hcard x = (equivXX X' X hcard ⟨x, hx⟩).1 := by
  unfold blockPermFn
  rw [dite_eq_left hx]

theorem blockPermFn_apply_of_mem_BX' (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) {x : Fin n} (hx : x ∈ B \ X') :
    blockPermFn B X' X hX' hX hcard x = (equivBX B X' X hX' hX hcard ⟨x, hx⟩).1 := by
  unfold blockPermFn
  rw [dite_eq_right (fun h => (Finset.mem_sdiff.mp hx).2 h)]
  rw [dite_eq_left hx]

theorem blockPermFn_mem_X_of_mem_X' (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) {x : Fin n} (hx : x ∈ X') :
    blockPermFn B X' X hX' hX hcard x ∈ X := by
  rw [blockPermFn_apply_of_mem_X' B X' X hX' hX hcard hx]
  exact (equivXX X' X hcard ⟨x, hx⟩).2

theorem blockPermFn_mem_BX_of_mem_BX' (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) {x : Fin n} (hx : x ∈ B \ X') :
    blockPermFn B X' X hX' hX hcard x ∈ B \ X := by
  rw [blockPermFn_apply_of_mem_BX' B X' X hX' hX hcard hx]
  exact (equivBX B X' X hX' hX hcard ⟨x, hx⟩).2

theorem blockPermFn_fix_outside (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) {w : Fin n} (hw : w ∉ B) :
    blockPermFn B X' X hX' hX hcard w = w := by
  unfold blockPermFn
  have hX'w : ¬(w ∈ X') := fun h => hw (hX' h)
  rw [dite_eq_right hX'w]
  have hBX'w : ¬(w ∈ B \ X') := fun h => hw (Finset.mem_sdiff.mp h).1
  rw [dite_eq_right hBX'w]

/-- The raw inverse function of the block permutation. -/
noncomputable def blockPermFnInv (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) (y : Fin n) : Fin n :=
  if h : y ∈ X then
    (equivXX X' X hcard).symm ⟨y, h⟩ |>.1
  else if h : y ∈ B \ X then
    (equivBX B X' X hX' hX hcard).symm ⟨y, h⟩ |>.1
  else y

theorem blockPermFnInv_mem_X_of_mem_X (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) {y : Fin n} (hy : y ∈ X) :
    blockPermFnInv B X' X hX' hX hcard y = ((equivXX X' X hcard).symm ⟨y, hy⟩).1 := by
  unfold blockPermFnInv
  rw [dite_eq_left hy]

theorem blockPermFnInv_mem_BX_of_mem_BX (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) {y : Fin n} (hy : y ∈ B \ X) :
    blockPermFnInv B X' X hX' hX hcard y = ((equivBX B X' X hX' hX hcard).symm ⟨y, hy⟩).1 := by
  unfold blockPermFnInv
  rw [dite_eq_right (Finset.mem_sdiff.mp hy).2]
  rw [dite_eq_left hy]

theorem blockPermFnInv_fix_outside (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) {y : Fin n} (hy : y ∉ B) :
    blockPermFnInv B X' X hX' hX hcard y = y := by
  unfold blockPermFnInv
  have hnX : ¬(y ∈ X) := fun h => hy (hX h)
  rw [dite_eq_right hnX]
  have hnBX : ¬(y ∈ B \ X) := fun h => hy (Finset.mem_sdiff.mp h).1
  rw [dite_eq_right hnBX]

theorem blockPermFnInv_of_blockPermFn (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) (x : Fin n) :
    blockPermFnInv B X' X hX' hX hcard (blockPermFn B X' X hX' hX hcard x) = x := by
  by_cases hX'x : x ∈ X'
  · rw [blockPermFn_apply_of_mem_X' B X' X hX' hX hcard hX'x]
    have hx_in : (equivXX X' X hcard ⟨x, hX'x⟩).1 ∈ X := (equivXX X' X hcard ⟨x, hX'x⟩).2
    rw [blockPermFnInv_mem_X_of_mem_X B X' X hX' hX hcard hx_in]
    have hsub : (equivXX X' X hcard).symm ⟨(equivXX X' X hcard ⟨x, hX'x⟩).1, hx_in⟩ = ⟨x, hX'x⟩ := by
      rw [Equiv.symm_apply_apply]
    rw [hsub]
  · by_cases hBX'x : x ∈ B \ X'
    · rw [blockPermFn_apply_of_mem_BX' B X' X hX' hX hcard hBX'x]
      have hx_in : (equivBX B X' X hX' hX hcard ⟨x, hBX'x⟩).1 ∈ B \ X := (equivBX B X' X hX' hX hcard ⟨x, hBX'x⟩).2
      rw [blockPermFnInv_mem_BX_of_mem_BX B X' X hX' hX hcard hx_in]
      have hsub : (equivBX B X' X hX' hX hcard).symm ⟨(equivBX B X' X hX' hX hcard ⟨x, hBX'x⟩).1, hx_in⟩ = ⟨x, hBX'x⟩ := by
        rw [Equiv.symm_apply_apply]
      rw [hsub]
    · have hfix : x ∉ B := fun h => hBX'x (Finset.mem_sdiff.mpr ⟨h, hX'x⟩)
      rw [blockPermFn_fix_outside B X' X hX' hX hcard hfix]
      rw [blockPermFnInv_fix_outside B X' X hX' hX hcard hfix]

theorem blockPermFn_of_blockPermFnInv (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) (y : Fin n) :
    blockPermFn B X' X hX' hX hcard (blockPermFnInv B X' X hX' hX hcard y) = y := by
  by_cases hyX : y ∈ X
  · rw [blockPermFnInv_mem_X_of_mem_X B X' X hX' hX hcard hyX]
    have hy_in : ((equivXX X' X hcard).symm ⟨y, hyX⟩).1 ∈ X' := ((equivXX X' X hcard).symm ⟨y, hyX⟩).2
    rw [blockPermFn_apply_of_mem_X' B X' X hX' hX hcard hy_in]
    have hsub : equivXX X' X hcard ⟨((equivXX X' X hcard).symm ⟨y, hyX⟩).1, hy_in⟩ = ⟨y, hyX⟩ := by
      rw [Equiv.apply_symm_apply]
    rw [hsub]
  · by_cases hyBX : y ∈ B \ X
    · rw [blockPermFnInv_mem_BX_of_mem_BX B X' X hX' hX hcard hyBX]
      have hy_in : ((equivBX B X' X hX' hX hcard).symm ⟨y, hyBX⟩).1 ∈ B \ X' := ((equivBX B X' X hX' hX hcard).symm ⟨y, hyBX⟩).2
      rw [blockPermFn_apply_of_mem_BX' B X' X hX' hX hcard hy_in]
      have hsub : equivBX B X' X hX' hX hcard ⟨((equivBX B X' X hX' hX hcard).symm ⟨y, hyBX⟩).1, hy_in⟩ = ⟨y, hyBX⟩ := by
        rw [Equiv.apply_symm_apply]
      rw [hsub]
    · have hfix : y ∉ B := fun h => hyBX (Finset.mem_sdiff.mpr ⟨h, hyX⟩)
      rw [blockPermFnInv_fix_outside B X' X hX' hX hcard hfix]
      rw [blockPermFn_fix_outside B X' X hX' hX hcard hfix]

/-- The block permutation as an equivalence. -/
noncomputable def blockPerm (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (blockPermFn B X' X hX' hX hcard) ⟨by
    intro x y h
    have h' := congrArg (blockPermFnInv B X' X hX' hX hcard) h
    rw [blockPermFnInv_of_blockPermFn B X' X hX' hX hcard x, blockPermFnInv_of_blockPermFn B X' X hX' hX hcard y] at h'
    exact h', by
    intro y
    exact ⟨blockPermFnInv B X' X hX' hX hcard y, by rw [blockPermFn_of_blockPermFnInv B X' X hX' hX hcard y]⟩⟩

theorem blockPerm_apply (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) (x : Fin n) :
    blockPerm B X' X hX' hX hcard x = blockPermFn B X' X hX' hX hcard x := by
  rfl

theorem blockPerm_preservesB (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) (w : Fin n) :
    w ∈ B ↔ blockPerm B X' X hX' hX hcard w ∈ B := by
  rw [blockPerm_apply]
  constructor
  · intro hw
    by_cases hx' : w ∈ X'
    · rw [blockPermFn_apply_of_mem_X' B X' X hX' hX hcard hx']
      exact hX (equivXX X' X hcard ⟨w, hx'⟩).2
    · have hBX' : w ∈ B \ X' := Finset.mem_sdiff.mpr ⟨hw, hx'⟩
      rw [blockPermFn_apply_of_mem_BX' B X' X hX' hX hcard hBX']
      have hmem := (equivBX B X' X hX' hX hcard ⟨w, hBX'⟩).2
      exact (Finset.mem_sdiff.mp hmem).1
  · intro hw'
    by_contra hw
    rw [blockPermFn_fix_outside B X' X hX' hX hcard hw] at hw'
    exact hw hw'

variable {n a : Nat}

/-- The embedding applied to `x` is the raw function applied to `x`. -/
theorem embedding_apply_blockPerm (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) (x : Fin n) :
    (((blockPerm B X' X hX' hX hcard).toEmbedding)) x = blockPermFn B X' X hX' hX hcard x := by
  rw [Equiv.toEmbedding_apply, blockPerm_apply B X' X hX' hX hcard x]

/-- The image of `B \ X'` under the block permutation is exactly `B \ X`. -/
theorem blockPerm_image_BX (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) :
    (B \ X').map (blockPerm B X' X hX' hX hcard).toEmbedding = B \ X := by
  have hsub : (B \ X').map (blockPerm B X' X hX' hX hcard).toEmbedding ⊆ B \ X := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    rw [embedding_apply_blockPerm B X' X hX' hX hcard x]
    exact blockPermFn_mem_BX_of_mem_BX' B X' X hX' hX hcard hx
  apply Finset.eq_of_subset_of_card_le hsub
  have hcard_BX : Finset.card (B \ X') = Finset.card (B \ X) := by
    rw [Finset.card_sdiff_of_subset hX', Finset.card_sdiff_of_subset hX, hcard]
  rw [Finset.card_map, hcard_BX]

theorem blockPerm_image_X (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) :
    X'.map (blockPerm B X' X hX' hX hcard).toEmbedding = X := by
  have hsub : X'.map (blockPerm B X' X hX' hX hcard).toEmbedding ⊆ X := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    rw [embedding_apply_blockPerm B X' X hX' hX hcard x]
    exact blockPermFn_mem_X_of_mem_X' B X' X hX' hX hcard hx
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_map, hcard]

variable {n a : Nat}

/-- Injectivity of the fiber-transport map. -/
theorem blockPerm_trans_injective (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B)
    (hcard : Finset.card X' = Finset.card X) :
    Function.Injective (fun (σ : Equiv.Perm (Fin n)) => (blockPerm B X' X hX' hX hcard).trans σ) := by
  intro σ σ' h
  ext y
  have h' := congrArg (fun f => f ((blockPerm B X' X hX' hX hcard).symm y)) h
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h'
  exact congrArg Fin.val h'

/-- `blockPermFnInv ... y ∈ X'` when `y ∈ X`. -/
theorem blockPermFnInv_mem_X'_of_mem_X (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B) (hcard : Finset.card X' = Finset.card X) {y : Fin n} (hy : y ∈ X) :
    blockPermFnInv B X' X hX' hX hcard y ∈ X' := by
  rw [blockPermFnInv_mem_X_of_mem_X B X' X hX' hX hcard hy]
  exact ((equivXX X' X hcard).symm ⟨y, hy⟩).2

/-- `(blockPerm ...).symm y = blockPermFnInv ... y`. -/
theorem blockPermFnInv_apply_symm (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B) (hcard : Finset.card X' = Finset.card X) (y : Fin n) :
    blockPermFnInv B X' X hX' hX hcard y = (blockPerm B X' X hX' hX hcard).symm y := by
  have h1 : blockPerm B X' X hX' hX hcard (blockPermFnInv B X' X hX' hX hcard y) = y :=
    blockPermFn_of_blockPermFnInv B X' X hX' hX hcard y
  have h2 : blockPerm B X' X hX' hX hcard ((blockPerm B X' X hX' hX hcard).symm y) = y :=
    Equiv.apply_symm_apply _ _
  exact (Equiv.injective (blockPerm B X' X hX' hX hcard)) (h1.trans h2.symm)

/-- `(τ).symm y ∈ X' ↔ y ∈ X`. -/
theorem blockPerm_symm_preimage_X'_iff (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B) (hcard : Finset.card X' = Finset.card X) (y : Fin n) :
    (blockPerm B X' X hX' hX hcard).symm y ∈ X' ↔ y ∈ X := by
  rw [← blockPermFnInv_apply_symm B X' X hX' hX hcard y]
  constructor
  · intro hy
    have hmem := blockPermFn_mem_X_of_mem_X' B X' X hX' hX hcard hy
    rw [blockPermFn_of_blockPermFnInv B X' X hX' hX hcard y] at hmem
    exact hmem
  · intro hy
    exact blockPermFnInv_mem_X'_of_mem_X B X' X hX' hX hcard hy

/-- `τ y ∈ X ↔ y ∈ X'`. -/
theorem blockPerm_preimage_X_iff (B X' X : Finset (Fin n)) (hX' : X' ⊆ B) (hX : X ⊆ B) (hcard : Finset.card X' = Finset.card X) (y : Fin n) :
    blockPerm B X' X hX' hX hcard y ∈ X ↔ y ∈ X' := by
  constructor
  · intro hy
    by_cases hy' : y ∈ X'
    · exact hy'
    · have hyB : y ∈ B := (blockPerm_preservesB B X' X hX' hX hcard y).mpr (hX hy)
      have hyBX : y ∈ B \ X' := Finset.mem_sdiff.mpr ⟨hyB, hy'⟩
      have hy_notX : blockPerm B X' X hX' hX hcard y ∉ X := by
        have hy_BX := blockPermFn_mem_BX_of_mem_BX' B X' X hX' hX hcard hyBX
        rw [blockPerm_apply B X' X hX' hX hcard y]
        exact (Finset.mem_sdiff.mp hy_BX).2
      exact absurd hy hy_notX
  · intro hyX'
    rw [blockPerm_apply B X' X hX' hX hcard y]
    exact blockPermFn_mem_X_of_mem_X' B X' X hX' hX hcard hyX'

/-- The key membership-level equivariance of the boundary-restricted selected set. -/
theorem boundarySel_trans_mem (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a} (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (τ : Equiv.Perm (Fin n)) (hB : ∀ w, ell w = j ↔ ell (τ w) = j) (ρ : Equiv.Perm (Fin n)) (x : Fin n) :
    (x ∈ boundarySel n a hn k ell j (τ.trans ρ)) ↔ (τ x ∈ boundarySel n a hn k ell j ρ) := by
  unfold boundarySel
  simp only [Finset.mem_filter]
  constructor
  · intro h
    have hx : ell x = j := h.2
    have hxτ : ell (τ x) = j := (hB x).mp hx
    exact ⟨(tieRankSelected_trans_boundary n a hn k ell hj hB (ρ := ρ) hx).mp h.1, hxτ⟩
  · rintro ⟨hQ, heq⟩
    have hx' : ell x = j := (hB x).mpr heq
    exact ⟨(tieRankSelected_trans_boundary n a hn k ell hj hB (ρ := ρ) hx').mpr hQ, hx'⟩

/-- The image of the fiber of `X` under `σ ↦ τ.trans σ` is the fiber of `X'`. -/
theorem fiber_map_blockPerm (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a} (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (X' X : Finset (Fin n)) (hX' : X' ⊆ boundarySet ell j) (hX : X ⊆ boundarySet ell j) (hcard : Finset.card X' = Finset.card X) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = X).image
      (fun σ => (blockPerm (boundarySet ell j) X' X hX' hX hcard).trans σ) =
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun ρ => boundarySel n a hn k ell j ρ = X' := by
  have hB : ∀ w, ell w = j ↔ ell (blockPerm (boundarySet ell j) X' X hX' hX hcard w) = j := fun w => by
    have h := blockPerm_preservesB (boundarySet ell j) X' X hX' hX hcard w
    rw [boundarySet_mem_iff (x := w), boundarySet_mem_iff (x := blockPerm (boundarySet ell j) X' X hX' hX hcard w)] at h
    exact h
  have hBsymm : ∀ w, ell w = j ↔ ell ((blockPerm (boundarySet ell j) X' X hX' hX hcard).symm w) = j := fun w => by
    have h := blockPerm_preservesB (boundarySet ell j) X' X hX' hX hcard ((blockPerm (boundarySet ell j) X' X hX' hX hcard).symm w)
    rw [boundarySet_mem_iff (x := (blockPerm (boundarySet ell j) X' X hX' hX hcard).symm w),
        boundarySet_mem_iff (x := (blockPerm (boundarySet ell j) X' X hX' hX hcard) ((blockPerm (boundarySet ell j) X' X hX' hX hcard).symm w))] at h
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  ext ρ
  constructor
  · intro hρ
    obtain ⟨σ, hσ, hτσ⟩ := Finset.mem_image.mp hρ
    have hσ' : boundarySel n a hn k ell j σ = X := (Finset.mem_filter.mp hσ).2
    rw [← hτσ]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply Finset.ext
    intro y
    rw [boundarySel_trans_mem n a hn k ell hj (blockPerm (boundarySet ell j) X' X hX' hX hcard) hB σ y]
    rw [hσ']
    exact blockPerm_preimage_X_iff (boundarySet ell j) X' X hX' hX hcard y
  · intro hρ
    have hρ' : boundarySel n a hn k ell j ρ = X' := (Finset.mem_filter.mp hρ).2
    apply Finset.mem_image.mpr
    refine ⟨(blockPerm (boundarySet ell j) X' X hX' hX hcard).symm.trans ρ, ?_, by
      rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    apply Finset.ext
    intro y
    rw [boundarySel_trans_mem n a hn k ell hj (blockPerm (boundarySet ell j) X' X hX' hX hcard).symm hBsymm ρ y]
    rw [hρ']
    exact blockPerm_symm_preimage_X'_iff (boundarySet ell j) X' X hX' hX hcard y

/-- **Uniformity**: the fiber card is constant over `t`-subsets of the boundary block. -/
theorem boundarySel_fiber_card_const (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a} (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (X' X : Finset (Fin n)) (hX' : X' ⊆ boundarySet ell j) (hX : X ⊆ boundarySet ell j) (hcard : Finset.card X' = Finset.card X) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = X).card =
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = X').card := by
  have himg := fiber_map_blockPerm n a hn k ell hj X' X hX' hX hcard
  have hinj := blockPerm_trans_injective (boundarySet ell j) X' X hX' hX hcard
  rw [← himg, Finset.card_image_of_injective _ hinj]

end Shufflemath
