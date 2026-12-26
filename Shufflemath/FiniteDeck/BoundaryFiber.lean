module

public import Shufflemath.FiniteDeck.Gate6TieRank
public import Shufflemath.TotalVariation

-- Only what the results use; the full file is `Earlier/FiniteDeck/BoundaryFiber.lean`.

@[expose] public section

namespace Shufflemath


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

variable {n a : Nat}

end Shufflemath
