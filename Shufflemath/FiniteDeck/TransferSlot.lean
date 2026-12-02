module

public import Shufflemath.FiniteDeck.UniformTransport
public import Shufflemath.FiniteDeck.BlockPartition

@[expose] public section

namespace Shufflemath.FiniteDeck

open Classical

/-!
# The transfer slot permutation (G7 changing-capacities core)

Given two distinct piles `i j` of the allocation carrier and a transfer size
`t ≤ n i`, the **transfer** moves an arbitrary `t`-subset `U` of pile `i` —
chosen uniformly — into pile `j` (see `transferKernel` in `UniformTransport`).
That is the *allocation-level* — set-valued — view of the transfer.  This file
provides the **position-level** companion: the explicit slot permutation that
re-expresses a position in the *new* block-partition layout (capacities
`transferCap n i j t`) as a position in the *old* block-partition layout.

The new layout is obtained by removing the first `t` cards of pile `i` and
prepending them to pile `j`, leaving every other pile unchanged.  Concretely,
with `pi = prefixCap p n i`, `pn = prefixCap p (transferCap n i j t) i`,
`pj = prefixCap p n j`, `pj' = prefixCap p (transferCap n i j t) j`:

* a new position `u` in the new source block (`[pn, pn + (n i − t))`) is the
  old-position `pi + t + (u.val − pn)` (the un-drawn remainder);
* a new position in the first `t` slots of the new destination block is the
  old-position `pi + (u.val − pj')` (a drawn card, back in the source block);
* a new position in the remaining slots of the new destination block is the
  old-position `pj + (u.val − pj' − t)` (the original destination cards);
* a new position in any other block `k` is the old-position
  `prefixCap p n k + (u.val − prefixCap p (transferCap n i j t) k)`.

The inverse map reverses these in turn.  The two maps are proved to be
mutual inverses, so they package as the `Equiv` `transferSlotEquiv` — the
explicit slot-permutation bijection behind the ordered-draw schedules of G7
(`IndexedTransfer` / `ChangingPiles`): the positional identity that turns a
new-layout position into the old-layout position the deck semantics will act
on.  No `native_decide`, no `Fin (p+1)` ceiling, no 99! enumeration.

Everything here is over ordinary `Nat`/`Fin` arithmetic on `Fin N` — no
dependent `Finset` subtype or transport tower is used.
-/

variable {N : Nat} {p : Nat} {n : Fin p → Nat} {i j : Fin p} {t : Nat}
variable (hsum : (∑ k, n k) = N) (hij : i ≠ j) (ht : t ≤ n i)

/-- The slot map: new position ↦ old position. -/
noncomputable def transferSlotNat (u : Fin N) : Fin N := by
  let hsum' : (∑ k, transferCap n i j t k) = N := transferCap_sum hsum ht hij
  if hu : u ∈ blockCap N p (transferCap n i j t) i then
    have h1 := (memBlockCap_iff N p (transferCap n i j t) i u).mp hu
    have heqi : transferCap n i j t i = n i - t := by simp only [transferCap, ite_true]
    have hsum_i := prefixCap_le_total N p n hsum i
    exact ⟨prefixCap p n i + t + (u.val - prefixCap p (transferCap n i j t) i), by omega⟩
  else if hj : u ∈ blockCap N p (transferCap n i j t) j then
    have heqj : transferCap n i j t j = n j + t := by
      have h1' : j ≠ i := by omega
      simp only [transferCap, ite_true, ite_false, h1']
    have h1 := (memBlockCap_iff N p (transferCap n i j t) j u).mp hj
    rw [heqj] at h1
    have hsum_i := prefixCap_le_total N p n hsum i
    have hsum_j := prefixCap_le_total N p n hsum j
    by_cases hout : u.val < prefixCap p (transferCap n i j t) j + t
    · exact ⟨prefixCap p n i + (u.val - prefixCap p (transferCap n i j t) j), by omega⟩
    · exact ⟨prefixCap p n j + (u.val - prefixCap p (transferCap n i j t) j - t), by omega⟩
  else
    have hcover := blockCover N p (transferCap n i j t) hsum' u
    have hk := Classical.choose_spec hcover
    have hkn_i : Classical.choose hcover ≠ i := by
      intro hki
      rw [hki] at hk
      exact hu hk
    have hkn_j : Classical.choose hcover ≠ j := by
      intro hkj
      rw [hkj] at hk
      exact hj hk
    have h1 := (memBlockCap_iff N p (transferCap n i j t) (Classical.choose hcover) u).mp hk
    have heq : transferCap n i j t (Classical.choose hcover) = n (Classical.choose hcover) := by
      simp only [transferCap, ite_false, hkn_i, hkn_j]
    have hsum_k := prefixCap_le_total N p n hsum (Classical.choose hcover)
    exact ⟨prefixCap p n (Classical.choose hcover) + (u.val - prefixCap p (transferCap n i j t) (Classical.choose hcover)), by omega⟩

/-- The inverse slot map: old position ↦ new position.  The old position's block
is unique (blockCover/blockUnique); the source block splits at the drawn/remaining
boundary `pi + t`; the other blocks map pointwise. -/
noncomputable def transferSlotInv (v : Fin N) : Fin N := by
  let hsum' : (∑ k, transferCap n i j t k) = N := transferCap_sum hsum ht hij
  let pi := prefixCap p n i
  let pj := prefixCap p n j
  let pj' := prefixCap p (transferCap n i j t) j
  let pn := prefixCap p (transferCap n i j t) i
  have hcover := blockCover N p n hsum v
  by_cases hI : Classical.choose hcover = i
  · -- old source block
    have hk : prefixCap p n i ≤ v.val ∧ v.val < prefixCap p n i + n i := by
      have h2 := Classical.choose_spec (blockCover N p n hsum v)
      rw [hI] at h2
      exact (memBlockCap_iff N p n i v).mp h2
    by_cases hout : v.val < pi + t
    · -- drawn card: lands in the first t slots of the new destination block
      have hsum_j := prefixCap_le_total N p (transferCap n i j t) hsum' j
      have heqj : transferCap n i j t j = n j + t := by
        have h1' : j ≠ i := by omega
        simp only [transferCap, ite_true, ite_false, h1']
      have h1 : prefixCap p n i ≤ v.val ∧ v.val < pi + t := ⟨hk.1, hout⟩
      exact ⟨pj' + (v.val - pi), by omega⟩
    · -- remaining card: stays in the new source block
      have hsum_i := prefixCap_le_total N p (transferCap n i j t) hsum' i
      have heqi : transferCap n i j t i = n i - t := by simp only [transferCap, ite_true]
      have h1 : prefixCap p n i ≤ v.val ∧ prefixCap p n i + t ≤ v.val ∧ v.val < prefixCap p n i + n i := ⟨hk.1, by omega, hk.2⟩
      exact ⟨pn + (v.val - pi - t), by omega⟩
  · by_cases hJ : Classical.choose hcover = j
    · -- old destination block: stays in the (shifted) new destination block
      have hk : prefixCap p n j ≤ v.val ∧ v.val < prefixCap p n j + n j := by
        have h2 := Classical.choose_spec (blockCover N p n hsum v)
        rw [hJ] at h2
        exact (memBlockCap_iff N p n j v).mp h2
      have hsum_j := prefixCap_le_total N p (transferCap n i j t) hsum' j
      have heqj : transferCap n i j t j = n j + t := by
        have h1' : j ≠ i := by omega
        simp only [transferCap, ite_true, ite_false, h1']
      have h1 : prefixCap p n j ≤ v.val ∧ v.val < prefixCap p n j + n j := hk
      exact ⟨pj' + t + (v.val - pj), by omega⟩
    · -- other block k
      have hkn_i : Classical.choose hcover ≠ i := by
        intro hki
        exact hI hki
      have hkn_j : Classical.choose hcover ≠ j := by
        intro hkj
        exact hJ hkj
      have hk := Classical.choose_spec hcover
      have heq : transferCap n i j t (Classical.choose hcover) = n (Classical.choose hcover) := by
        simp only [transferCap, ite_false, hkn_i, hkn_j]
      have h1 := (memBlockCap_iff N p n (Classical.choose hcover) v).mp hk
      have hsum_k := prefixCap_le_total N p (transferCap n i j t) hsum' (Classical.choose hcover)
      exact ⟨prefixCap p (transferCap n i j t) (Classical.choose hcover) + (v.val - prefixCap p n (Classical.choose hcover)), by omega⟩

/-- Value of the slot map on the new source block. -/
theorem slotNat_val_source (u : Fin N) (hu : u ∈ blockCap N p (transferCap n i j t) i) :
    (transferSlotNat hsum hij ht u).val =
      prefixCap p n i + t + (u.val - prefixCap p (transferCap n i j t) i) := by
  unfold transferSlotNat
  rw [dite_eq_left hu]

/-- Value of the slot map on the new destination's first t slots. -/
theorem slotNat_val_dest_first (u : Fin N)
    (h_not_i : u ∉ blockCap N p (transferCap n i j t) i) (hj : u ∈ blockCap N p (transferCap n i j t) j)
    (hout : u.val < prefixCap p (transferCap n i j t) j + t) :
    (transferSlotNat hsum hij ht u).val =
      prefixCap p n i + (u.val - prefixCap p (transferCap n i j t) j) := by
  unfold transferSlotNat
  rw [dite_eq_right h_not_i, dite_eq_left hj, dite_eq_left hout]

/-- Value of the slot map on the new destination's remaining slots. -/
theorem slotNat_val_dest_rem (u : Fin N)
    (h_not_i : u ∉ blockCap N p (transferCap n i j t) i) (hj : u ∈ blockCap N p (transferCap n i j t) j)
    (hout : ¬ u.val < prefixCap p (transferCap n i j t) j + t) :
    (transferSlotNat hsum hij ht u).val =
      prefixCap p n j + (u.val - prefixCap p (transferCap n i j t) j - t) := by
  unfold transferSlotNat
  rw [dite_eq_right h_not_i, dite_eq_left hj, dite_eq_right hout]

/-- Value of the slot map on other blocks. -/
theorem slotNat_val_other (u : Fin N)
    (h_not_i : u ∉ blockCap N p (transferCap n i j t) i)
    (h_not_j : u ∉ blockCap N p (transferCap n i j t) j) :
    (transferSlotNat hsum hij ht u).val =
      prefixCap p n (Classical.choose (blockCover N p (transferCap n i j t)
        (transferCap_sum hsum ht hij) u)) +
        (u.val - prefixCap p (transferCap n i j t) (Classical.choose (blockCover N p (transferCap n i j t)
          (transferCap_sum hsum ht hij) u))) := by
  unfold transferSlotNat
  rw [dite_eq_right h_not_i, dite_eq_right h_not_j]


/-- Helper: the old-block choose equals the pile when the card is in that pile. -/
theorem slotInv_choose_eq (w : Fin N) (hI : w ∈ blockCap N p n i) :
    Classical.choose (blockCover N p n hsum w) = i := by
  have hspec := Classical.choose_spec (blockCover N p n hsum w)
  exact blockUnique N p n hsum (Classical.choose (blockCover N p n hsum w)) i w hspec hI

theorem slotInv_choose_eq_j (w : Fin N) (hJ : w ∈ blockCap N p n j) :
    Classical.choose (blockCover N p n hsum w) = j := by
  have hspec := Classical.choose_spec (blockCover N p n hsum w)
  exact blockUnique N p n hsum (Classical.choose (blockCover N p n hsum w)) j w hspec hJ

/-- Value of the inverse on old source-remaining positions. -/
theorem slotInv_val_source_rem (w : Fin N) (hI : w ∈ blockCap N p n i)
    (hw : prefixCap p n i + t ≤ w.val) :
    (transferSlotInv hsum hij ht w).val =
      prefixCap p (transferCap n i j t) i + (w.val - prefixCap p n i - t) := by
  have hchoose := slotInv_choose_eq hsum w hI
  unfold transferSlotInv
  rw [dite_eq_left hchoose]
  rw [dite_eq_right (show ¬ (w.val < prefixCap p n i + t) from by omega)]

/-- Value of the inverse on old source-drawn positions. -/
theorem slotInv_val_source_drawn (w : Fin N) (hI : w ∈ blockCap N p n i)
    (hw : w.val < prefixCap p n i + t) :
    (transferSlotInv hsum hij ht w).val =
      prefixCap p (transferCap n i j t) j + (w.val - prefixCap p n i) := by
  have hchoose := slotInv_choose_eq hsum w hI
  unfold transferSlotInv
  rw [dite_eq_left hchoose]
  rw [dite_eq_left hw]

/-- Value of the inverse on old destination-block positions. -/
theorem slotInv_val_dest (w : Fin N) (hJ : w ∈ blockCap N p n j) :
    (transferSlotInv hsum hij ht w).val =
      prefixCap p (transferCap n i j t) j + t + (w.val - prefixCap p n j) := by
  have hchoose := slotInv_choose_eq_j hsum w hJ
  have hchoose_i : ¬ (Classical.choose (blockCover N p n hsum w) = i) := by
    intro hki
    rw [hchoose] at hki
    exact hij hki.symm
  unfold transferSlotInv
  rw [dite_eq_right hchoose_i, dite_eq_left hchoose]

/-- Value of the inverse on other-block positions. -/
theorem slotInv_val_other (w : Fin N)
    (h_not_i : w ∉ blockCap N p n i) (h_not_j : w ∉ blockCap N p n j) :
    (transferSlotInv hsum hij ht w).val =
      prefixCap p (transferCap n i j t) (Classical.choose (blockCover N p n hsum w)) +
        (w.val - prefixCap p n (Classical.choose (blockCover N p n hsum w))) := by
  have hspec := Classical.choose_spec (blockCover N p n hsum w)
  have hchoose_i : ¬ (Classical.choose (blockCover N p n hsum w) = i) := by
    intro hki
    rw [hki] at hspec
    exact h_not_i hspec
  have hchoose_j : ¬ (Classical.choose (blockCover N p n hsum w) = j) := by
    intro hkj
    rw [hkj] at hspec
    exact h_not_j hspec
  unfold transferSlotInv
  rw [dite_eq_right hchoose_i, dite_eq_right hchoose_j]


/-- The inverse undoes the slot map: new source block. -/
theorem slotInv_slotNat_source (u : Fin N) (hu : u ∈ blockCap N p (transferCap n i j t) i) :
    transferSlotInv hsum hij ht (transferSlotNat hsum hij ht u) = u := by
  have heqi : transferCap n i j t i = n i - t := by simp only [transferCap, ite_true]
  have h1 := (memBlockCap_iff N p (transferCap n i j t) i u).mp hu
  rw [heqi] at h1
  have hnew := slotNat_val_source hsum hij ht u hu
  have hw_low : prefixCap p n i + t ≤ (transferSlotNat hsum hij ht u).val := by rw [hnew]; omega
  have hwin : (transferSlotNat hsum hij ht u) ∈ blockCap N p n i := by
    have hw_up : (transferSlotNat hsum hij ht u).val < prefixCap p n i + n i := by
      rw [hnew]; omega
    exact (memBlockCap_iff N p n i _).mpr ⟨by rw [hnew]; omega, hw_up⟩
  have hinv := slotInv_val_source_rem hsum hij ht _ hwin hw_low
  have heq : (transferSlotInv hsum hij ht (transferSlotNat hsum hij ht u)).val = u.val := by
    rw [hinv, hnew]
    omega
  exact Fin.ext heq

/-- The inverse undoes the slot map: new destination first-t slots. -/
theorem slotInv_slotNat_destFirst (u : Fin N)
    (h_not_i : u ∉ blockCap N p (transferCap n i j t) i) (hj : u ∈ blockCap N p (transferCap n i j t) j)
    (hout : u.val < prefixCap p (transferCap n i j t) j + t) :
    transferSlotInv hsum hij ht (transferSlotNat hsum hij ht u) = u := by
  have heqj : transferCap n i j t j = n j + t := by
    have h1' : j ≠ i := by omega
    simp only [transferCap, ite_true, ite_false, h1']
  have h2 := (memBlockCap_iff N p (transferCap n i j t) j u).mp hj
  rw [heqj] at h2
  have hnew := slotNat_val_dest_first hsum hij ht u h_not_i hj hout
  have hw_mid : prefixCap p n i ≤ (transferSlotNat hsum hij ht u).val ∧
      (transferSlotNat hsum hij ht u).val < prefixCap p n i + t := by
    rw [hnew]
    exact ⟨by omega, by omega⟩
  have hwin : (transferSlotNat hsum hij ht u) ∈ blockCap N p n i := by
    have hw_up : (transferSlotNat hsum hij ht u).val < prefixCap p n i + n i := by rw [hnew]; omega
    exact (memBlockCap_iff N p n i _).mpr ⟨hw_mid.1, hw_up⟩
  have hinv := slotInv_val_source_drawn hsum hij ht _ hwin hw_mid.2
  have heq : (transferSlotInv hsum hij ht (transferSlotNat hsum hij ht u)).val = u.val := by
    rw [hinv, hnew]
    omega
  exact Fin.ext heq

/-- The inverse undoes the slot map: new destination remaining slots. -/
theorem slotInv_slotNat_destRem (u : Fin N)
    (h_not_i : u ∉ blockCap N p (transferCap n i j t) i) (hj : u ∈ blockCap N p (transferCap n i j t) j)
    (hout : ¬ u.val < prefixCap p (transferCap n i j t) j + t) :
    transferSlotInv hsum hij ht (transferSlotNat hsum hij ht u) = u := by
  have heqj : transferCap n i j t j = n j + t := by
    have h1' : j ≠ i := by omega
    simp only [transferCap, ite_true, ite_false, h1']
  have h2 := (memBlockCap_iff N p (transferCap n i j t) j u).mp hj
  rw [heqj] at h2
  have hnew := slotNat_val_dest_rem hsum hij ht u h_not_i hj hout
  have hwin : (transferSlotNat hsum hij ht u) ∈ blockCap N p n j := by
    have hw_low : prefixCap p n j ≤ (transferSlotNat hsum hij ht u).val := by rw [hnew]; omega
    have hw_up : (transferSlotNat hsum hij ht u).val < prefixCap p n j + n j := by rw [hnew]; omega
    exact (memBlockCap_iff N p n j _).mpr ⟨hw_low, hw_up⟩
  have hinv := slotInv_val_dest hsum hij ht _ hwin
  have heq : (transferSlotInv hsum hij ht (transferSlotNat hsum hij ht u)).val = u.val := by
    rw [hinv, hnew]
    omega
  exact Fin.ext heq

/-- The inverse undoes the slot map: other blocks. -/
theorem slotInv_slotNat_other (u : Fin N)
    (h_not_i : u ∉ blockCap N p (transferCap n i j t) i)
    (h_not_j : u ∉ blockCap N p (transferCap n i j t) j) :
    transferSlotInv hsum hij ht (transferSlotNat hsum hij ht u) = u := by
  have hnew := slotNat_val_other hsum hij ht u h_not_i h_not_j
  have hspec := Classical.choose_spec (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)
  have hkk : prefixCap p (transferCap n i j t) (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)) ≤
      u.val ∧ u.val < prefixCap p (transferCap n i j t) (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)) +
        transferCap n i j t (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)) := by
    have h2 := Classical.choose_spec (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)
    exact (memBlockCap_iff N p (transferCap n i j t) (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)) u).mp h2
  have hkn_i : Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u) ≠ i := by
    intro hki
    rw [hki] at hspec
    exact h_not_i hspec
  have hkn_j : Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u) ≠ j := by
    intro hkj
    rw [hkj] at hspec
    exact h_not_j hspec
  have heq : transferCap n i j t (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)) =
      n (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)) := by
    simp only [transferCap, ite_false, hkn_i, hkn_j]
  rw [heq] at hkk
  have hwin : (transferSlotNat hsum hij ht u) ∈
      blockCap N p n (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)) := by
    have hw_low : prefixCap p n (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)) ≤
        (transferSlotNat hsum hij ht u).val := by
      rw [hnew]
      omega
    have hw_up : (transferSlotNat hsum hij ht u).val <
        prefixCap p n (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)) +
          n (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)) := by
      rw [hnew]
      omega
    exact (memBlockCap_iff N p n _ _).mpr ⟨hw_low, hw_up⟩
  have hw_not_i : (transferSlotNat hsum hij ht u) ∉ blockCap N p n i := by
    intro h
    have h2 := blockUnique N p n hsum
      (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)) i
      (transferSlotNat hsum hij ht u) hwin h
    exact hkn_i h2
  have hw_not_j : (transferSlotNat hsum hij ht u) ∉ blockCap N p n j := by
    intro h
    have h2 := blockUnique N p n hsum
      (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)) j
      (transferSlotNat hsum hij ht u) hwin h
    exact hkn_j h2
  have hchoose_eq : Classical.choose (blockCover N p n hsum (transferSlotNat hsum hij ht u)) =
      Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u) := by
    have hspec2 := Classical.choose_spec (blockCover N p n hsum (transferSlotNat hsum hij ht u))
    exact blockUnique N p n hsum
      (Classical.choose (blockCover N p n hsum (transferSlotNat hsum hij ht u)))
      (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u))
      (transferSlotNat hsum hij ht u) hspec2 hwin
  have hinv := slotInv_val_other hsum hij ht (transferSlotNat hsum hij ht u) hw_not_i hw_not_j
  rw [hchoose_eq] at hinv
  have heq2 : (transferSlotInv hsum hij ht (transferSlotNat hsum hij ht u)).val = u.val := by
    rw [hinv, hnew]
    omega
  exact Fin.ext heq2

/-- The inverse undoes the slot map, full case split. -/
theorem slotInv_slotNat (u : Fin N) :
    transferSlotInv hsum hij ht (transferSlotNat hsum hij ht u) = u := by
  by_cases hu : u ∈ blockCap N p (transferCap n i j t) i
  · exact slotInv_slotNat_source hsum hij ht u hu
  · by_cases hj : u ∈ blockCap N p (transferCap n i j t) j
    · by_cases hout : u.val < prefixCap p (transferCap n i j t) j + t
      · exact slotInv_slotNat_destFirst hsum hij ht u hu hj hout
      · exact slotInv_slotNat_destRem hsum hij ht u hu hj hout
    · exact slotInv_slotNat_other hsum hij ht u hu hj


/-- The slot map undoes the inverse: old source-drawn positions. -/
theorem slotNat_slotInv_source_drawn (v : Fin N) (hI : v ∈ blockCap N p n i)
    (hw : v.val < prefixCap p n i + t) :
    transferSlotNat hsum hij ht (transferSlotInv hsum hij ht v) = v := by
  have h1 := (memBlockCap_iff N p n i v).mp hI
  have hinv := slotInv_val_source_drawn hsum hij ht v hI hw
  have hw_hi : (transferSlotInv hsum hij ht v).val < prefixCap p (transferCap n i j t) j + t := by
    rw [hinv]; omega
  have hw1 : prefixCap p (transferCap n i j t) j ≤ (transferSlotInv hsum hij ht v).val := by
    rw [hinv]; omega
  have heqj : transferCap n i j t j = n j + t := by
    have h1' : j ≠ i := by omega
    simp only [transferCap, ite_true, ite_false, h1']
  have hwin : (transferSlotInv hsum hij ht v) ∈ blockCap N p (transferCap n i j t) j := by
    exact (memBlockCap_iff N p (transferCap n i j t) j _).mpr ⟨hw1, by omega⟩
  have h_not_i : (transferSlotInv hsum hij ht v) ∉ blockCap N p (transferCap n i j t) i := by
    intro h
    have h2 := blockUnique N p (transferCap n i j t) (transferCap_sum hsum ht hij) i j _ h hwin
    exact hij h2
  have hnew := slotNat_val_dest_first hsum hij ht _ h_not_i hwin hw_hi
  have heq : (transferSlotNat hsum hij ht (transferSlotInv hsum hij ht v)).val = v.val := by
    rw [hnew, hinv]; omega
  exact Fin.ext heq

/-- The slot map undoes the inverse: old source-remaining positions. -/
theorem slotNat_slotInv_source_rem (v : Fin N) (hI : v ∈ blockCap N p n i)
    (hw : prefixCap p n i + t ≤ v.val) :
    transferSlotNat hsum hij ht (transferSlotInv hsum hij ht v) = v := by
  have h1 := (memBlockCap_iff N p n i v).mp hI
  have heqi : transferCap n i j t i = n i - t := by simp only [transferCap, ite_true]
  have hinv := slotInv_val_source_rem hsum hij ht v hI hw
  have hw1 : prefixCap p (transferCap n i j t) i ≤ (transferSlotInv hsum hij ht v).val := by
    rw [hinv]; omega
  have hw2 : (transferSlotInv hsum hij ht v).val < prefixCap p (transferCap n i j t) i + (n i - t) := by
    rw [hinv]; omega
  have hwin : (transferSlotInv hsum hij ht v) ∈ blockCap N p (transferCap n i j t) i := by
    exact (memBlockCap_iff N p (transferCap n i j t) i _).mpr ⟨hw1, by omega⟩
  have hnew := slotNat_val_source hsum hij ht _ hwin
  have heq : (transferSlotNat hsum hij ht (transferSlotInv hsum hij ht v)).val = v.val := by
    rw [hnew, hinv]; omega
  exact Fin.ext heq

/-- The slot map undoes the inverse: old destination-block positions. -/
theorem slotNat_slotInv_dest (v : Fin N) (hJ : v ∈ blockCap N p n j) :
    transferSlotNat hsum hij ht (transferSlotInv hsum hij ht v) = v := by
  have heqj : transferCap n i j t j = n j + t := by
    have h1' : j ≠ i := by omega
    simp only [transferCap, ite_true, ite_false, h1']
  have h2 := (memBlockCap_iff N p n j v).mp hJ
  have hinv := slotInv_val_dest hsum hij ht v hJ
  have hw1 : prefixCap p (transferCap n i j t) j ≤ (transferSlotInv hsum hij ht v).val := by
    rw [hinv]; omega
  have hw2 : (transferSlotInv hsum hij ht v).val < prefixCap p (transferCap n i j t) j + n j + t := by
    rw [hinv]; omega
  have hwin : (transferSlotInv hsum hij ht v) ∈ blockCap N p (transferCap n i j t) j := by
    exact (memBlockCap_iff N p (transferCap n i j t) j _).mpr ⟨hw1, by omega⟩
  have h_not_i : (transferSlotInv hsum hij ht v) ∉ blockCap N p (transferCap n i j t) i := by
    intro h
    have h2' := blockUnique N p (transferCap n i j t) (transferCap_sum hsum ht hij) i j _ h hwin
    exact hij h2'
  have hrem : ¬ (transferSlotInv hsum hij ht v).val < prefixCap p (transferCap n i j t) j + t := by
    rw [hinv]
    omega
  have hnew := slotNat_val_dest_rem hsum hij ht _ h_not_i hwin hrem
  have heq : (transferSlotNat hsum hij ht (transferSlotInv hsum hij ht v)).val = v.val := by
    rw [hnew, hinv]; omega
  exact Fin.ext heq

/-- The slot map undoes the inverse: old other-block positions. -/
theorem slotNat_slotInv_other (v : Fin N)
    (h_not_i : v ∉ blockCap N p n i) (h_not_j : v ∉ blockCap N p n j) :
    transferSlotNat hsum hij ht (transferSlotInv hsum hij ht v) = v := by
  have hspec := Classical.choose_spec (blockCover N p n hsum v)
  have hk := Classical.choose_spec (blockCover N p n hsum v)
  have hkk : prefixCap p n (Classical.choose (blockCover N p n hsum v)) ≤
      v.val ∧ v.val < prefixCap p n (Classical.choose (blockCover N p n hsum v)) + n (Classical.choose (blockCover N p n hsum v)) := by
    exact (memBlockCap_iff N p n (Classical.choose (blockCover N p n hsum v)) v).mp hk
  have hkn_i : Classical.choose (blockCover N p n hsum v) ≠ i := by
    intro hki
    rw [hki] at hspec
    exact h_not_i hspec
  have hkn_j : Classical.choose (blockCover N p n hsum v) ≠ j := by
    intro hkj
    rw [hkj] at hspec
    exact h_not_j hspec
  have heq : transferCap n i j t (Classical.choose (blockCover N p n hsum v)) =
      n (Classical.choose (blockCover N p n hsum v)) := by
    simp only [transferCap, ite_false, hkn_i, hkn_j]
  have hinv := slotInv_val_other hsum hij ht v h_not_i h_not_j
  have hw1 : prefixCap p (transferCap n i j t) (Classical.choose (blockCover N p n hsum v)) ≤
      (transferSlotInv hsum hij ht v).val := by
    rw [hinv]; omega
  have hw2 : (transferSlotInv hsum hij ht v).val < prefixCap p (transferCap n i j t) (Classical.choose (blockCover N p n hsum v)) +
      n (Classical.choose (blockCover N p n hsum v)) := by
    rw [hinv]; omega
  have hwin : (transferSlotInv hsum hij ht v) ∈ blockCap N p (transferCap n i j t) (Classical.choose (blockCover N p n hsum v)) := by
    exact (memBlockCap_iff N p (transferCap n i j t) (Classical.choose (blockCover N p n hsum v)) _).mpr ⟨hw1, by omega⟩
  have h_not_i' : (transferSlotInv hsum hij ht v) ∉ blockCap N p (transferCap n i j t) i := by
    intro h
    have h2 := blockUnique N p (transferCap n i j t) (transferCap_sum hsum ht hij) i (Classical.choose (blockCover N p n hsum v)) _ h hwin
    exact hkn_i h2.symm
  have h_not_j' : (transferSlotInv hsum hij ht v) ∉ blockCap N p (transferCap n i j t) j := by
    intro h
    have h2 := blockUnique N p (transferCap n i j t) (transferCap_sum hsum ht hij) j (Classical.choose (blockCover N p n hsum v)) _ h hwin
    exact hkn_j h2.symm
  have hchoose_eq : Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) (transferSlotInv hsum hij ht v)) =
      Classical.choose (blockCover N p n hsum v) := by
    have hspec2 := Classical.choose_spec (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) (transferSlotInv hsum hij ht v))
    exact blockUnique N p (transferCap n i j t) (transferCap_sum hsum ht hij)
      (Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) (transferSlotInv hsum hij ht v)))
      (Classical.choose (blockCover N p n hsum v))
      (transferSlotInv hsum hij ht v) hspec2 hwin
  have hnew := slotNat_val_other hsum hij ht _ h_not_i' h_not_j'
  rw [hchoose_eq] at hnew
  have heq2 : (transferSlotNat hsum hij ht (transferSlotInv hsum hij ht v)).val = v.val := by
    rw [hnew, hinv]; omega
  exact Fin.ext heq2

/-- The slot map undoes the inverse, full case split. -/
theorem slotNat_slotInv (v : Fin N) :
    transferSlotNat hsum hij ht (transferSlotInv hsum hij ht v) = v := by
  by_cases hI : v ∈ blockCap N p n i
  · by_cases hw : v.val < prefixCap p n i + t
    · exact slotNat_slotInv_source_drawn hsum hij ht v hI hw
    · exact slotNat_slotInv_source_rem hsum hij ht v hI (by omega)
  · by_cases hJ : v ∈ blockCap N p n j
    · exact slotNat_slotInv_dest hsum hij ht v hJ
    · exact slotNat_slotInv_other hsum hij ht v hI hJ


/-- The slot-permutation `Equiv` built from the two cancellations: the slot map
and its inverse are mutual inverses. -/
noncomputable def transferSlotEquiv (hsum : (∑ k, n k) = N) (hij : i ≠ j) (ht : t ≤ n i) :
    Fin N ≃ Fin N :=
  Equiv.ofBijective (transferSlotNat hsum hij ht)
    ⟨fun u v h => by
       have h' := slotInv_slotNat hsum hij ht u
       have h'' := slotInv_slotNat hsum hij ht v
       have h3 := congrArg (transferSlotInv hsum hij ht) h
       rw [h', h''] at h3
       exact h3,
     fun u => ⟨transferSlotInv hsum hij ht u, by rw [slotNat_slotInv]⟩⟩

/-- The slot map is the equiv's forward function. -/
theorem transferSlotEquiv_apply (hsum : (∑ k, n k) = N) (hij : i ≠ j) (ht : t ≤ n i) (u : Fin N) :
    transferSlotEquiv hsum hij ht u = transferSlotNat hsum hij ht u := rfl

/-- The equiv's inverse undoes the forward map. -/
theorem transferSlotEquiv_symm_apply (hsum : (∑ k, n k) = N) (hij : i ≠ j) (ht : t ≤ n i) (u : Fin N) :
    (transferSlotEquiv hsum hij ht).symm (transferSlotEquiv hsum hij ht u) = u :=
  (transferSlotEquiv hsum hij ht).symm_apply_apply u

/-- The equiv's forward map undoes the inverse. -/
theorem transferSlotEquiv_apply_symm (hsum : (∑ k, n k) = N) (hij : i ≠ j) (ht : t ≤ n i) (v : Fin N) :
    transferSlotEquiv hsum hij ht ((transferSlotEquiv hsum hij ht).symm v) = v :=
  (transferSlotEquiv hsum hij ht).apply_symm_apply v

end Shufflemath.FiniteDeck
