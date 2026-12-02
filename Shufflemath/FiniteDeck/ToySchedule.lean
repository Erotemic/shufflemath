module

public import Shufflemath.FiniteDeck.IndexedTransfer
public import Shufflemath.FiniteDeck.TransferBridge
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.GSR

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open Classical

/-!
# The 12-card changing-pile toy, compiled through the generic interpreter

A concrete instance of the arbitrary-length changing-capacity arc (`indexedTransfer_reference`):
four piles with capacities `(6, 2, 2, 2)` — `draw` occupies pile 0, `hand1` pile 1,
`hand2` pile 2, `discard` pile 3 — and the schedule

* step 0 (draw 1 → hand1, front): `(6, 2, 2, 2)` → `(5, 3, 2, 2)`
* step 1 (deal 2 → hand2, front): `(5, 3, 2, 2)` → `(3, 3, 4, 2)`
* step 2 (discard 1 → discard, front): `(3, 3, 4, 2)` → `(3, 2, 4, 3)`
* step 3 (recycle 3 discard → draw, front): `(3, 2, 4, 3)` → `(6, 2, 4, 0)`

starting from the identity deck `d = Equiv.refl`.  The toy compiles through the
actual generic interpreter (`indexedRun` + `transferStep` + `transferSchedule`),
not a separate hand-rolled model.

The per-step pointwise moved identities state that the transferred deck is the
companion of the Python reference checker
(`dev/inkling-hints/2026-11-29-closure/check_closure_bridges.py`,
`check_twelve_card_run`).  Each step fixes one new position per case and
evaluates the transferred deck at that position, which must unfold through all
composed `transferSlotEquiv` and `transferDeck` definitions — the outer map is
evaluated through the canonical value lemmas
(`slotNat_val_source` / `slotNat_val_dest_first` / `slotNat_val_dest_rem` /
`slotNat_val_other` + the private `toy_step_other_value` helper) and the inner
deck through the previous step's identity theorem
(`toy_step0_deck` / `toy_step1_deck` / `toy_step2_deck`), with the deck-value
evaluation closed by `decide`.  Positions whose inner deck-position is a block
with no classical `choose` are closed by `decide` directly.

Standard axioms only; `decide` on finite arithmetic/position equalities on `Fin 12`.
-/

/-- The initial capacity vector `(6, 2, 2, 2)`. -/
def toyCap0 : Fin 4 → Nat := fun i => if i = 0 then 6 else 2

/-- The source pile of step `t`: 0 for the first two steps, 1 for the discard step, 3 for the recycle step,
0 for any `t ≥ 4` (a zero-count no-op — see `toyLegality`). -/
def toySrc : Nat → Fin 4 := fun t => if t < 2 then ⟨0, by decide⟩ else if t = 2 then ⟨1, by decide⟩ else if t = 3 then ⟨3, by decide⟩ else ⟨0, by decide⟩

/-- The destination pile of step `t`: 1, 2, 3, 0, then 1 (zero-count no-op). -/
def toyDst : Nat → Fin 4 := fun t => if t = 0 then ⟨1, by decide⟩ else if t = 1 then ⟨2, by decide⟩ else if t = 2 then ⟨3, by decide⟩ else if t = 3 then ⟨0, by decide⟩ else ⟨1, by decide⟩

/-- The transfer size of step `t`: 1, 2, 1, 3, then 0 (zero-count no-op). -/
def toyAmount : Nat → Nat := fun t => if t = 0 then 1 else if t = 1 then 2 else if t = 2 then 1 else if t = 3 then 3 else 0

theorem toySum0 : (∑ i, toyCap0 i) = 12 := by decide

/-- Source and destination are distinct in every step of the toy. -/
theorem toySrcNeDst : ∀ t, toySrc t ≠ toyDst t := by
  intro t
  by_cases h : t < 4
  · interval_cases t <;> decide
  · have h0 : ¬ (t = 0) := by omega
    have h1 : ¬ (t = 1) := by omega
    have h2 : ¬ (t = 2) := by omega
    have h3 : ¬ (t = 3) := by omega
    have h4 : ¬ (t < 2) := by omega
    unfold toySrc toyDst
    simp only [h0, h1, h2, h3, h4, ite_false]
    decide

/-- Every step is legal: the amount fits in the source pile at its current capacities. -/
theorem toyLegality : ∀ t, toyAmount t ≤ transferSchedule 4 toyCap0 toySrc toyDst toyAmount t (toySrc t) := by
  intro t
  by_cases h : t < 4
  · interval_cases t <;> decide
  · have h0 : ¬ (t = 0) := by omega
    have h1 : ¬ (t = 1) := by omega
    have h2 : ¬ (t = 2) := by omega
    have h3 : ¬ (t = 3) := by omega
    have hz : toyAmount t = 0 := by
      show (if t = 0 then 1 else if t = 1 then 2 else if t = 2 then 1 else if t = 3 then 3 else 0) = 0
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    rw [hz]
    exact Nat.zero_le _

/-! ## The compiled layouts -/

theorem toyCapStep1 : ∀ i : Fin 4, (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) i = (![5, 3, 2, 2] : Fin 4 → Nat) i := by
  intro i
  fin_cases i <;> decide

theorem toyCapStep2 : ∀ i : Fin 4, (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) i = (![3, 3, 4, 2] : Fin 4 → Nat) i := by
  intro i
  fin_cases i <;> decide

theorem toyCapStep3 : ∀ i : Fin 4, (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) i = (![3, 2, 4, 3] : Fin 4 → Nat) i := by
  intro i
  fin_cases i <;> decide

theorem toyCapStep4 : ∀ i : Fin 4, (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) i = (![6, 2, 4, 0] : Fin 4 → Nat) i := by
  intro i
  fin_cases i <;> decide


/-! ## The slot-map value lemma for unchanged blocks -/

/-- Value of the slot map on a new position in an unchanged block `k`.  The block is
neither the source nor the destination, so the value is the old prefix plus the offset
within the new block.  Proved via the canonical value lemma `slotNat_val_other` +
unique ownership (`blockUnique`). -/
private theorem toy_step_other_value {N : Nat} {p : Nat} {n : Fin p → Nat} {i j : Fin p} {t : Nat}
    (hsum : (∑ k, n k) = N) (hij : i ≠ j) (ht : t ≤ n i)
    {u : Fin N} {k : Fin p}
    (hk_i : k ≠ i) (hk_j : k ≠ j)
    (hu : u ∈ blockCap N p (transferCap n i j t) k) :
    (transferSlotNat hsum hij ht u).val =
      prefixCap p n k + (u.val - prefixCap p (transferCap n i j t) k) := by
  have h_not_i : u ∉ blockCap N p (transferCap n i j t) i := by
    intro h
    have h := blockUnique N p (transferCap n i j t) (transferCap_sum hsum ht hij) k i u hu h
    exact hk_i h
  have h_not_j : u ∉ blockCap N p (transferCap n i j t) j := by
    intro h
    have h := blockUnique N p (transferCap n i j t) (transferCap_sum hsum ht hij) k j u hu h
    exact hk_j h
  have hchoose : Classical.choose (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u) = k := by
    apply blockUnique N p (transferCap n i j t) (transferCap_sum hsum ht hij) _ k u
    · exact Classical.choose_spec (blockCover N p (transferCap n i j t) (transferCap_sum hsum ht hij) u)
    · exact hu
  have hv := slotNat_val_other hsum hij ht u h_not_i h_not_j
  rw [hchoose] at hv
  exact hv

/-! ## Step 0: draw 1 from pile 0 to pile 1, front -/

theorem toy_step0_hij : toySrc 0 ≠ toyDst 0 := by decide
theorem toy_step0_ht : toyAmount 0 ≤ toyCap0 (toySrc 0) := by decide

/-- Step 0 moved identity, from the identity deck.  Positions 0–7 (source remainder and
destination slots) are decided by `decide`; positions 8–11 (unchanged blocks 2 and 3)
are proved via the canonical value lemma. -/
theorem toy_step0_deck : ∀ y : Fin 12,
    (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))) y
      = (![1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11] : Fin 12 → Fin 12) y := by
  intro y
  fin_cases y
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · -- position 8: unchanged block 2
    have hu : (⟨8, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap toyCap0 (toySrc 0) (toyDst 0) 1) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toySum0 toy_step0_hij toy_step0_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 0)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 0)) hu
    have hpc : prefixCap 4 toyCap0 ⟨2, by decide⟩ = 8 := by decide
    have hpc2 : prefixCap 4 (transferCap toyCap0 (toySrc 0) (toyDst 0) (toyAmount 0)) ⟨2, by decide⟩ = 8 := by decide
    rw [hpc, hpc2] at hnew
    show (transferSlotNat toySum0 toy_step0_hij toy_step0_ht ⟨8, by decide⟩) = (⟨8, by decide⟩ : Fin 12)
    rw [Fin.ext_iff]
    have hv : (transferSlotNat toySum0 toy_step0_hij toy_step0_ht ⟨8, by decide⟩).val = 8 := by omega
    exact hv
  · -- position 9: unchanged block 2
    have hu : (⟨9, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap toyCap0 (toySrc 0) (toyDst 0) 1) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toySum0 toy_step0_hij toy_step0_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 0)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 0)) hu
    have hpc : prefixCap 4 toyCap0 ⟨2, by decide⟩ = 8 := by decide
    have hpc2 : prefixCap 4 (transferCap toyCap0 (toySrc 0) (toyDst 0) (toyAmount 0)) ⟨2, by decide⟩ = 8 := by decide
    rw [hpc, hpc2] at hnew
    show (transferSlotNat toySum0 toy_step0_hij toy_step0_ht ⟨9, by decide⟩) = (⟨9, by decide⟩ : Fin 12)
    rw [Fin.ext_iff]
    have hv : (transferSlotNat toySum0 toy_step0_hij toy_step0_ht ⟨9, by decide⟩).val = 9 := by omega
    exact hv
  · -- position 10: unchanged block 3
    have hu : (⟨10, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap toyCap0 (toySrc 0) (toyDst 0) 1) ⟨3, by decide⟩ := by decide
    have hnew := toy_step_other_value toySum0 toy_step0_hij toy_step0_ht (by decide : (⟨3, by decide⟩ : Fin 4) ≠ (toySrc 0)) (by decide : (⟨3, by decide⟩ : Fin 4) ≠ (toyDst 0)) hu
    have hpc : prefixCap 4 toyCap0 ⟨3, by decide⟩ = 10 := by decide
    have hpc2 : prefixCap 4 (transferCap toyCap0 (toySrc 0) (toyDst 0) (toyAmount 0)) ⟨3, by decide⟩ = 10 := by decide
    rw [hpc, hpc2] at hnew
    show (transferSlotNat toySum0 toy_step0_hij toy_step0_ht ⟨10, by decide⟩) = (⟨10, by decide⟩ : Fin 12)
    rw [Fin.ext_iff]
    have hv : (transferSlotNat toySum0 toy_step0_hij toy_step0_ht ⟨10, by decide⟩).val = 10 := by omega
    exact hv
  · -- position 11: unchanged block 3
    have hu : (⟨11, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap toyCap0 (toySrc 0) (toyDst 0) 1) ⟨3, by decide⟩ := by decide
    have hnew := toy_step_other_value toySum0 toy_step0_hij toy_step0_ht (by decide : (⟨3, by decide⟩ : Fin 4) ≠ (toySrc 0)) (by decide : (⟨3, by decide⟩ : Fin 4) ≠ (toyDst 0)) hu
    have hpc : prefixCap 4 toyCap0 ⟨3, by decide⟩ = 10 := by decide
    have hpc2 : prefixCap 4 (transferCap toyCap0 (toySrc 0) (toyDst 0) (toyAmount 0)) ⟨3, by decide⟩ = 10 := by decide
    rw [hpc, hpc2] at hnew
    show (transferSlotNat toySum0 toy_step0_hij toy_step0_ht ⟨11, by decide⟩) = (⟨11, by decide⟩ : Fin 12)
    rw [Fin.ext_iff]
    have hv : (transferSlotNat toySum0 toy_step0_hij toy_step0_ht ⟨11, by decide⟩).val = 11 := by omega
    exact hv


/-! ## Step 1: deal 2 from pile 0 to pile 2, front (`(5,3,2,2)` → `(3,3,4,2)`) -/

theorem toy_step1_hij : toySrc 1 ≠ toyDst 1 := by decide
theorem toy_step1_ht : toyAmount 1 ≤ (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) := by decide
theorem toy_step1_hsum : (∑ i, transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1 i) = 12 := by decide

/-- Step 1 moved identity, from the deck after step 0. -/
theorem toy_step1_deck : ∀ y : Fin 12,
    (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
      (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))) y
      = (![3, 4, 5, 0, 6, 7, 1, 2, 8, 9, 10, 11] : Fin 12 → Fin 12) y := by
  intro y
  fin_cases y
  · decide
  · decide
  · decide
  · -- position 3: unchanged block 1 (old position 5)
    have hu : (⟨3, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) ⟨1, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step1_hsum toy_step1_hij toy_step1_ht (by decide : (⟨1, by decide⟩ : Fin 4) ≠ (toySrc 1)) (by decide : (⟨1, by decide⟩ : Fin 4) ≠ (toyDst 1)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) ⟨1, by decide⟩ = 5 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) ⟨1, by decide⟩ = 3 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 1 = 2 := by decide
    have hv : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨3, by decide⟩) = ⟨5, by decide⟩ := by
      have hval : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨3, by decide⟩).val = 5 := by omega
      exact Fin.ext hval
    show (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))
      (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨3, by decide⟩) = (⟨0, by decide⟩ : Fin 12)
    rw [hv, toy_step0_deck ⟨5, by decide⟩]
    decide
  · -- position 4: unchanged block 1 (old position 6)
    have hu : (⟨4, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) ⟨1, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step1_hsum toy_step1_hij toy_step1_ht (by decide : (⟨1, by decide⟩ : Fin 4) ≠ (toySrc 1)) (by decide : (⟨1, by decide⟩ : Fin 4) ≠ (toyDst 1)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) ⟨1, by decide⟩ = 5 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) ⟨1, by decide⟩ = 3 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 1 = 2 := by decide
    have hv : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨4, by decide⟩) = ⟨6, by decide⟩ := by
      have hval : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨4, by decide⟩).val = 6 := by omega
      exact Fin.ext hval
    show (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))
      (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨4, by decide⟩) = (⟨6, by decide⟩ : Fin 12)
    rw [hv, toy_step0_deck ⟨6, by decide⟩]
    decide
  · -- position 5: unchanged block 1 (old position 7)
    have hu : (⟨5, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) ⟨1, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step1_hsum toy_step1_hij toy_step1_ht (by decide : (⟨1, by decide⟩ : Fin 4) ≠ (toySrc 1)) (by decide : (⟨1, by decide⟩ : Fin 4) ≠ (toyDst 1)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) ⟨1, by decide⟩ = 5 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) ⟨1, by decide⟩ = 3 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 1 = 2 := by decide
    have hv : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨5, by decide⟩) = ⟨7, by decide⟩ := by
      have hval : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨5, by decide⟩).val = 7 := by omega
      exact Fin.ext hval
    show (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))
      (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨5, by decide⟩) = (⟨7, by decide⟩ : Fin 12)
    rw [hv, toy_step0_deck ⟨7, by decide⟩]
    decide
  · -- position 6: dest-first (block 2, drawn card 1)
    have h_not_i : (⟨6, by decide⟩ : Fin 12) ∉ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toySrc 1) := by decide
    have hj : (⟨6, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toyDst 1) := by decide
    have hfirst : (6 : Nat) < prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toyDst 1) + 2 := by decide
    have hnew := slotNat_val_dest_first toy_step1_hsum toy_step1_hij toy_step1_ht ⟨6, by decide⟩ h_not_i hj hfirst
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) = 0 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toyDst 1) = 6 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 1 = 2 := by decide
    have hv : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨6, by decide⟩) = ⟨0, by decide⟩ := by
      have hval : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨6, by decide⟩).val = 0 := by omega
      exact Fin.ext hval
    show (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))
      (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨6, by decide⟩) = (⟨1, by decide⟩ : Fin 12)
    rw [hv, toy_step0_deck ⟨0, by decide⟩]
    decide
  · -- position 7: dest-first (block 2, drawn card 2)
    have h_not_i : (⟨7, by decide⟩ : Fin 12) ∉ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toySrc 1) := by decide
    have hj : (⟨7, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toyDst 1) := by decide
    have hfirst : (7 : Nat) < prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toyDst 1) + 2 := by decide
    have hnew := slotNat_val_dest_first toy_step1_hsum toy_step1_hij toy_step1_ht ⟨7, by decide⟩ h_not_i hj hfirst
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) = 0 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toyDst 1) = 6 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 1 = 2 := by decide
    have hv : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨7, by decide⟩) = ⟨1, by decide⟩ := by
      have hval : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨7, by decide⟩).val = 1 := by omega
      exact Fin.ext hval
    show (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))
      (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨7, by decide⟩) = (⟨2, by decide⟩ : Fin 12)
    rw [hv, toy_step0_deck ⟨1, by decide⟩]
    decide
  · -- position 8: dest remainder (block 2, old position 8)
    have h_not_i : (⟨8, by decide⟩ : Fin 12) ∉ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toySrc 1) := by decide
    have hj : (⟨8, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toyDst 1) := by decide
    have hout : ¬ (8 : Nat) < prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toyDst 1) + 2 := by decide
    have hnew := slotNat_val_dest_rem toy_step1_hsum toy_step1_hij toy_step1_ht ⟨8, by decide⟩ h_not_i hj hout
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toyDst 1) = 8 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toyDst 1) = 6 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 1 = 2 := by decide
    have hv : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨8, by decide⟩) = ⟨8, by decide⟩ := by
      have hval : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨8, by decide⟩).val = 8 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))
      (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨8, by decide⟩) = (⟨8, by decide⟩ : Fin 12)
    rw [hv, toy_step0_deck ⟨8, by decide⟩]
    decide
  · -- position 9: dest remainder (block 2, old position 9)
    have h_not_i : (⟨9, by decide⟩ : Fin 12) ∉ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toySrc 1) := by decide
    have hj : (⟨9, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toyDst 1) := by decide
    have hout : ¬ (9 : Nat) < prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toyDst 1) + 2 := by decide
    have hnew := slotNat_val_dest_rem toy_step1_hsum toy_step1_hij toy_step1_ht ⟨9, by decide⟩ h_not_i hj hout
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toyDst 1) = 8 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) (toyDst 1) = 6 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 1 = 2 := by decide
    have hv : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨9, by decide⟩) = ⟨9, by decide⟩ := by
      have hval : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨9, by decide⟩).val = 9 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))
      (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨9, by decide⟩) = (⟨9, by decide⟩ : Fin 12)
    rw [hv, toy_step0_deck ⟨9, by decide⟩]
    decide
  · -- position 10: unchanged block 3 (old position 10)
    have hu : (⟨10, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) ⟨3, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step1_hsum toy_step1_hij toy_step1_ht (by decide : (⟨3, by decide⟩ : Fin 4) ≠ (toySrc 1)) (by decide : (⟨3, by decide⟩ : Fin 4) ≠ (toyDst 1)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) ⟨3, by decide⟩ = 10 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) ⟨3, by decide⟩ = 10 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 1 = 2 := by decide
    have hv : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨10, by decide⟩) = ⟨10, by decide⟩ := by
      have hval : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨10, by decide⟩).val = 10 := by omega
      exact Fin.ext hval
    show (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))
      (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨10, by decide⟩) = (⟨10, by decide⟩ : Fin 12)
    rw [hv, toy_step0_deck ⟨10, by decide⟩]
    decide
  · -- position 11: unchanged block 3 (old position 11)
    have hu : (⟨11, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) ⟨3, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step1_hsum toy_step1_hij toy_step1_ht (by decide : (⟨3, by decide⟩ : Fin 4) ≠ (toySrc 1)) (by decide : (⟨3, by decide⟩ : Fin 4) ≠ (toyDst 1)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) ⟨3, by decide⟩ = 10 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) (toyAmount 1)) ⟨3, by decide⟩ = 10 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 1 = 2 := by decide
    have hv : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨11, by decide⟩) = ⟨11, by decide⟩ := by
      have hval : (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨11, by decide⟩).val = 11 := by omega
      exact Fin.ext hval
    show (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))
      (transferSlotNat toy_step1_hsum toy_step1_hij toy_step1_ht ⟨11, by decide⟩) = (⟨11, by decide⟩ : Fin 12)
    rw [hv, toy_step0_deck ⟨11, by decide⟩]
    decide

/-! ## Step 2: deal 1 from pile 1 to pile 3, front (`(3,3,4,2)` → `(3,2,4,3)`) -/

theorem toy_step2_hij : toySrc 2 ≠ toyDst 2 := by decide
theorem toy_step2_ht : toyAmount 2 ≤ (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) := by decide
theorem toy_step2_hsum : (∑ i, transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2 i) = 12 := by decide

set_option maxHeartbeats 1600000 in
/-- Step 2 moved identity, from the deck after step 1. -/
theorem toy_step2_deck : ∀ y : Fin 12,
    (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
        (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))))) y
      = (![3, 4, 5, 6, 7, 1, 2, 8, 9, 0, 10, 11] : Fin 12 → Fin 12) y := by
  intro y
  fin_cases y
  · -- position 0: block 0, other (old position 0)
    have hu : (⟨0, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨0, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step2_hsum toy_step2_hij toy_step2_ht (by decide : (⟨0, by decide⟩ : Fin 4) ≠ (toySrc 2)) (by decide : (⟨0, by decide⟩ : Fin 4) ≠ (toyDst 2)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) ⟨0, by decide⟩ = 0 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨0, by decide⟩ = 0 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 2 = 1 := by decide
    have hv : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨0, by decide⟩) = ⟨0, by decide⟩ := by
      have hval : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨0, by decide⟩).val = 0 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
      (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))))
      (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨0, by decide⟩) = (⟨3, by decide⟩ : Fin 12)
    rw [hv, toy_step1_deck ⟨0, by decide⟩]
    decide
  · -- position 1: block 0, other (old position 1)
    have hu : (⟨1, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨0, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step2_hsum toy_step2_hij toy_step2_ht (by decide : (⟨0, by decide⟩ : Fin 4) ≠ (toySrc 2)) (by decide : (⟨0, by decide⟩ : Fin 4) ≠ (toyDst 2)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) ⟨0, by decide⟩ = 0 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨0, by decide⟩ = 0 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 2 = 1 := by decide
    have hv : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨1, by decide⟩) = ⟨1, by decide⟩ := by
      have hval : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨1, by decide⟩).val = 1 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
      (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))))
      (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨1, by decide⟩) = (⟨4, by decide⟩ : Fin 12)
    rw [hv, toy_step1_deck ⟨1, by decide⟩]
    decide
  · -- position 2: block 0, other (old position 2)
    have hu : (⟨2, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨0, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step2_hsum toy_step2_hij toy_step2_ht (by decide : (⟨0, by decide⟩ : Fin 4) ≠ (toySrc 2)) (by decide : (⟨0, by decide⟩ : Fin 4) ≠ (toyDst 2)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) ⟨0, by decide⟩ = 0 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨0, by decide⟩ = 0 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 2 = 1 := by decide
    have hv : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨2, by decide⟩) = ⟨2, by decide⟩ := by
      have hval : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨2, by decide⟩).val = 2 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
      (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))))
      (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨2, by decide⟩) = (⟨5, by decide⟩ : Fin 12)
    rw [hv, toy_step1_deck ⟨2, by decide⟩]
    decide
  · -- position 3: block 1, source remainder (old position 4)
    have hu : (⟨3, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨1, by decide⟩ := by decide
    have hnew := slotNat_val_source toy_step2_hsum toy_step2_hij toy_step2_ht ⟨3, by decide⟩ hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) = 3 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) (toySrc 2) = 3 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 2 = 1 := by decide
    have hv : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨3, by decide⟩) = ⟨4, by decide⟩ := by
      have hval : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨3, by decide⟩).val = 4 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
      (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))))
      (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨3, by decide⟩) = (⟨6, by decide⟩ : Fin 12)
    rw [hv, toy_step1_deck ⟨4, by decide⟩]
    decide
  · -- position 4: block 1, source remainder (old position 5)
    have hu : (⟨4, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨1, by decide⟩ := by decide
    have hnew := slotNat_val_source toy_step2_hsum toy_step2_hij toy_step2_ht ⟨4, by decide⟩ hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) = 3 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) (toySrc 2) = 3 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 2 = 1 := by decide
    have hv : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨4, by decide⟩) = ⟨5, by decide⟩ := by
      have hval : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨4, by decide⟩).val = 5 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
      (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))))
      (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨4, by decide⟩) = (⟨7, by decide⟩ : Fin 12)
    rw [hv, toy_step1_deck ⟨5, by decide⟩]
    decide
  · -- position 5: block 2, other (old position 6)
    have hu : (⟨5, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step2_hsum toy_step2_hij toy_step2_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 2)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 2)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) ⟨2, by decide⟩ = 6 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨2, by decide⟩ = 5 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 2 = 1 := by decide
    have hv : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨5, by decide⟩) = ⟨6, by decide⟩ := by
      have hval : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨5, by decide⟩).val = 6 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
      (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))))
      (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨5, by decide⟩) = (⟨1, by decide⟩ : Fin 12)
    rw [hv, toy_step1_deck ⟨6, by decide⟩]
    decide
  · -- position 6: block 2, other (old position 7)
    have hu : (⟨6, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step2_hsum toy_step2_hij toy_step2_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 2)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 2)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) ⟨2, by decide⟩ = 6 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨2, by decide⟩ = 5 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 2 = 1 := by decide
    have hv : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨6, by decide⟩) = ⟨7, by decide⟩ := by
      have hval : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨6, by decide⟩).val = 7 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
      (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))))
      (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨6, by decide⟩) = (⟨2, by decide⟩ : Fin 12)
    rw [hv, toy_step1_deck ⟨7, by decide⟩]
    decide
  · -- position 7: block 2, other (old position 8)
    have hu : (⟨7, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step2_hsum toy_step2_hij toy_step2_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 2)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 2)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) ⟨2, by decide⟩ = 6 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨2, by decide⟩ = 5 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 2 = 1 := by decide
    have hv : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨7, by decide⟩) = ⟨8, by decide⟩ := by
      have hval : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨7, by decide⟩).val = 8 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
      (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))))
      (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨7, by decide⟩) = (⟨8, by decide⟩ : Fin 12)
    rw [hv, toy_step1_deck ⟨8, by decide⟩]
    decide
  · -- position 8: block 2, other (old position 9)
    have hu : (⟨8, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step2_hsum toy_step2_hij toy_step2_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 2)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 2)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) ⟨2, by decide⟩ = 6 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨2, by decide⟩ = 5 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 2 = 1 := by decide
    have hv : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨8, by decide⟩) = ⟨9, by decide⟩ := by
      have hval : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨8, by decide⟩).val = 9 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
      (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))))
      (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨8, by decide⟩) = (⟨9, by decide⟩ : Fin 12)
    rw [hv, toy_step1_deck ⟨9, by decide⟩]
    decide
  · -- position 9: block 3, dest-first (old position 3)
    have h_not_i : (⟨9, by decide⟩ : Fin 12) ∉ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨1, by decide⟩ := by decide
    have hj : (⟨9, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨3, by decide⟩ := by decide
    have hfirst : (9 : Nat) < prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨3, by decide⟩ + 1 := by decide
    have hnew := slotNat_val_dest_first toy_step2_hsum toy_step2_hij toy_step2_ht ⟨9, by decide⟩ h_not_i hj hfirst
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) = 3 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) (toyDst 2) = 9 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 2 = 1 := by decide
    have hv : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨9, by decide⟩) = ⟨3, by decide⟩ := by
      have hval : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨9, by decide⟩).val = 3 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
      (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))))
      (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨9, by decide⟩) = (⟨0, by decide⟩ : Fin 12)
    rw [hv, toy_step1_deck ⟨3, by decide⟩]
    decide
  · -- position 10: block 3, dest-remainder (old position 10)
    have h_not_i : (⟨10, by decide⟩ : Fin 12) ∉ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨1, by decide⟩ := by decide
    have hj : (⟨10, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨3, by decide⟩ := by decide
    have hout : ¬ (10 : Nat) < prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨3, by decide⟩ + 1 := by decide
    have hnew := slotNat_val_dest_rem toy_step2_hsum toy_step2_hij toy_step2_ht ⟨10, by decide⟩ h_not_i hj hout
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toyDst 2) = 10 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) (toyDst 2) = 9 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 2 = 1 := by decide
    have hv : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨10, by decide⟩) = ⟨10, by decide⟩ := by
      have hval : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨10, by decide⟩).val = 10 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
      (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))))
      (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨10, by decide⟩) = (⟨10, by decide⟩ : Fin 12)
    rw [hv, toy_step1_deck ⟨10, by decide⟩]
    decide
  · -- position 11: block 3, dest-remainder (old position 11)
    have h_not_i : (⟨11, by decide⟩ : Fin 12) ∉ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨1, by decide⟩ := by decide
    have hj : (⟨11, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨3, by decide⟩ := by decide
    have hout : ¬ (11 : Nat) < prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) ⟨3, by decide⟩ + 1 := by decide
    have hnew := slotNat_val_dest_rem toy_step2_hsum toy_step2_hij toy_step2_ht ⟨11, by decide⟩ h_not_i hj hout
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toyDst 2) = 10 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) (toyAmount 2)) (toyDst 2) = 9 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 2 = 1 := by decide
    have hv : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨11, by decide⟩) = ⟨11, by decide⟩ := by
      have hval : (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨11, by decide⟩).val = 11 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
      (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12))))
      (transferSlotNat toy_step2_hsum toy_step2_hij toy_step2_ht ⟨11, by decide⟩) = (⟨11, by decide⟩ : Fin 12)
    rw [hv, toy_step1_deck ⟨11, by decide⟩]
    decide

/-! ## Step 3: recycle 3 from pile 3 to pile 0, front (`(3,2,4,3)` → `(6,2,4,0)`) -/

theorem toy_step3_hij : toySrc 3 ≠ toyDst 3 := by decide
theorem toy_step3_ht : toyAmount 3 ≤ (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) := by decide
theorem toy_step3_hsum : (∑ i, transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3 i) = 12 := by decide

set_option maxHeartbeats 2400000 in
/-- Step 3 moved identity, from the deck after step 2. -/
theorem toy_step3_deck : ∀ y : Fin 12,
    (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) 3 toy_step3_hsum toy_step3_hij toy_step3_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
        (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
          (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))))) y
      = (![0, 10, 11, 3, 4, 5, 6, 7, 1, 2, 8, 9] : Fin 12 → Fin 12) y := by
  intro y
  fin_cases y
  · -- position 0: block 0, dest-first (old position 9)
    have h_not_i : (⟨0, by decide⟩ : Fin 12) ∉ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toySrc 3) := by decide
    have hj : (⟨0, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) := by decide
    have hfirst : (0 : Nat) < prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) + 3 := by decide
    have hnew := slotNat_val_dest_first toy_step3_hsum toy_step3_hij toy_step3_ht ⟨0, by decide⟩ h_not_i hj hfirst
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) = 9 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) = 0 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 3 = 3 := by decide
    have hv : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨0, by decide⟩) = ⟨9, by decide⟩ := by
      have hval : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨0, by decide⟩).val = 9 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
        (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))))
      (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨0, by decide⟩) = (⟨0, by decide⟩ : Fin 12)
    rw [hv, toy_step2_deck ⟨9, by decide⟩]
    decide
  · -- position 1: block 0, dest-first (old position 10)
    have h_not_i : (⟨1, by decide⟩ : Fin 12) ∉ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toySrc 3) := by decide
    have hj : (⟨1, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) := by decide
    have hfirst : (1 : Nat) < prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) + 3 := by decide
    have hnew := slotNat_val_dest_first toy_step3_hsum toy_step3_hij toy_step3_ht ⟨1, by decide⟩ h_not_i hj hfirst
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) = 9 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) = 0 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 3 = 3 := by decide
    have hv : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨1, by decide⟩) = ⟨10, by decide⟩ := by
      have hval : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨1, by decide⟩).val = 10 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
        (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))))
      (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨1, by decide⟩) = (⟨10, by decide⟩ : Fin 12)
    rw [hv, toy_step2_deck ⟨10, by decide⟩]
    decide
  · -- position 2: block 0, dest-first (old position 11)
    have h_not_i : (⟨2, by decide⟩ : Fin 12) ∉ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toySrc 3) := by decide
    have hj : (⟨2, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) := by decide
    have hfirst : (2 : Nat) < prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) + 3 := by decide
    have hnew := slotNat_val_dest_first toy_step3_hsum toy_step3_hij toy_step3_ht ⟨2, by decide⟩ h_not_i hj hfirst
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) = 9 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) = 0 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 3 = 3 := by decide
    have hv : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨2, by decide⟩) = ⟨11, by decide⟩ := by
      have hval : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨2, by decide⟩).val = 11 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
        (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))))
      (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨2, by decide⟩) = (⟨11, by decide⟩ : Fin 12)
    rw [hv, toy_step2_deck ⟨11, by decide⟩]
    decide
  · -- position 3: block 0, dest-remainder (old position 0)
    have h_not_i : (⟨3, by decide⟩ : Fin 12) ∉ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toySrc 3) := by decide
    have hj : (⟨3, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) := by decide
    have hout : ¬ (3 : Nat) < prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) + 3 := by decide
    have hnew := slotNat_val_dest_rem toy_step3_hsum toy_step3_hij toy_step3_ht ⟨3, by decide⟩ h_not_i hj hout
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toyDst 3) = 0 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) = 0 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 3 = 3 := by decide
    have hv : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨3, by decide⟩) = ⟨0, by decide⟩ := by
      have hval : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨3, by decide⟩).val = 0 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
        (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))))
      (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨3, by decide⟩) = (⟨3, by decide⟩ : Fin 12)
    rw [hv, toy_step2_deck ⟨0, by decide⟩]
    decide
  · -- position 4: block 0, dest-remainder (old position 1)
    have h_not_i : (⟨4, by decide⟩ : Fin 12) ∉ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toySrc 3) := by decide
    have hj : (⟨4, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) := by decide
    have hout : ¬ (4 : Nat) < prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) + 3 := by decide
    have hnew := slotNat_val_dest_rem toy_step3_hsum toy_step3_hij toy_step3_ht ⟨4, by decide⟩ h_not_i hj hout
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toyDst 3) = 0 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) = 0 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 3 = 3 := by decide
    have hv : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨4, by decide⟩) = ⟨1, by decide⟩ := by
      have hval : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨4, by decide⟩).val = 1 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
        (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))))
      (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨4, by decide⟩) = (⟨4, by decide⟩ : Fin 12)
    rw [hv, toy_step2_deck ⟨1, by decide⟩]
    decide
  · -- position 5: block 0, dest-remainder (old position 2)
    have h_not_i : (⟨5, by decide⟩ : Fin 12) ∉ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toySrc 3) := by decide
    have hj : (⟨5, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) := by decide
    have hout : ¬ (5 : Nat) < prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) + 3 := by decide
    have hnew := slotNat_val_dest_rem toy_step3_hsum toy_step3_hij toy_step3_ht ⟨5, by decide⟩ h_not_i hj hout
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toyDst 3) = 0 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) (toyDst 3) = 0 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 3 = 3 := by decide
    have hv : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨5, by decide⟩) = ⟨2, by decide⟩ := by
      have hval : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨5, by decide⟩).val = 2 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
        (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))))
      (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨5, by decide⟩) = (⟨5, by decide⟩ : Fin 12)
    rw [hv, toy_step2_deck ⟨2, by decide⟩]
    decide
  · -- position 6: block 1, other (old position 3)
    have hu : (⟨6, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) ⟨1, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step3_hsum toy_step3_hij toy_step3_ht (by decide : (⟨1, by decide⟩ : Fin 4) ≠ (toySrc 3)) (by decide : (⟨1, by decide⟩ : Fin 4) ≠ (toyDst 3)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) ⟨1, by decide⟩ = 3 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) ⟨1, by decide⟩ = 6 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 3 = 3 := by decide
    have hv : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨6, by decide⟩) = ⟨3, by decide⟩ := by
      have hval : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨6, by decide⟩).val = 3 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
        (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))))
      (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨6, by decide⟩) = (⟨6, by decide⟩ : Fin 12)
    rw [hv, toy_step2_deck ⟨3, by decide⟩]
    decide
  · -- position 7: block 1, other (old position 4)
    have hu : (⟨7, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) ⟨1, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step3_hsum toy_step3_hij toy_step3_ht (by decide : (⟨1, by decide⟩ : Fin 4) ≠ (toySrc 3)) (by decide : (⟨1, by decide⟩ : Fin 4) ≠ (toyDst 3)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) ⟨1, by decide⟩ = 3 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) ⟨1, by decide⟩ = 6 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 3 = 3 := by decide
    have hv : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨7, by decide⟩) = ⟨4, by decide⟩ := by
      have hval : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨7, by decide⟩).val = 4 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
        (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))))
      (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨7, by decide⟩) = (⟨7, by decide⟩ : Fin 12)
    rw [hv, toy_step2_deck ⟨4, by decide⟩]
    decide
  · -- position 8: block 2, other (old position 5)
    have hu : (⟨8, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step3_hsum toy_step3_hij toy_step3_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 3)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 3)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) ⟨2, by decide⟩ = 5 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) ⟨2, by decide⟩ = 8 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 3 = 3 := by decide
    have hv : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨8, by decide⟩) = ⟨5, by decide⟩ := by
      have hval : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨8, by decide⟩).val = 5 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
        (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))))
      (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨8, by decide⟩) = (⟨1, by decide⟩ : Fin 12)
    rw [hv, toy_step2_deck ⟨5, by decide⟩]
    decide
  · -- position 9: block 2, other (old position 6)
    have hu : (⟨9, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step3_hsum toy_step3_hij toy_step3_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 3)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 3)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) ⟨2, by decide⟩ = 5 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) ⟨2, by decide⟩ = 8 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 3 = 3 := by decide
    have hv : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨9, by decide⟩) = ⟨6, by decide⟩ := by
      have hval : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨9, by decide⟩).val = 6 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
        (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))))
      (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨9, by decide⟩) = (⟨2, by decide⟩ : Fin 12)
    rw [hv, toy_step2_deck ⟨6, by decide⟩]
    decide
  · -- position 10: block 2, other (old position 7)
    have hu : (⟨10, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step3_hsum toy_step3_hij toy_step3_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 3)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 3)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) ⟨2, by decide⟩ = 5 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) ⟨2, by decide⟩ = 8 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 3 = 3 := by decide
    have hv : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨10, by decide⟩) = ⟨7, by decide⟩ := by
      have hval : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨10, by decide⟩).val = 7 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
        (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))))
      (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨10, by decide⟩) = (⟨8, by decide⟩ : Fin 12)
    rw [hv, toy_step2_deck ⟨7, by decide⟩]
    decide
  · -- position 11: block 2, other (old position 8)
    have hu : (⟨11, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_step3_hsum toy_step3_hij toy_step3_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 3)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 3)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) ⟨2, by decide⟩ = 5 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 3) (toySrc 3) (toyDst 3) (toyAmount 3)) ⟨2, by decide⟩ = 8 := by decide
    rw [hpc, hpc2] at hnew
    have ha : toyAmount 3 = 3 := by decide
    have hv : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨11, by decide⟩) = ⟨8, by decide⟩ := by
      have hval : (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨11, by decide⟩).val = 8 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 2) (toySrc 2) (toyDst 2) 1 toy_step2_hsum toy_step2_hij toy_step2_ht
      (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 1) (toySrc 1) (toyDst 1) 2 toy_step1_hsum toy_step1_hij toy_step1_ht
        (@transferDeck 12 4 toyCap0 (toySrc 0) (toyDst 0) 1 toySum0 toy_step0_hij toy_step0_ht (Equiv.refl (Fin 12)))))
      (transferSlotNat toy_step3_hsum toy_step3_hij toy_step3_ht ⟨11, by decide⟩) = (⟨9, by decide⟩ : Fin 12)
    rw [hv, toy_step2_deck ⟨8, by decide⟩]
    decide


/-! ## Degenerate cases: empty source and zero count -/

/-- The toy's final layout has an empty discard block (recycle consumed all 3). -/
theorem toy_discard_empty :
    (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) ⟨3, by decide⟩ = 0 := by decide

/-- The empty-source invalid action: after the full toy schedule the discard
block is empty, so any transfer claiming to move `t > 0` cards out of it is
invalid — the capacity hypothesis `ht : t ≤ cap (src)` cannot hold. -/
theorem toy_empty_source_invalid (t : Nat) (ht : 0 < t) :
    ¬ (t ≤ (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) ⟨3, by decide⟩) := by
  rw [toy_discard_empty]
  intro hle
  exact (Nat.not_le_of_lt ht) hle

/-- The zero-count no-op: a transfer claiming to move zero cards out of the
(final, nonempty) draw block leaves every pile capacity unchanged. -/
theorem toy_zero_count_cap_noop :
    transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4)
      (toySrc 4) (toyDst 4) 0
      = (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) := by
  ext i
  fin_cases i <;> decide

theorem toy_zero_count_hsum :
    (∑ i, transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4 i) = 12 := by decide
theorem toy_zero_count_hij : toySrc 4 ≠ toyDst 4 := by decide
theorem toy_zero_count_ht : 0 ≤ (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) (toySrc 4) := by decide


/-! ## Uniform reference for the full action list and the projected bound -/

/-- The composed slot permutation of the four-step toy schedule (steps 0–3). -/
noncomputable def toyScheduleEquiv : Equiv.Perm (Fin 12) :=
  (transferSlotEquiv toy_step3_hsum toy_step3_hij toy_step3_ht).trans
    ((transferSlotEquiv toy_step2_hsum toy_step2_hij toy_step2_ht).trans
      ((transferSlotEquiv toy_step1_hsum toy_step1_hij toy_step1_ht).trans
        (transferSlotEquiv toySum0 toy_step0_hij toy_step0_ht)))

/-- The composition of the four steps' `transferDeck` equals left-transposition by the
composed slot permutation. -/
theorem toy_composed_deck_eq (d : Equiv.Perm (Fin 12)) :
    transferDeck toy_step3_hsum toy_step3_hij toy_step3_ht
      (transferDeck toy_step2_hsum toy_step2_hij toy_step2_ht
        (transferDeck toy_step1_hsum toy_step1_hij toy_step1_ht
          (transferDeck toySum0 toy_step0_hij toy_step0_ht d)))
    = toyScheduleEquiv.trans d := by
  simp only [transferDeck]
  simp only [toyScheduleEquiv]
  rw [Equiv.trans_assoc]
  rw [Equiv.trans_assoc]
  rw [Equiv.trans_assoc]

/-- **Uniform reference**: pushing the uniform deck law through the whole toy action list recovers
the uniform deck law.  Each step is a bijection on `Deck 12` (left-transposition by the slot
permutation), so the composed map `d ↦ toyScheduleEquiv.trans d` is a bijection; pushing the uniform
law through any bijection gives the uniform law. -/
theorem toy_uniform_reference :
    (GSR.uniformDist (Deck 12)).map (fun d => toyScheduleEquiv.trans d)
    = GSR.uniformDist (Deck 12) := by
  let φ : Equiv.Perm (Fin 12) ≃ Equiv.Perm (Fin 12) :=
    Equiv.ofBijective (fun d => toyScheduleEquiv.trans d)
      ⟨fun a b h => by
          apply Equiv.ext
          intro x
          have h' := congrArg (fun f : Equiv.Perm (Fin 12) => (f : Fin 12 → Fin 12) (toyScheduleEquiv.symm x)) h
          simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h'
          exact h',
       fun d' => ⟨toyScheduleEquiv.symm.trans d', by
          show toyScheduleEquiv.trans (toyScheduleEquiv.symm.trans d') = d'
          rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]⟩⟩
  exact GSR.map_bijective_uniformDist φ

/-- The final layout's sum of capacities. -/
theorem toy_final_hsum :
    (∑ i, transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4 i) = 12 := by decide

/-- The final layout's sum of `blockCap` cardinalities (card = capacity). -/
theorem toy_final_card_hsum :
    (∑ i, (blockCap 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) i).card) = 12 := by
  have h' : (fun i : Fin 4 => (blockCap 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) i).card)
      = (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) := by
    funext i
    exact blockCap_card 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) toy_final_hsum i
  rw [h']
  exact toy_final_hsum

/-- **Projected uniform reference (allocation level)**: pushing the uniform deck law through the
full toy action list and the final `obsAlloc` observation is the uniform allocation law over the
final layout.  The composed map is a bijection on decks, so the fiber of the composed map over any
allocation has the same cardinality as the fiber of `obsAlloc` — the uniform pushforward of the
uniform deck law. -/
theorem toy_projected_alloc_uniform :
    (GSR.uniformDist (Deck 12)).map
      (fun d => obsAlloc (blockCap 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4))
        (blockIsPartition 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) toy_final_hsum)
        (toyScheduleEquiv.trans d))
    = uniformAlloc toy_final_card_hsum := by
  rw [← Convexity.StdSimplex.map_map]
  rw [toy_uniform_reference]
  exact uniformDeck_pushforward_eq_uniformAlloc _ toy_final_hsum

/-- **Projected bound**: the total variation between the projected final allocation law
(uniform start) and the uniform allocation law is zero. -/
theorem toy_projected_tv_zero :
    Dist.tv
      ((GSR.uniformDist (Deck 12)).map
        (fun d => obsAlloc (blockCap 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4))
          (blockIsPartition 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) toy_final_hsum)
          (toyScheduleEquiv.trans d)))
      (uniformAlloc toy_final_card_hsum) = 0 := by
  rw [toy_projected_alloc_uniform]
  exact Dist.tv_self _

/-! ## The zero-count no-op at the deck level -/

/-! ## The zero-count no-op at the deck level -/

/-- A zero-count transfer applied to the identity deck is the identity deck:
position-wise, the transferred deck at position `y` equals `y`.  The slot values
are decided per case (the zero-count slot map is the identity on every pile). -/
theorem toy_zero_count_deck_identity : ∀ y : Fin 12,
    (@transferDeck 12 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) (toySrc 4) (toyDst 4) 0
      toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht (Equiv.refl (Fin 12))) y = y := by
  intro y
  fin_cases y
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · -- position 8: block 2, other
    have hu : (⟨8, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) (toySrc 4) (toyDst 4) 0) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 4)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 4)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) ⟨2, by decide⟩ = 8 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) (toySrc 4) (toyDst 4) 0) ⟨2, by decide⟩ = 8 := by decide
    rw [hpc, hpc2] at hnew
    have hv : (transferSlotNat toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht ⟨8, by decide⟩) = ⟨8, by decide⟩ := by
      have hval : (transferSlotNat toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht ⟨8, by decide⟩).val = 8 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (Equiv.refl (Fin 12)) (transferSlotNat toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht ⟨8, by decide⟩) = (⟨8, by decide⟩ : Fin 12)
    rw [hv]
    decide
  · -- position 9: block 2, other
    have hu : (⟨9, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) (toySrc 4) (toyDst 4) 0) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 4)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 4)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) ⟨2, by decide⟩ = 8 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) (toySrc 4) (toyDst 4) 0) ⟨2, by decide⟩ = 8 := by decide
    rw [hpc, hpc2] at hnew
    have hv : (transferSlotNat toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht ⟨9, by decide⟩) = ⟨9, by decide⟩ := by
      have hval : (transferSlotNat toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht ⟨9, by decide⟩).val = 9 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (Equiv.refl (Fin 12)) (transferSlotNat toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht ⟨9, by decide⟩) = (⟨9, by decide⟩ : Fin 12)
    rw [hv]
    decide
  · -- position 10: block 2, other
    have hu : (⟨10, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) (toySrc 4) (toyDst 4) 0) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 4)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 4)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) ⟨2, by decide⟩ = 8 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) (toySrc 4) (toyDst 4) 0) ⟨2, by decide⟩ = 8 := by decide
    rw [hpc, hpc2] at hnew
    have hv : (transferSlotNat toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht ⟨10, by decide⟩) = ⟨10, by decide⟩ := by
      have hval : (transferSlotNat toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht ⟨10, by decide⟩).val = 10 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (Equiv.refl (Fin 12)) (transferSlotNat toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht ⟨10, by decide⟩) = (⟨10, by decide⟩ : Fin 12)
    rw [hv]
    decide
  · -- position 11: block 2, other
    have hu : (⟨11, by decide⟩ : Fin 12) ∈ blockCap 12 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) (toySrc 4) (toyDst 4) 0) ⟨2, by decide⟩ := by decide
    have hnew := toy_step_other_value toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toySrc 4)) (by decide : (⟨2, by decide⟩ : Fin 4) ≠ (toyDst 4)) hu
    have hpc : prefixCap 4 (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) ⟨2, by decide⟩ = 8 := by decide
    have hpc2 : prefixCap 4 (transferCap (transferSchedule 4 toyCap0 toySrc toyDst toyAmount 4) (toySrc 4) (toyDst 4) 0) ⟨2, by decide⟩ = 8 := by decide
    rw [hpc, hpc2] at hnew
    have hv : (transferSlotNat toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht ⟨11, by decide⟩) = ⟨11, by decide⟩ := by
      have hval : (transferSlotNat toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht ⟨11, by decide⟩).val = 11 := by
        rw [hnew]
        decide
      exact Fin.ext hval
    show (Equiv.refl (Fin 12)) (transferSlotNat toy_zero_count_hsum toy_zero_count_hij toy_zero_count_ht ⟨11, by decide⟩) = (⟨11, by decide⟩ : Fin 12)
    rw [hv]
    decide

end FiniteDeck
end Shufflemath
