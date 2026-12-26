module

public import Shufflemath.FiniteDeck.HistogramCounts
public import Shufflemath.Perturbation
public import Mathlib.Order.Interval.Finset.Nat

-- Only what the results use; the full file is `Earlier/FiniteDeck/Redistribution.lean`.

@[expose] public section

/-!
# Redistribution: the source/destination cell-owner equivalence

This module lands the D.2 pre-reset-count arc
(`docs/planning/proof-strategies/2026-11-28-D-redistribution-by-cell-fibers.md`):

* the pointwise owner-pair equivalence between the two side conditions
  (source allocation equals the fixed start, and the destination allocation
  after the pullback equals the target) and the simultaneous cell-image
  condition (`source_owner`, `dest_owner`, `twoAllocations_iff_cells_owner`,
  `twoAllocations_iff_cell_images`);
* the D.2 cell partitions (`positionCells` / `cardCells` and their
  `IsPartition` proofs, via the source-position × destination-card cell
  indexing);
* the nested-subtype packaging: decks satisfying both side conditions are,
  cell-by-cell, the multi-pile fiber over the cell partitions
  (`redistributionFiberEquiv`);
* the pre-reset count: when the cell sizes match, the subtype has exactly
  `∏ z, (|cardCells z|)!` decks (`redistributionFiber_card_eq_cells`); when
  they do not, the subtype is empty (`redistributionFiber_card_eq_zero_of_card_ne`).

Owner equations read the post-cut destination through the pullback `D.trans x`
(the deck obtained by applying the pullback `D` to the deck `x`); the source
side is the unchanged `obsAlloc P x`.  All formulas are at the fully general
level (arbitrary source/destination partitions, deterministic D, any start
deck) so they specialize to the fixed-pair / two-pile references without
new math.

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

/-! ### The two-pile corollary (D.5): the closed-form `w_star(k)` on the carrier

The two-pile Fisher–Yates mass `choose(m,k) · choose(N−m,k) / choose(N,m)`
(the `twoPile_wStarMass_closed` algebraic identity) is exactly the mass of the
`w_star` law at a shell deck whose movement table is `twoPileTable N m k`:
the Fisher–Yates formula evaluated at the two-pile table, with numerator
`∏ i, n_i! · ∏ j, m_j! = (m! · (N−m)!)²` (via `blockCap_card`) and denominator
`N! · ∏ t! = N! · ((m−k)! · k! · k! · (N−m−k)!)`. -/

/-- The two-pile (equal-capacities) partition family: positions `[0, m)` in
pile 0 and positions `[m, N)` in pile 1. -/
def twoPilePartition (N m : Nat) : Fin 2 → Finset (Fin N) :=
  blockCap N 2 (fun i => if i = 0 then m else N - m)

/-- The two-pile capacities sum to the deck size. -/
theorem twoPilePartition_sum (N m : Nat) (hm : m ≤ N) :
    ∑ i : Fin 2, (fun i => if i = 0 then m else N - m) i = N := by
  rw [Fin.sum_univ_two]
  simp
  omega

/-- The two-pile partition is a genuine `IsPartition`. -/
theorem twoPilePartition_isPartition (N m : Nat) (hm : m ≤ N) :
    IsPartition (twoPilePartition N m) :=
  blockIsPartition N 2 _ (twoPilePartition_sum N m hm)

/-- The two-pile pile cardinalities. -/
theorem twoPilePartition_card (N m : Nat) (hm : m ≤ N) (i : Fin 2) :
    (twoPilePartition N m i).card = if i = 0 then m else N - m := by
  rw [twoPilePartition, blockCap_card N 2 _ (twoPilePartition_sum N m hm) i]

/-! ### Canonical two-pile swap (D.5): `D_k` and its movement table

The D.5 two-pile arc (`docs/planning/proof-strategies/2026-11-28-D-redistribution-by-cell-fibers.md`)
asks for the deterministic cut `D_k`: it **swaps the fixed contiguous k-position
block** `[m − k, m)` with `[m, m + k)` (leaving everything else fixed), so its
movement table is `twoPileTable N m k`.  This section defines

* `tpSwapCore N m k hm hk0 hk1` — the core involution (shift the lower block up
  by `k`, the upper block down by `k`, fix everything else);
* `twoPileSwap` — that involution packaged as a `Equiv.Perm (Fin N)`;
* the cardinalities of the four source-position cells
  `positionCells (twoPilePartition N m) ... (D_k)`: `m − k, k, k, N − m − k`
  (`twoPileSwap_cell_card_table`), i.e. `twoPileSwap_movement_table`:
  the movement table of `D_k` **is** `twoPileTable N m k`.

This is precisely the `ht` hypothesis of `wStarLaw_twoPile_mass_closed` /
`ideal_tv_twoPileTable_eq_one_sub_closed` for the canonical `D_k`, so the
Fisher–Yates closed forms apply to the canonical two-pile swap directly
(given a shell deck, see the D.3 representative for the reachable table).
-/

/-- The core `k`-position swap of the two-pile block pair `[m − k, m)` ↔
`[m, m + k)`: shifts the lower block up by `k`, the upper block down by `k`,
and fixes every other position. -/
noncomputable def tpSwapCore (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (i : Fin N) : Fin N :=
  if h : m - k ≤ i.val ∧ i.val < m then
    ⟨i.val + k, by omega⟩
  else if h : m ≤ i.val ∧ i.val < m + k then
    ⟨i.val - k, by omega⟩
  else i

/-- The swap on the lower block `[m − k, m)` shifts the value up by `k`. -/
theorem tpSwapCore_of_blockA (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {i : Fin N} (hiA : m - k ≤ i.val ∧ i.val < m) :
    tpSwapCore N m k hm hk0 hk1 i = ⟨i.val + k, by omega⟩ := by
  simp [tpSwapCore, hiA]

/-- The swap on the upper block `[m, m + k)` shifts the value down by `k`. -/
theorem tpSwapCore_of_blockB (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {i : Fin N} (hiB : m ≤ i.val ∧ i.val < m + k) :
    tpSwapCore N m k hm hk0 hk1 i = ⟨i.val - k, by omega⟩ := by
  simp [tpSwapCore, hiB]

/-- The swap fixes every other position. -/
theorem tpSwapCore_of_else (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {i : Fin N} (hi : ¬(m - k ≤ i.val ∧ i.val < m) ∧ ¬(m ≤ i.val ∧ i.val < m + k)) :
    tpSwapCore N m k hm hk0 hk1 i = i := by
  unfold tpSwapCore
  rw [dite_eq_right hi.1]
  rw [dite_eq_right hi.2]

/-- The swap is an involution: applying it twice returns the original position. -/
theorem tpSwapCore_involutive (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (i : Fin N) :
    tpSwapCore N m k hm hk0 hk1 (tpSwapCore N m k hm hk0 hk1 i) = i := by
  by_cases hiA : m - k ≤ i.val ∧ i.val < m
  · rw [tpSwapCore_of_blockA N m k hm hk0 hk1 hiA]
    have hB : m ≤ i.val + k ∧ i.val + k < m + k := ⟨by omega, by omega⟩
    rw [tpSwapCore_of_blockB N m k hm hk0 hk1 (by exact hB)]
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  · by_cases hiB : m ≤ i.val ∧ i.val < m + k
    · rw [tpSwapCore_of_blockB N m k hm hk0 hk1 hiB]
      have hA' : m - k ≤ i.val - k ∧ i.val - k < m := ⟨by omega, by omega⟩
      rw [tpSwapCore_of_blockA N m k hm hk0 hk1 (by exact hA')]
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    · rw [tpSwapCore_of_else N m k hm hk0 hk1 ⟨hiA, hiB⟩]
      rw [tpSwapCore_of_else N m k hm hk0 hk1 ⟨hiA, hiB⟩]

/-- An involution is injective. -/
theorem tpSwapCore_injective (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Function.Injective (tpSwapCore N m k hm hk0 hk1) := by
  intro i j h
  have h2 := congrArg (tpSwapCore N m k hm hk0 hk1) h
  rw [tpSwapCore_involutive N m k hm hk0 hk1, tpSwapCore_involutive N m k hm hk0 hk1] at h2
  exact h2

/-- The canonical two-pile swap `D_k`: the involution `tpSwapCore` packaged as an
`Equiv.Perm (Fin N)`.  It swaps the fixed contiguous k-position blocks
`[m − k, m)` ↔ `[m, m + k)` and fixes everything else. -/
noncomputable def twoPileSwap (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Equiv.Perm (Fin N) :=
  Equiv.ofBijective (tpSwapCore N m k hm hk0 hk1)
    ⟨tpSwapCore_injective N m k hm hk0 hk1,
      Finite.surjective_of_injective (tpSwapCore_injective N m k hm hk0 hk1)⟩

/-- `twoPileSwap` is an involution. -/
theorem twoPileSwap_involutive (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (i : Fin N) :
    twoPileSwap N m k hm hk0 hk1 (twoPileSwap N m k hm hk0 hk1 i) = i := by
  simp only [twoPileSwap, Equiv.ofBijective]
  exact tpSwapCore_involutive N m k hm hk0 hk1 i

/-- The symm of an involution is the involution itself. -/
theorem twoPileSwap_symm_eq (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (v : Fin N) :
    (twoPileSwap N m k hm hk0 hk1).symm v = twoPileSwap N m k hm hk0 hk1 v := by
  have h1 : twoPileSwap N m k hm hk0 hk1 ((twoPileSwap N m k hm hk0 hk1).symm v) = v :=
    Equiv.apply_symm_apply _ v
  have h2 : twoPileSwap N m k hm hk0 hk1 (twoPileSwap N m k hm hk0 hk1 v) = v :=
    twoPileSwap_involutive N m k hm hk0 hk1 v
  apply (Equiv.injective _)
  rw [h1, h2]

/-- The swap applied on the lower block increases the value by `k`. -/
theorem twoPileSwap_of_blockA (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {v : Fin N} (hv : m - k ≤ v.val ∧ v.val < m) :
    twoPileSwap N m k hm hk0 hk1 v = ⟨v.val + k, by omega⟩ := by
  dsimp only [twoPileSwap, Equiv.ofBijective]
  simp [tpSwapCore, hv]

/-- The swap applied on the upper block decreases the value by `k`. -/
theorem twoPileSwap_of_blockB (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {v : Fin N} (hv : m ≤ v.val ∧ v.val < m + k) :
    twoPileSwap N m k hm hk0 hk1 v = ⟨v.val - k, by omega⟩ := by
  dsimp only [twoPileSwap, Equiv.ofBijective]
  simp [tpSwapCore, hv]

/-- The swap fixes every other position. -/
theorem twoPileSwap_of_else (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {v : Fin N} (hv : ¬(m - k ≤ v.val ∧ v.val < m) ∧ ¬(m ≤ v.val ∧ v.val < m + k)) :
    twoPileSwap N m k hm hk0 hk1 v = v := by
  show tpSwapCore N m k hm hk0 hk1 v = v
  unfold tpSwapCore
  rw [dite_eq_right hv.1]
  rw [dite_eq_right hv.2]

/-- `(D_k v).val = v.val + k` on the lower block. -/
theorem twoPileSwap_blockA_val (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {v : Fin N} (hv : m - k ≤ v.val ∧ v.val < m) :
    (twoPileSwap N m k hm hk0 hk1 v).val = v.val + k := by
  have h := twoPileSwap_of_blockA N m k hm hk0 hk1 hv
  rw [h]

/-- `(D_k v).val = v.val − k` on the upper block. -/
theorem twoPileSwap_blockB_val (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {v : Fin N} (hv : m ≤ v.val ∧ v.val < m + k) :
    (twoPileSwap N m k hm hk0 hk1 v).val = v.val - k := by
  have h := twoPileSwap_of_blockB N m k hm hk0 hk1 hv
  rw [h]

/-- The number of cards with value in `[a, b)` (for `a ≤ b ∧ b ≤ N`). -/
theorem card_univ_filter_val_interval (N a b : Nat) (h : a ≤ b ∧ b ≤ N) :
    ((Finset.univ : Finset (Fin N)).filter (fun v => a ≤ v.val ∧ v.val < b)).card = b - a := by
  have hval_inj : Function.Injective (Fin.val : Fin N → ℕ) := fun x y h => Fin.ext h
  let S := (Finset.univ : Finset (Fin N)).filter (fun v => a ≤ v.val ∧ v.val < b)
  have himg : S.image Fin.val = Finset.Ico a b := by
    dsimp only [S]
    apply Finset.ext
    intro k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, Finset.mem_Ico]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv.2.1, hv.2.2⟩
    · intro hk
      refine ⟨Fin.mk k (Nat.lt_of_lt_of_le hk.2 h.2), ⟨True.intro, hk.1, hk.2⟩, rfl⟩
  calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S hval_inj).symm
      _ = (Finset.Ico a b).card := by rw [himg]
      _ = b - a := Nat.card_Ico a b

/-- Pile 0 of the two-pile partition is positions `[0, m)`. -/
theorem twoPilePartition_mem_zero (N m : Nat) (_hm : m ≤ N) (v : Fin N) :
    v ∈ twoPilePartition N m ⟨0, by decide⟩ ↔ v.val < m := by
  rw [twoPilePartition, memBlockCap_iff]
  simp [prefixCap]

/-- Pile 1 of the two-pile partition is positions `[m, N)`. -/
theorem twoPilePartition_mem_one (N m : Nat) (hm : m ≤ N) (v : Fin N) :
    v ∈ twoPilePartition N m ⟨1, by decide⟩ ↔ m ≤ v.val := by
  rw [twoPilePartition, memBlockCap_iff]
  simp [prefixCap]
  have hv := v.isLt
  omega

/-! ### The actual Deck→Deck finite pre/post law (§3.2 — L2d finite pre/post)

The allocation-conditioned `finiteActualLaw` above is a **surrogate**: its
pre/post kernels act on the discrete allocation space, not the deck.  The
actual finite pre/post protocol — the one the operational certificate is
about — acts on the full deck: an actual pre-reset kernel `F_P` (e.g. an
ordered local riffle), the deterministic cut `D`, and an actual post-reset
kernel `F_Q`.  This is an honest Deck→Deck composition — no fiber law is
applied — with its own triangle bound against the uniform deck.  The ideal
side is `H_P ; D ; H_Q` — the source fiber law, the cut, and the destination
fiber law. -/

/-- The source ideal reset kernel for an arbitrary partition: from any deck,
apply the uniform source-fiber law at that deck's source allocation.  This is
the Deck→Deck analogue of the allocation-level `fiberLaw (obsAlloc P hP)`. -/
noncomputable def sourceIdealResetKernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    FiniteKernel (Deck N) (Deck N) :=
  fun e => Shufflemath.FiberDisintegration.fiberLaw (obsAlloc P hP)
    (obsAlloc_surj P hP) (obsAlloc P hP e)

end Shufflemath.FiniteDeck
