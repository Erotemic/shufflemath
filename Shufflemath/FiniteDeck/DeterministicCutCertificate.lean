module

public import Shufflemath.FiniteDeck.FiberTransposition
public import Shufflemath.FiniteDeck.IdealResetBridge
public import Shufflemath.FiniteDeck.RandomCutBridge

-- Only what the results use; the full file is `Earlier/FiniteDeck/DeterministicCutCertificate.lean`.

@[expose] public section

/-!
# Deterministic-cut certificate (R1)

Downstream leaf of `FiberTransposition` and `DeterministicFixedCut`, closed as
the R1 cost+TV certificate (2026-12-05). Two halves:

**Contiguous-cut refinement** (sections 1-5):
1. `contiguousPicks` — the selected lower-block `[m-k, m)` and upper-block
   `[m, m+k)` positions as `physicalPick` values of the two-pile partition;
2. owner-classification lemmas — the arbitrary-matching position swap
   (`physicalSwapEquiv`) and the contiguous two-pile block swap (`twoPileSwap`)
   have identical allocation observations (`fixedCut_obsAlloc_eq_physicalSwap`);
3. the concrete contiguous observation square `fixedCut_afterReset_obs_square` —
   the obs-square instantiated at the contiguous cut;
4. the concrete 99-card instantiation
   `deterministicFixedCutKernel99_25_afterReset_obs_square` — the same identity
   at the production kernel `deterministicFixedCutKernel99 25`;
5. `phaseCollisionBudget_24_23_eq_telescope` — the per-phase collision budget
   equals the physical telescope bound of the (24, 23) phase.

**Terminal certificate assembly** (section 6, 2026-12-05):
- `deterministic99IdealList_apply_eq_run` — the four-phase ideal list
  (H;D;H;D;H;D;H, three size-25 cuts) equals `FiniteKernel.run TerminalReset.L 3`
  for EVERY input law — via H;D;H = L and L;H = L through the observation square,
  the membership-forget injectivity and `physicalCut_forget_pushforward`;
- `deterministic99IdealList_tv_le_q3` — the ideal side is bounded by `q3` via the
  existing `TerminalReset.ideal3_anyDeck_tv_le_q3` (no new mixing theorem);
- `deterministic99MinimalList_cost_and_tv` — the canonical 187-riffle list
  (`deterministic99MinimalList`) has cost `95 * c 0 + 92 * c 1 + 3 * cCut` and
  TV strictly below `1/1000` from EVERY deterministic start deck — by combining
  the physical-vs-ideal telescope
  (`deterministic99MinimalList_physical_vs_ideal_tv_le`, in
  `DeterministicFixedCut`) with the IDEAL q3 residual (`deterministic99IdealList_tv_le_q3`)
  via a triangle inequality, plus an exact `norm_num` scalar budget.

The terminal-only certificate assembly (H/L kernels, the q3 bound) lives in
`FiniteDeck.TerminalReset`; its per-phase perturbation telescope lives in
`Perturbation` and `FiniteDeck.CostCertificate`. No `sorry`; standard + documented
`native_decide` axioms only.
-/

namespace Shufflemath
namespace FiniteDeck

open Shufflemath

/-! ## 1. The contiguous picks -/

/-- The two selected position sets for the contiguous break-cut at `(N, m, k)`:
the lower block `[m-k, m)` (selected left) and the upper block `[m, m+k)`
(selected right).  Both are value-interval filters of the full universe; their
cardinalities are the interval sizes `k` — pure interval arithmetic. -/
noncomputable def contiguousPicks (N m k : Nat) (hm : m ≤ N)
    (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    physicalPick (twoPilePartition N m) 0 k ×
      physicalPick (twoPilePartition N m) 1 k := by
  classical
  let U : Finset (Fin N) := Finset.univ.filter (fun v => m - k ≤ v.val ∧ v.val < m)
  let V : Finset (Fin N) := Finset.univ.filter (fun v => m ≤ v.val ∧ v.val < m + k)
  refine (⟨U, ?_⟩, ⟨V, ?_⟩)
  · apply Finset.mem_powersetCard.mpr
    constructor
    · intro v hv
      have hh := (Finset.mem_filter.mp hv).2
      exact (twoPilePartition_mem_zero N m hm v).2 hh.2
    · dsimp only [U]
      rw [card_univ_filter_val_interval N (m - k) m (by omega)]
      omega
  · apply Finset.mem_powersetCard.mpr
    constructor
    · intro v hv
      have hh := (Finset.mem_filter.mp hv).2
      exact (twoPilePartition_mem_one N m hm v).2 hh.1
    · dsimp only [V]
      rw [card_univ_filter_val_interval N m (m + k) (by omega)]
      omega

/-- Membership in the lower selected position set, unfolded. -/
theorem contiguousPicks_left_mem (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (v : Fin N) :
    v ∈ (contiguousPicks N m k hm hk0 hk1).1.1 ↔ m - k ≤ v.val ∧ v.val < m := by
  simp [contiguousPicks]

/-- Membership in the upper selected position set, unfolded. -/
theorem contiguousPicks_right_mem (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (v : Fin N) :
    v ∈ (contiguousPicks N m k hm hk0 hk1).2.1 ↔ m ≤ v.val ∧ v.val < m + k := by
  simp [contiguousPicks]

/-- The lower-block owner case: for `m - k ≤ v.val < m`, both swaps send `v`
to the upper block `[m, m+k)` (pile 1). -/
private theorem contiguous_owner_lower (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (v : Fin N) (hv : m - k ≤ v.val ∧ v.val < m) :
    pileOwner (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).symm v) =
    pileOwner (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((physicalSwapEquiv (twoPilePartition N m) (twoPilePartition_isPartition N m hm) 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)).symm v) := by
  have hP := twoPilePartition_isPartition N m hm
  have hw : v ∈ (contiguousPicks N m k hm hk0 hk1).1.1 := by
    rw [contiguousPicks_left_mem]
    exact hv
  have hswap : (twoPileSwap N m k hm hk0 hk1).symm v = twoPileSwap N m k hm hk0 hk1 v :=
    twoPileSwap_symm_eq N m k hm hk0 hk1 v
  have hphys : (physicalSwapEquiv (twoPilePartition N m) hP 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)).symm v =
      (physicalSwapEquiv (twoPilePartition N m) hP 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)) v :=
    physicalSwapEquiv_symm_apply _ _ _ _ _ _ _ v
  rw [hswap, hphys]
  have hLHS : pileOwner (twoPilePartition N m) hP (twoPileSwap N m k hm hk0 hk1 v) = 1 := by
    apply (pileOwner_iff _ _ _ 1).2
    exact (twoPilePartition_mem_one N m hm (twoPileSwap N m k hm hk0 hk1 v)).2 (by
      rw [twoPileSwap_blockA_val N m k hm hk0 hk1 hv]
      omega)
  have hRHS : pileOwner (twoPilePartition N m) hP
      ((physicalSwapEquiv (twoPilePartition N m) hP 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)) v) = 1 := by
    rw [physicalSwapEquiv_apply]
    have hU := physicalSwapMap_eq_U (twoPilePartition N m) 0 1 k (contiguousPicks N m k hm hk0 hk1) v hw
    rw [hU]
    apply (pileOwner_iff _ _ _ 1).2
    have hmem := (matchingEquiv (twoPilePartition N m) 0 1 k (contiguousPicks N m k hm hk0 hk1) ⟨v, hw⟩).2
    rw [contiguousPicks_right_mem] at hmem
    exact (twoPilePartition_mem_one N m hm _).2 hmem.1
  rw [hLHS, hRHS]

/-- The upper-block owner case: for `m ≤ v.val < m + k`, both swaps send `v`
to the lower block `[m-k, m)` (pile 0). -/
private theorem contiguous_owner_upper (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (v : Fin N) (hv : m ≤ v.val ∧ v.val < m + k) :
    pileOwner (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).symm v) =
    pileOwner (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((physicalSwapEquiv (twoPilePartition N m) (twoPilePartition_isPartition N m hm) 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)).symm v) := by
  have hP := twoPilePartition_isPartition N m hm
  have hw : v ∈ (contiguousPicks N m k hm hk0 hk1).2.1 := by
    rw [contiguousPicks_right_mem]
    exact hv
  have hnot_left : v ∉ (contiguousPicks N m k hm hk0 hk1).1.1 := by
    rw [contiguousPicks_left_mem]
    intro h
    omega
  have hswap : (twoPileSwap N m k hm hk0 hk1).symm v = twoPileSwap N m k hm hk0 hk1 v :=
    twoPileSwap_symm_eq N m k hm hk0 hk1 v
  have hphys : (physicalSwapEquiv (twoPilePartition N m) hP 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)).symm v =
      (physicalSwapEquiv (twoPilePartition N m) hP 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)) v :=
    physicalSwapEquiv_symm_apply _ _ _ _ _ _ _ v
  rw [hswap, hphys]
  have hLHS : pileOwner (twoPilePartition N m) hP (twoPileSwap N m k hm hk0 hk1 v) = 0 := by
    apply (pileOwner_iff _ _ _ 0).2
    exact (twoPilePartition_mem_zero N m hm (twoPileSwap N m k hm hk0 hk1 v)).2 (by
      rw [twoPileSwap_blockB_val N m k hm hk0 hk1 hv]
      omega)
  have hRHS : pileOwner (twoPilePartition N m) hP
      ((physicalSwapEquiv (twoPilePartition N m) hP 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)) v) = 0 := by
    rw [physicalSwapEquiv_apply]
    have hV := physicalSwapMap_eq_V (twoPilePartition N m) 0 1 k (contiguousPicks N m k hm hk0 hk1) v hnot_left hw
    rw [hV]
    apply (pileOwner_iff _ _ _ 0).2
    have hmem := ((matchingEquiv (twoPilePartition N m) 0 1 k (contiguousPicks N m k hm hk0 hk1)).symm ⟨v, hw⟩).2
    rw [contiguousPicks_left_mem] at hmem
    exact (twoPilePartition_mem_zero N m hm _).2 hmem.2
  rw [hLHS, hRHS]

/-- The outside-block owner case: both swaps fix `v`. -/
private theorem contiguous_owner_else (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (v : Fin N) (hv : ¬(m - k ≤ v.val ∧ v.val < m) ∧ ¬(m ≤ v.val ∧ v.val < m + k)) :
    pileOwner (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).symm v) =
    pileOwner (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((physicalSwapEquiv (twoPilePartition N m) (twoPilePartition_isPartition N m hm) 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)).symm v) := by
  have hP := twoPilePartition_isPartition N m hm
  have hnot_left : v ∉ (contiguousPicks N m k hm hk0 hk1).1.1 := by
    rw [contiguousPicks_left_mem]
    exact hv.1
  have hnot_right : v ∉ (contiguousPicks N m k hm hk0 hk1).2.1 := by
    rw [contiguousPicks_right_mem]
    exact hv.2
  have hswap : (twoPileSwap N m k hm hk0 hk1).symm v = twoPileSwap N m k hm hk0 hk1 v :=
    twoPileSwap_symm_eq N m k hm hk0 hk1 v
  have hphys : (physicalSwapEquiv (twoPilePartition N m) hP 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)).symm v =
      (physicalSwapEquiv (twoPilePartition N m) hP 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)) v :=
    physicalSwapEquiv_symm_apply _ _ _ _ _ _ _ v
  rw [hswap, hphys]
  have hswap_eq : twoPileSwap N m k hm hk0 hk1 v = v := twoPileSwap_of_else N m k hm hk0 hk1 hv
  rw [hswap_eq]
  rw [physicalSwapEquiv_apply]
  rw [physicalSwapMap_eq_outside _ _ _ _ _ _ hnot_left hnot_right]

/-- **The owner-classification lemma**: for every position `v`, the owner of
`(twoPileSwap … ).symm v` in the two-pile partition equals the owner of
`(physicalSwapEquiv … ).symm v`. -/
theorem contiguous_obsOwner_eq (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (v : Fin N) :
    pileOwner (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((twoPileSwap N m k hm hk0 hk1).symm v) =
    pileOwner (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((physicalSwapEquiv (twoPilePartition N m) (twoPilePartition_isPartition N m hm) 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)).symm v) := by
  by_cases hv : m - k ≤ v.val ∧ v.val < m
  · exact contiguous_owner_lower N m k hm hk0 hk1 v hv
  · by_cases hv2 : m ≤ v.val ∧ v.val < m + k
    · exact contiguous_owner_upper N m k hm hk0 hk1 v hv2
    · exact contiguous_owner_else N m k hm hk0 hk1 v ⟨hv, hv2⟩

/-- **The deck-level observation equality**: the contiguous cut deck and the
arbitrary-matching position swap deck have the same two-pile allocation. -/
theorem fixedCut_obsAlloc_eq_physicalSwap (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (d : Deck N) :
    obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (fixedCutDeck hm hk0 hk1 d) =
    obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((physicalSwapEquiv (twoPilePartition N m) (twoPilePartition_isPartition N m hm) 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)).trans d) := by
  apply Subtype.ext
  funext y
  show pileOwner (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((fixedCutDeck hm hk0 hk1 d).symm y) =
    pileOwner (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (((physicalSwapEquiv (twoPilePartition N m) (twoPilePartition_isPartition N m hm) 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)).trans d).symm y)
  rw [fixedCutDeck]
  have hsymm1 : ((twoPileSwap N m k hm hk0 hk1).trans d).symm y =
      (twoPileSwap N m k hm hk0 hk1).symm (d.symm y) := by
    rw [Equiv.symm_trans_apply]
  have hsymm2 : ((physicalSwapEquiv (twoPilePartition N m) (twoPilePartition_isPartition N m hm) 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)).trans d).symm y =
      (physicalSwapEquiv (twoPilePartition N m) (twoPilePartition_isPartition N m hm) 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)).symm (d.symm y) := by
    rw [Equiv.symm_trans_apply]
  rw [hsymm1, hsymm2]
  exact contiguous_obsOwner_eq N m k hm hk0 hk1 (d.symm y)

/-- The plain-function form of the deck-level observation equality. -/
theorem fixedCut_obsAlloc_fn (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    (fun d => obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      (fixedCutDeck hm hk0 hk1 d)) =
    (fun d => obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)
      ((physicalSwapEquiv (twoPilePartition N m) (twoPilePartition_isPartition N m hm) 0 1 k (by decide)
        (contiguousPicks N m k hm hk0 hk1)).trans d)) := by
  funext d
  exact fixedCut_obsAlloc_eq_physicalSwap N m k hm hk0 hk1 d

/-- **Concrete contiguous square**: the landed obs-square instantiated at the
contiguous cut. -/
theorem fixedCut_afterReset_obs_square (N m k : Nat) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    FiniteKernel.comp (FiniteKernel.comp (sourceIdealResetKernel (twoPilePartition N m)
      (twoPilePartition_isPartition N m hm))
      (FiniteKernel.deterministic (fixedCutDeck hm hk0 hk1)))
      (FiniteKernel.deterministic (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm))) =
    FiniteKernel.comp (FiniteKernel.deterministic (obsAlloc (twoPilePartition N m)
      (twoPilePartition_isPartition N m hm)))
      (fun A => fixedPairKernel A 0 1 k (by decide) (by
        have hh : (twoPilePartition N m 0).card = m := twoPilePartition_card N m hm 0
        rw [hh]; exact hk0) (by
        have hh : (twoPilePartition N m 1).card = N - m := by
          rw [twoPilePartition_card N m hm]
          simp
        rw [hh]; exact hk1)) := by
  have hbasis := fixedPositionSwap_afterReset_obs_square (twoPilePartition N m)
    (twoPilePartition_isPartition N m hm) 0 1 k (by decide)
    (by
      have hh : (twoPilePartition N m 0).card = m := twoPilePartition_card N m hm 0
      rw [hh]; exact hk0)
    (by
      have hh : (twoPilePartition N m 1).card = N - m := by
        rw [twoPilePartition_card N m hm]
        simp
      rw [hh]; exact hk1)
    (contiguousPicks N m k hm hk0 hk1)
  have hfn := fixedCut_obsAlloc_fn N m k hm hk0 hk1
  have hkernels : FiniteKernel.comp (FiniteKernel.comp (sourceIdealResetKernel (twoPilePartition N m)
      (twoPilePartition_isPartition N m hm))
      (FiniteKernel.deterministic (fixedCutDeck hm hk0 hk1)))
      (FiniteKernel.deterministic (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm))) =
    FiniteKernel.comp (FiniteKernel.comp (sourceIdealResetKernel (twoPilePartition N m)
      (twoPilePartition_isPartition N m hm))
      (FiniteKernel.deterministic (fun d : Deck N =>
        (physicalSwapEquiv (twoPilePartition N m) (twoPilePartition_isPartition N m hm) 0 1 k (by decide)
          (contiguousPicks N m k hm hk0 hk1)).trans d)))
      (FiniteKernel.deterministic (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm))) := by
    funext e
    show FiniteKernel.apply
        (FiniteKernel.apply (sourceIdealResetKernel (twoPilePartition N m) (twoPilePartition_isPartition N m hm) e)
          (FiniteKernel.deterministic (fixedCutDeck hm hk0 hk1)))
        (FiniteKernel.deterministic (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm))) =
      FiniteKernel.apply
        (FiniteKernel.apply (sourceIdealResetKernel (twoPilePartition N m) (twoPilePartition_isPartition N m hm) e)
          (FiniteKernel.deterministic (fun d : Deck N =>
            (physicalSwapEquiv (twoPilePartition N m) (twoPilePartition_isPartition N m hm) 0 1 k (by decide)
              (contiguousPicks N m k hm hk0 hk1)).trans d)))
        (FiniteKernel.deterministic (obsAlloc (twoPilePartition N m) (twoPilePartition_isPartition N m hm)))
    rw [GSR.apply_deterministic, GSR.apply_deterministic, Convexity.StdSimplex.map_map]
    rw [hfn]
    rw [GSR.apply_deterministic, GSR.apply_deterministic, Convexity.StdSimplex.map_map]
  rw [hkernels]
  exact hbasis

/-! ## A. The four-phase ideal list collapses to `TerminalReset.L` thrice -/

-- Short opaque names keep the proof-state output small. All three names
-- refer to the existing production operations, not substitute operations.

-- 1. Two descriptions of a fiber have exactly the same members.

-- 2. Specialization of the sequential ideal riffles to the SAME reset.
-- Use equality of the capacity functions before applying the bridge, rather
-- than rewriting an index under a dependent proof of its sum.

-- 3. The ONLY remaining nontrivial kernel bridge. The allocation square
-- has already been proved for the actual contiguous cut. Push it through
-- the forget map and use the newly landed physicalCut_forget_pushforward.

-- 4. The post-reset erases ALL ordering differences, so this is a full
-- deck-kernel equality, not just a marginal comparison.

-- L already finishes in a uniform CommanderMembershipKernels.membership fiber. Note the direction:
-- L;H = L, whereas TerminalReset.comp_H_L_eq_L is H;L = L.

-- 5. Exact ideal-list identity for ARBITRARY input laws, as required by
-- the semantic acceptance standard. No new scalar q4 is needed.

-- 6. Exact operator-required export. This concerns the actual costed list.

end FiniteDeck
end Shufflemath
