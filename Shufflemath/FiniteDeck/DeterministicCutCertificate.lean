module

public import Shufflemath.FiniteDeck.FiberTransposition
public import Shufflemath.FiniteDeck.DeterministicFixedCut
public import Shufflemath.FiniteDeck.PhysicalProtocol
public import Shufflemath.FiniteDeck.IdealResetBridge
public import Shufflemath.FiniteDeck.TerminalReset
public import Shufflemath.FiniteDeck.CommanderBridge
public import Shufflemath.FiniteDeck.Gate6Row
public import Shufflemath.ProtocolCertificate
public import Shufflemath.Perturbation
public import Shufflemath.FiniteDeck.CostCertificate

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
open CommanderPhysicalExchange
open CommanderMembershipKernels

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

/-- **Scalar consistency check**: the per-phase collision budget used by the four-phase
schedule is exactly the physical telescope bound of the (24, 23) phase — i.e. the scalar
budget in `fourPhaseCutBudget` is the honest `∑ i, choose(n_i, 2)/2^{t_i}` of the
physical-riffle phase with `t = (24, 23)`. This is the per-phase perturbation contribution;
the q3 ideal residual is NOT included here. -/
theorem phaseCollisionBudget_24_23_eq_telescope :
    phaseCollisionBudget 24 23 =
      pileTelescopeBound 2 twoPileCap99 (fun i => if i.val = 0 then 2 ^ 24 else 2 ^ 23) := by
  unfold phaseCollisionBudget pileTelescopeBound
  simp [twoPileCap99, List.finRange]
  norm_num [Nat.choose]

/-- **Concrete 99-card instantiation**: the obs-square at the production kernel
`deterministicFixedCutKernel99 25` — the same observation identity as
`fixedPositionSwap_afterReset_obs_square`, restricted to the concrete contiguous
position swap used by the canonical 187-riffle protocol. -/
theorem deterministicFixedCutKernel99_25_afterReset_obs_square :
    FiniteKernel.comp (FiniteKernel.comp (sourceIdealResetKernel (twoPilePartition 99 50)
      (twoPilePartition_isPartition 99 50 (by norm_num)))
      (deterministicFixedCutKernel99 25 (by norm_num) (by norm_num)))
      (FiniteKernel.deterministic (obsAlloc (twoPilePartition 99 50)
        (twoPilePartition_isPartition 99 50 (by norm_num)))) =
    FiniteKernel.comp (FiniteKernel.deterministic (obsAlloc (twoPilePartition 99 50)
      (twoPilePartition_isPartition 99 50 (by norm_num))))
      (fun A => fixedPairKernel A 0 1 25 (by decide) (by
        have hh : (twoPilePartition 99 50 0).card = 50 := twoPilePartition_card 99 50 (by norm_num) 0
        rw [hh]; exact (by norm_num : 25 ≤ 50)) (by
        have hh : (twoPilePartition 99 50 1).card = 49 := by
          rw [twoPilePartition_card 99 50 (by norm_num)]
          simp
        rw [hh]; exact (by norm_num : 25 ≤ 49))) := by
  exact fixedCut_afterReset_obs_square 99 50 25 (by norm_num) (by norm_num) (by norm_num)


/-! ## §3. The Commander kernel connection — the forget map is injective

For two allocations on the two-pile partition, equal 0-pile card sets give
equal owner functions (the left set determines the owner for two piles).
This is the injectivity lemma the physical-cut pushforward equality depends on. -/

/-- **§3a.** The membership forget map is injective on the two-pile allocation
type: equal 0-pile card sets give equal allocations. -/
theorem allocationForgetMembership_injective (hm : 50 ≤ 99)
    {A B : Allocation 99 2 (fun i => (twoPilePartition 99 50 i).card)}
    (h : allocationForgetMembership hm A = allocationForgetMembership hm B) :
    A = B := by
  apply Subtype.ext
  funext x
  have hset : pileCard A 0 = pileCard B 0 := congrArg Subtype.val h
  have hmem : A.val x = 0 ↔ B.val x = 0 := by
    constructor
    · intro hA
      have h : x ∈ pileCard A 0 := by
        simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hA
      rw [hset] at h
      simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    · intro hB
      have h : x ∈ pileCard B 0 := by
        simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hB
      rw [← hset] at h
      simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
  apply Fin.eq_of_val_eq
  have h1 : (A.val x).val = 0 ↔ (B.val x).val = 0 := by
    constructor
    · intro hA0
      have hA : A.val x = 0 := by apply Fin.eq_of_val_eq; exact hA0
      have hB : B.val x = 0 := hmem.mp hA
      simp [hB]
    · intro hB0
      have hB : B.val x = 0 := by apply Fin.eq_of_val_eq; exact hB0
      have hA : A.val x = 0 := hmem.mpr hB
      simp [hA]
  by_cases hA0 : (A.val x).val = 0
  · have hB0 : (B.val x).val = 0 := h1.mp hA0
    exact hA0.trans hB0.symm
  · have hB0 : ¬ (B.val x).val = 0 := fun hh => hA0 (h1.mpr hh)
    have hA1 : (A.val x).val = 1 := by
      have h2 : (A.val x).val < 2 := Fin.is_lt _
      omega
    have hB1 : (B.val x).val = 1 := by
      have h2 : (B.val x).val < 2 := Fin.is_lt _
      omega
    exact hA1.trans hB1.symm



/-! ## §3b. The physical-cut pushforward equals the physical exchange law

The Commander kernel connection: the physical deterministic cut, applied at the
production (99, 50, 25) parameters and pushed through the membership forget
map, is exactly the physical exchange law.  Both sides have equal masses —
`(choose 50 25 * choose 49 25)⁻¹` on the reachable memberships, zero
elsewhere — by the same `range_iff_mem_of_card_eq` card arithmetic as `choice_range`. -/

/-- The noise type of the cut at the production (99, 50, 25) parameters. -/
abbrev cutNoise99 : Type :=
  Pick ((twoPilePartition 99 50 0).card) 25 × Pick ((twoPilePartition 99 50 1).card) 25

/-- The noise cardinality is the choice product. -/
theorem cutNoise99_card (hm : 50 ≤ 99) :
    Fintype.card cutNoise99 = Nat.choose 50 25 * Nat.choose 49 25 := by
  have h0 : (twoPilePartition 99 50 0).card = 50 := by
    rw [twoPilePartition_card 99 50 hm 0]; simp
  have h1 : (twoPilePartition 99 50 1).card = 49 := by
    rw [twoPilePartition_card 99 50 hm 1]; simp
  unfold cutNoise99
  rw [Fintype.card_prod, Pick.card, Pick.card, h0, h1]

/-- The current-scope reminder: the f-image of the cut-allocation lies in the
reachable set — the forward direction for the range equality. -/
theorem physicalCut_mem_reachable_forward (d : Deck 99) (z : cutNoise99) :
    allocationForgetMembership (by norm_num)
        (fixedPairAlloc (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by norm_num)) d)
          0 1 25 (by decide) z) ∈
      reachable25 (CommanderMembershipKernels.membership d) := by
  classical
  set A := obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by norm_num)) d with hAdef
  have hcard50 : (pileCard A 0).card = 50 := by
    have h := pileCard_card A 0
    rw [twoPilePartition_card 99 50 (by norm_num) 0] at h
    simp at h
    exact h
  have hS1 : (CommanderMembershipKernels.membership d).1 = pileCard A 0 := by
    rw [← forget_obsAlloc (by norm_num) d]
    rfl
  have h_s1 : (allocationForgetMembership (by norm_num)
      (fixedPairAlloc A 0 1 25 (by decide) z)).1 =
      (pileCard A 0 \ mapPick A 0 z.1) ∪ mapPick A 1 z.2 := by
    show pileCard (fixedPairAlloc A 0 1 25 (by decide) z) 0 = _
    exact fixedPairOwner_filter_i A 0 1 25 (by decide) z
  have hcard_s1 : ((pileCard A 0 \ mapPick A 0 z.1) ∪ mapPick A 1 z.2).card = 50 := by
    have hdisj : Disjoint (pileCard A 0 \ mapPick A 0 z.1) (mapPick A 1 z.2) := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      have hxA : x ∈ pileCard A 0 := (Finset.mem_sdiff.mp hx).1
      have hxB : x ∈ pileCard A 1 := mapPick_subset A 1 z.2 hx2
      exact (Finset.disjoint_left.mp (pileCard_disjoint A (by decide)) hxA) hxB
    have hcardL : (pileCard A 0 \ mapPick A 0 z.1).card = 25 := by
      rw [Finset.card_sdiff_of_subset (mapPick_subset A 0 z.1), hcard50, mapPick_card A 0 z.1]
    rw [Finset.card_union_of_disjoint hdisj, hcardL, mapPick_card A 1 z.2]
  have h_sdiff1 : (pileCard A 0 \ ((pileCard A 0 \ mapPick A 0 z.1) ∪ mapPick A 1 z.2)) =
      mapPick A 0 z.1 := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_sdiff] at hx
      have hA : x ∈ pileCard A 0 := hx.1
      have hout : x ∉ (pileCard A 0 \ mapPick A 0 z.1) ∪ mapPick A 1 z.2 := hx.2
      have hnotC : x ∉ mapPick A 1 z.2 := fun hc => hout (Finset.mem_union.mpr (Or.inr hc))
      have hnotB : x ∉ pileCard A 0 \ mapPick A 0 z.1 := fun hb =>
        hout (Finset.mem_union.mpr (Or.inl hb))
      by_contra hnot
      exact hnotB (Finset.mem_sdiff.mpr ⟨hA, hnot⟩)
    · intro hx
      have hA : x ∈ pileCard A 0 := mapPick_subset A 0 z.1 hx
      have hnotB : x ∉ pileCard A 0 \ mapPick A 0 z.1 := fun hb =>
        (Finset.mem_sdiff.mp hb).2 hx
      have hnotC : x ∉ mapPick A 1 z.2 := by
        intro hc
        exact (Finset.disjoint_left.mp (pileCard_disjoint A (by decide))
          (mapPick_subset A 0 z.1 hx)) (mapPick_subset A 1 z.2 hc)
      rw [Finset.mem_sdiff]
      refine ⟨hA, fun hx' => ?_⟩
      rcases Finset.mem_union.mp hx' with h1 | h2
      · exact hnotB h1
      · exact hnotC h2
  unfold reachable25 FiniteDeck.ReachSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h_sdiff2 : (((pileCard A 0 \ mapPick A 0 z.1) ∪ mapPick A 1 z.2) \ pileCard A 0) =
      mapPick A 1 z.2 := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_sdiff] at hx
      have hmem : x ∈ (pileCard A 0 \ mapPick A 0 z.1) ∪ mapPick A 1 z.2 := hx.1
      have hout : x ∉ pileCard A 0 := hx.2
      rcases Finset.mem_union.mp hmem with hmem | hmem
      · exact absurd (Finset.mem_sdiff.mp hmem).1 hout
      · exact hmem
    · intro hx
      have hxB : x ∉ pileCard A 0 := by
        intro hxA
        exact (Finset.disjoint_left.mp (pileCard_disjoint A (by decide)) hxA)
          (mapPick_subset A 1 z.2 hx)
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_union.mpr (Or.inr hx), hxB⟩
  have h1 : ((CommanderMembershipKernels.membership d).1 \
      (allocationForgetMembership (by norm_num)
        (fixedPairAlloc A 0 1 25 (by decide) z)).1).card = 25 := by
    rw [hS1, h_s1, h_sdiff1]
    exact mapPick_card A 0 z.1
  have h2 : (((allocationForgetMembership (by norm_num)
        (fixedPairAlloc A 0 1 25 (by decide) z)).1) \
      (CommanderMembershipKernels.membership d).1).card = 25 := by
    rw [h_s1, hS1, h_sdiff2]
    exact mapPick_card A 1 z.2
  exact ⟨h1, h2⟩

/-- **§3b.** The range of the cut-allocation map's forget image is exactly the
reachable set — the ∃-side equality for the pushforward. -/
theorem physicalCut_range_eq_reachable (d : Deck 99) (s : CommanderMembershipKernels.Membership) :
    (∃ z : cutNoise99, allocationForgetMembership (by norm_num)
      (fixedPairAlloc (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by norm_num)) d)
        0 1 25 (by decide) z) = s) ↔
      s ∈ reachable25 (CommanderMembershipKernels.membership d) := by
  classical
  have hfinj : Function.Injective (fun z : cutNoise99 => allocationForgetMembership (by norm_num)
      (fixedPairAlloc (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by norm_num)) d)
        0 1 25 (by decide) z)) := by
    intro z1 z2 hz
    have hA : fixedPairAlloc (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by norm_num)) d)
        0 1 25 (by decide) z1 =
        fixedPairAlloc (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by norm_num)) d)
        0 1 25 (by decide) z2 :=
      allocationForgetMembership_injective (by norm_num) hz
    exact fixedPairAlloc_injective (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by norm_num)) d)
      0 1 25 (by decide) hA
  have hcardEq : Fintype.card cutNoise99 =
      (reachable25 (CommanderMembershipKernels.membership d)).card := by
    rw [cutNoise99_card (by norm_num), ← choice_card_nat,
      choice_card_reachable (CommanderMembershipKernels.membership d)]
  exact range_iff_mem_of_card_eq _ _ hfinj
    (fun z => physicalCut_mem_reachable_forward d z) hcardEq s

/-- **§3b.** The physical-cut allocation law pushed through the membership
forget map equals the physical exchange law. -/
theorem physicalCut_forget_pushforward (d : Deck 99) :
    (fixedPairKernel (obsAlloc (twoPilePartition 99 50)
      (twoPilePartition_isPartition 99 50 (by norm_num)) d)
      0 1 25 (by decide)
      (by
        have hh : (twoPilePartition 99 50 0).card = 50 := twoPilePartition_card 99 50 (by norm_num) 0
        rw [hh]; exact (by norm_num : 25 ≤ 50))
      (by
        have hh : (twoPilePartition 99 50 1).card = 49 := by
          rw [twoPilePartition_card 99 50 (by norm_num)]
          simp
        rw [hh]; exact (by norm_num : 25 ≤ 49))).map
      (allocationForgetMembership (by norm_num)) =
    CommanderPhysicalExchange.rawExchangeMembership d := by
  classical
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro m
  show Dist.mass ((fixedPairKernel (obsAlloc (twoPilePartition 99 50)
      (twoPilePartition_isPartition 99 50 (by norm_num)) d)
      0 1 25 (by decide)
      (by
        have hh : (twoPilePartition 99 50 0).card = 50 := twoPilePartition_card 99 50 (by norm_num) 0
        rw [hh]; exact (by norm_num : 25 ≤ 50))
      (by
        have hh : (twoPilePartition 99 50 1).card = 49 := by
          rw [twoPilePartition_card 99 50 (by norm_num)]
          simp
        rw [hh]; exact (by norm_num : 25 ≤ 49))).map
      (allocationForgetMembership (by norm_num))) m =
    Dist.mass (CommanderPhysicalExchange.rawExchangeMembership d) m
  set A := obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by norm_num)) d with hAdef
  have h50 : (twoPilePartition 99 50 0).card = 50 := by
    rw [twoPilePartition_card 99 50 (by norm_num) 0]; simp
  have h49 : (twoPilePartition 99 50 1).card = 49 := by
    rw [twoPilePartition_card 99 50 (by norm_num) 1]; simp
  have : Nonempty cutNoise99 := ⟨⟨
      Classical.choice (Pick.nonempty _ _ (by rw [h50]; norm_num)),
      Classical.choice (Pick.nonempty _ _ (by rw [h49]; norm_num))⟩⟩
  have hfinj : Function.Injective (fun z : cutNoise99 => allocationForgetMembership (by norm_num)
      (fixedPairAlloc A 0 1 25 (by decide) z)) := by
    intro z1 z2 hz
    have hA : fixedPairAlloc A 0 1 25 (by decide) z1 = fixedPairAlloc A 0 1 25 (by decide) z2 :=
      allocationForgetMembership_injective (by norm_num) hz
    exact fixedPairAlloc_injective A 0 1 25 (by decide) hA
  have hRHS : Dist.mass (CommanderPhysicalExchange.rawExchangeMembership d) m =
      (if ∃ c : exchangeChoice, choiceImage d c = m then
        (Fintype.card exchangeChoice : Rat)⁻¹
      else 0) := by
    have hmap : CommanderPhysicalExchange.rawExchangeMembership d =
        (GSR.uniformDist exchangeChoice).map (choiceImage d) := rfl
    rw [hmap]
    exact GSR.map_injective_uniform_mass _ (choiceImage_injective d) m
  have hLHS : Dist.mass ((fixedPairKernel A 0 1 25 (by decide)
        (by
          have hh : (twoPilePartition 99 50 0).card = 50 := twoPilePartition_card 99 50 (by norm_num) 0
          rw [hh]; exact (by norm_num : 25 ≤ 50))
        (by
          have hh : (twoPilePartition 99 50 1).card = 49 := by
            rw [twoPilePartition_card 99 50 (by norm_num)]
            simp
          rw [hh]; exact (by norm_num : 25 ≤ 49))).map
        (allocationForgetMembership (by norm_num))) m =
      (if ∃ z : cutNoise99, allocationForgetMembership (by norm_num)
        (fixedPairAlloc A 0 1 25 (by decide) z) = m then
          (Fintype.card cutNoise99 : Rat)⁻¹
        else 0) := by
    have hmap : (fixedPairKernel A 0 1 25 (by decide)
        (by
          have hh : (twoPilePartition 99 50 0).card = 50 := twoPilePartition_card 99 50 (by norm_num) 0
          rw [hh]; exact (by norm_num : 25 ≤ 50))
        (by
          have hh : (twoPilePartition 99 50 1).card = 49 := by
            rw [twoPilePartition_card 99 50 (by norm_num)]
            simp
          rw [hh]; exact (by norm_num : 25 ≤ 49))).map
        (allocationForgetMembership (by norm_num)) =
      (GSR.uniformDist cutNoise99).map
        (fun z => allocationForgetMembership (by norm_num)
          (fixedPairAlloc A 0 1 25 (by decide) z)) := by
      unfold fixedPairKernel
      rw [Convexity.StdSimplex.map_map]
    rw [hmap]
    exact GSR.map_injective_uniform_mass _ hfinj m
  have hcard : Fintype.card cutNoise99 = Fintype.card exchangeChoice := by
    rw [cutNoise99_card (by norm_num), choice_card_nat]
  have hcond : (∃ z : cutNoise99, allocationForgetMembership (by norm_num)
      (fixedPairAlloc A 0 1 25 (by decide) z) = m) ↔
      (∃ c : exchangeChoice, choiceImage d c = m) := by
    rw [physicalCut_range_eq_reachable d m, choice_range d m]
  rw [hLHS, hRHS]
  simp only [hcond, hcard]

/-! ## The terminal-side R1 assembly — cost+TV certificate -/

/-! ## A. The four-phase ideal list collapses to `TerminalReset.L` thrice -/




-- Short opaque names keep the proof-state output small. All three names
-- refer to the existing production operations, not substitute operations.
private noncomputable def reset99 : FiniteKernel (Deck 99) (Deck 99) :=
  sourceIdealResetKernel (twoPilePartition 99 50)
    (twoPilePartition_isPartition 99 50 (by decide))

private noncomputable def cut99 : FiniteKernel (Deck 99) (Deck 99) :=
  deterministicFixedCutKernel99 25 (by decide) (by decide)

-- 1. Two descriptions of a fiber have exactly the same members.
private theorem obs99_eq_iff_membership (e d : Deck 99) :
    (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide))) e = (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide))) d ↔ CommanderMembershipKernels.membership e = CommanderMembershipKernels.membership d := by
  constructor
  · intro h
    have h' := congrArg (allocationForgetMembership (by decide)) h
    change allocationForgetMembership (by decide)
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide)) e) =
      allocationForgetMembership (by decide)
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide)) d) at h'
    simpa only [forget_obsAlloc] using h'
  · intro h
    apply allocationForgetMembership_injective (by decide)
    change allocationForgetMembership (by decide)
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide)) e) =
      allocationForgetMembership (by decide)
        (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide)) d)
    simpa only [forget_obsAlloc] using h

private theorem reset99_eq_idealLocalReset : reset99 = idealLocalReset := by
  classical
  rw [idealLocalReset, GSR.comp_deterministic_left]
  funext d
  have hfib : FiberDisintegration.fiberSet (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide))) ((obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide))) d) =
      FiberDisintegration.fiberSet CommanderMembershipKernels.membership (CommanderMembershipKernels.membership d) := by
    ext e
    simp only [FiberDisintegration.fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact obs99_eq_iff_membership e d
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro e
  change Dist.mass (FiberDisintegration.fiberLaw (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide)))
      (obsAlloc_surj (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide)))
      ((obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide))) d)) e = Dist.mass (localLift (CommanderMembershipKernels.membership d)) e
  rw [FiberDisintegration.fiberLaw_mass, localLift_mass]
  simp only [hfib, obs99_eq_iff_membership]

-- 2. Specialization of the sequential ideal riffles to the SAME reset.
-- Use equality of the capacity functions before applying the bridge, rather
-- than rewriting an index under a dependent proof of its sum.
private theorem pileIdealProtocol_congr99 (n n' : Fin 2 → Nat)
    (h : n = n') (hs : (∑ i, n i) = 99) (hs' : (∑ i, n' i) = 99) :
    pileIdealProtocol 99 2 n hs = pileIdealProtocol 99 2 n' hs' := by
  subst n'
  rfl

private theorem pileIdeal99_eq_reset99 :
    pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum = reset99 := by
  have hcap : twoPileCap99 = (fun i : Fin 2 => if i = 0 then 50 else 99 - 50) := by
    funext i
    fin_cases i <;> rfl
  calc
    _ = pileIdealProtocol 99 2 (fun i => if i = 0 then 50 else 99 - 50)
        (twoPilePartition_sum 99 50 (by decide)) :=
      pileIdealProtocol_congr99 _ _ hcap _ _
    _ = reset99 := by
      rw [pileIdealProtocol_eq_reset] <;> rfl

-- 3. The ONLY remaining nontrivial kernel bridge. The allocation square
-- has already been proved for the actual contiguous cut. Push it through
-- the forget map and use the newly landed physicalCut_forget_pushforward.
private theorem reset99_cut99_membership :
    FiniteKernel.comp (FiniteKernel.comp reset99 cut99)
      (FiniteKernel.deterministic CommanderMembershipKernels.membership) = rawExchangeMembership := by
  classical
  funext d
  change FiniteKernel.apply (FiniteKernel.apply (reset99 d) cut99)
    (FiniteKernel.deterministic CommanderMembershipKernels.membership) = rawExchangeMembership d
  rw [GSR.apply_deterministic]
  have hs := deterministicFixedCutKernel99_25_afterReset_obs_square
  rw [GSR.comp_deterministic_left] at hs
  have hrow := congrFun hs d
  change FiniteKernel.apply (FiniteKernel.apply (reset99 d) cut99)
    (FiniteKernel.deterministic (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide)))) = _ at hrow
  rw [GSR.apply_deterministic] at hrow
  have h := congrArg (fun (mu : Dist (Allocation 99 2
      (fun i => (twoPilePartition 99 50 i).card))) =>
      mu.map (allocationForgetMembership (by decide))) hrow
  rw [Convexity.StdSimplex.map_map] at h
  have hforget : (fun e => allocationForgetMembership (by decide) (obsAlloc (twoPilePartition 99 50) (twoPilePartition_isPartition 99 50 (by decide)) e)) = CommanderMembershipKernels.membership := by
    funext e
    exact forget_obsAlloc (by decide) e
  rw [hforget] at h
  exact h.trans (physicalCut_forget_pushforward d)

-- 4. The post-reset erases ALL ordering differences, so this is a full
-- deck-kernel equality, not just a marginal comparison.
private theorem reset99_cut99_reset99_eq_L :
    FiniteKernel.comp (FiniteKernel.comp reset99 cut99) reset99 = TerminalReset.L := by
  calc
    _ = FiniteKernel.comp (FiniteKernel.comp reset99 cut99)
        (FiniteKernel.comp (FiniteKernel.deterministic CommanderMembershipKernels.membership) localLift) :=
      congrArg (FiniteKernel.comp (FiniteKernel.comp reset99 cut99)) reset99_eq_idealLocalReset
    _ = FiniteKernel.comp (FiniteKernel.comp (FiniteKernel.comp reset99 cut99)
        (FiniteKernel.deterministic CommanderMembershipKernels.membership)) localLift :=
      (FiniteKernel.comp_assoc _ _ _).symm
    _ = FiniteKernel.comp rawExchangeMembership localLift := by
      rw [reset99_cut99_membership]
    _ = TerminalReset.L := TerminalReset.L_eq_idealFullRound.symm

-- L already finishes in a uniform CommanderMembershipKernels.membership fiber. Note the direction:
-- L;H = L, whereas TerminalReset.comp_H_L_eq_L is H;L = L.
private theorem L_reset99_eq_L :
    FiniteKernel.comp TerminalReset.L reset99 = TerminalReset.L := by
  calc
    _ = FiniteKernel.comp (FiniteKernel.comp rawExchangeMembership localLift)
        (FiniteKernel.comp (FiniteKernel.deterministic CommanderMembershipKernels.membership) localLift) := by
      rw [TerminalReset.L_eq_idealFullRound, reset99_eq_idealLocalReset] <;> rfl
    _ = FiniteKernel.comp rawExchangeMembership
        (FiniteKernel.comp (FiniteKernel.comp localLift (FiniteKernel.deterministic CommanderMembershipKernels.membership)) localLift) := by
      simp only [FiniteKernel.comp_assoc]
    _ = FiniteKernel.comp rawExchangeMembership localLift := by
      rw [localLift_preserves_membership, FiniteKernel.comp_id_left]
    _ = TerminalReset.L := TerminalReset.L_eq_idealFullRound.symm

private theorem apply_reset_cut_reset (mu : Dist (Deck 99)) :
    FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply mu reset99) cut99) reset99 =
      FiniteKernel.apply mu TerminalReset.L := by
  calc
    _ = FiniteKernel.apply mu (FiniteKernel.comp (FiniteKernel.comp reset99 cut99) reset99) := by
      rw [← FiniteKernel.apply_comp, ← FiniteKernel.apply_comp]
    _ = _ := by rw [reset99_cut99_reset99_eq_L]

private theorem apply_L_cut_reset (mu : Dist (Deck 99)) :
    FiniteKernel.apply (FiniteKernel.apply (FiniteKernel.apply mu TerminalReset.L) cut99) reset99 =
      FiniteKernel.apply (FiniteKernel.apply mu TerminalReset.L) TerminalReset.L := by
  have h : FiniteKernel.apply (FiniteKernel.apply mu TerminalReset.L) reset99 =
      FiniteKernel.apply mu TerminalReset.L := by
    rw [FiniteKernel.apply_comp, L_reset99_eq_L]
  calc
    _ = FiniteKernel.apply (FiniteKernel.apply
          (FiniteKernel.apply (FiniteKernel.apply mu TerminalReset.L) reset99) cut99) reset99 := by rw [h]
    _ = _ := apply_reset_cut_reset (FiniteKernel.apply mu TerminalReset.L)

-- 5. Exact ideal-list identity for ARBITRARY input laws, as required by
-- the semantic acceptance standard. No new scalar q4 is needed.
theorem deterministic99IdealList_apply_eq_run (mu : Dist (Deck 99)) :
    FiniteKernel.apply mu (compList [pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
      deterministicFixedCutKernel99 25 (by decide) (by decide),
      pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
      deterministicFixedCutKernel99 25 (by decide) (by decide),
      pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
      deterministicFixedCutKernel99 25 (by decide) (by decide),
      pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum]) =
      FiniteKernel.run TerminalReset.L 3 mu := by
  rw [pileIdeal99_eq_reset99]
  change FiniteKernel.apply mu (compList [reset99, cut99, reset99, cut99, reset99, cut99, reset99]) = _
  simp only [apply_compList, compList_nil, FiniteKernel.apply_id_left]
  rw [apply_reset_cut_reset mu, apply_L_cut_reset mu,
      apply_L_cut_reset (FiniteKernel.apply mu TerminalReset.L)] <;>
    simp only [FiniteKernel.run_succ] <;> rfl

theorem deterministic99IdealList_tv_le_q3 (d : Deck 99) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
      (compList [pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
        deterministicFixedCutKernel99 25 (by decide) (by decide),
        pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
        deterministicFixedCutKernel99 25 (by decide) (by decide),
        pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum,
        deterministicFixedCutKernel99 25 (by decide) (by decide),
        pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum]))
      (GSR.uniformDist (Deck 99)) ≤ q3 := by
  rw [deterministic99IdealList_apply_eq_run]
  exact TerminalReset.ideal3_anyDeck_tv_le_q3 d

private theorem final_collision_scalar :
    3 * pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i) +
      pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ finalPhaseCounts i) + q3 < (1 : Rat) / 1000 := by
  have hm : pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ minimalPhaseCounts i) =
      phaseCollisionBudget 24 23 := phaseCollisionBudget_24_23_eq_telescope.symm
  have hf : pileTelescopeBound 2 twoPileCap99 (fun i => 2 ^ finalPhaseCounts i) =
      phaseCollisionBudget 23 23 := by
    unfold phaseCollisionBudget pileTelescopeBound
    simp [twoPileCap99, finalPhaseCounts, List.finRange] <;> norm_num [Nat.choose]
  rw [hm, hf]
  norm_num [phaseCollisionBudget, Shufflemath.q3]

-- 6. Exact operator-required export. This concerns the actual costed list.
theorem deterministic99MinimalList_cost_and_tv (d : Deck 99) (c : Fin 2 → Rat)
    (hc : ∀ i, 0 ≤ c i) (cCut : Rat) (hCut : 0 ≤ cCut) :
    CostedKernel.protocolCost (deterministic99MinimalList c hc cCut hCut) =
      95 * c 0 + 92 * c 1 + 3 * cCut ∧
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
      (ProtocolCertificate.kernelOfCosted (deterministic99MinimalList c hc cCut hCut)))
      (GSR.uniformDist (Deck 99)) < 1 / 1000 := by
  constructor
  · exact deterministic99MinimalList_cost c hc cCut hCut
  · have hphys := deterministic99MinimalList_physical_vs_ideal_tv_le c hc cCut hCut (Dist.pointMass d)
    have hideal := deterministic99IdealList_tv_le_q3 d
    exact lt_of_le_of_lt (le_trans (Dist.tv_triangle _ _ _) (add_le_add hphys hideal)) final_collision_scalar



end FiniteDeck
end Shufflemath
