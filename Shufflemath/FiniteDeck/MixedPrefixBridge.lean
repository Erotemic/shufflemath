module

public import Shufflemath.FiniteDeck.MixedOptimizer
public import Shufflemath.FiniteDeck.MixedChain
public import Shufflemath.FiniteDeck.MixedChainBridge
public import Shufflemath.FiniteDeck.MixedPhysical
public import Shufflemath.FiniteDeck.PhysicalFixedPair
public import Shufflemath.FiniteDeck.FixedPairExchange
public import Shufflemath.FiniteDeck.SubsetExchange
public import Shufflemath.FiniteDeck.BLRefinement
public import Shufflemath.FiniteDeck.BLDisintegration
public import Shufflemath.FiniteDeck.UniformTransport
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.MultiExchange
public import Shufflemath.FiniteDeck.TwoPile
public import Shufflemath.FiniteDeck.WithinPileOrbit
public import Shufflemath.FiniteDeck.A3KernelLaw
public import Shufflemath.FiniteDeck.PositionAction
public import Shufflemath.FiniteDeck.ExactTV
public import Shufflemath.BernoulliLaplaceGeneral
public import Shufflemath.Gate6Crux
public import Shufflemath.Gate6K1Capstone
public import Shufflemath.GSR
public import Shufflemath.FiberDisintegration
public import Shufflemath.KernelReset
public import Shufflemath.Perturbation
public import Shufflemath.ProtocolCertificate
public import Shufflemath.Finite
public import Shufflemath.TotalVariation
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open MixedOptimizer
open MixedChain
open MixedChainBridge
open BernoulliLaplaceGeneral (BLState ExchangeAdmissible blStationary)

/-!
# The exchange-prefix bridge of the mixed physical protocol (guide §4.2)

This module proves `mixedPhysicalList_sound`: for every mixed candidate whose
exchange sizes are legal for the Commander split, the total-variation distance
between the law of the **literal** mixed physical protocol — one cost-1 physical
subset exchange per `seq` entry, then exactly `r` left and `s` right within-pile
binary riffles — run from the identity deck, and the uniform deck law, is at most
the canonical certified budget

```
mixedCertifiedBudget c = reducedChainTV 99 50 50 c.seq
                       + productTVNum 50 49 (2^r) (2^s) / productTVDen 50 49 (2^r) (2^s).
```

The proof is the exchange-prefix / terminal-riffle split already established in
`MixedPhysical`, plus three bridges proved here:

* **Bridge A** (`compList_square`): the physical subset-exchange steps commute
  through the deck→membership observation, so the exchange prefix observed in
  `Membership 99 50` equals the deterministic observation followed by the list of
  allocation-level subset-exchange kernels.
* **Bridge B** (`ucfm_compList`): the uniform count-fiber lift intertwines the
  subset-exchange list with the reduced-chain macro kernel
  (`g4MacroIntertwining` iterated).
* the **prefix bridge**: the observed exchange prefix of the literal protocol,
  started from the identity deck, is exactly the reduced-chain law
  `ChainSpec.law spec50 (chainStepsOf c.seq …) (pointMass x0)` pushed through the
  uniform count-fiber lift `uniformCountFiberMembership pStar`.

The terminal leg is bounded row-wise against the ideal reset by
`mixedTerminal_rowTV_le`, and the lift-to-uniform step is the exact TV isometry
`tv_lift_isometry` at the recovery `hrecover pStar`.  No ideal `rawExchange`
kernel, no collision-sum slack, and no `hbudgetSound`-style premise appears
anywhere: every step is the literal cost-1 physical kernel.
-/

section Setup

variable {N m r : Nat}

/-- The Commander left-pile bound. -/
theorem hm50 : 50 ≤ 99 := by norm_num

/-- The Commander reduced-chain specification: `N = 99`, `m = r = 50`. -/
def spec50 : ChainSpec 99 50 50 where
  h0m := by norm_num
  hmn := by norm_num
  hrN := by norm_num

/-- The unit-exchange admissible certificate used for the count-fiber lift; its
`k` is irrelevant because `uniformCountFiberMembership` only reads `N m r`. -/
def pStar : ExchangeAdmissible where
  N := 99
  m := 50
  r := 50
  k := 1
  h0m := by norm_num
  hmn := by norm_num
  hrN := by norm_num
  hk0 := by norm_num
  hkm := by norm_num
  hknm := by norm_num

/-- The two-pile membership observation of an allocation: its **left** pile.  The
right pile is the forced complement, so the left component determines the
membership. -/
noncomputable def memFun (A : Allocation 99 2 (fun i => (mixedPileBlock i).card)) :
    Membership 99 50 :=
  ⟨pileCard A 0, by
    have h : (pileCard A (0 : Fin 2)).card = (mixedPileBlock 0).card := pileCard_card A 0
    rw [h]
    exact mixedPileBlock_card0⟩

/-- The identity deck: the deterministic starting arrangement. -/
def d0 : Deck 99 := 1

/-- The initial membership of the identity deck: its left pile is exactly the
original left positions. -/
def M0 : Membership 99 50 := membership 99 50 hm50 d0

/-- The Commander start `x = m = 50` is a legal macrostate (here `r = m`). -/
theorem hm50mem : 50 ∈ chainStates 99 50 50 :=
  (start_mem_chainStates_iff spec50).mpr (by norm_num)

/-- The macrostate of the identity deck with original-owner marks: count `50`. -/
def x0 : BLState 99 50 50 :=
  ⟨50, (chainStates_mem 50).mp hm50mem⟩

/-- The uniform count-fiber membership lift at the unit certificate.  Its rows
depend only on `N m r`, so it is definitionally the same kernel as
`uniformCountFiberMembership` at any admissible certificate with `N = 99`,
`m = 50`, `r = 50`: the structure projections iota-reduce to the literals. -/
noncomputable def u50 :
    FiniteKernel (BLState 99 50 50) (Membership 99 50) :=
  uniformCountFiberMembership pStar

/-- `(0 : Fin 2) ≠ 1`, the two-pile index distinctness used throughout. -/
theorem ne01 : (0 : Fin 2) ≠ 1 := by decide

/-- The physical step kernel of one typed exchange step: the literal cost-1
physical subset exchange of size `s.k` between the two mixed pile blocks. -/
noncomputable def physStep (s : ChainStep 99 50 50) : FiniteKernel (Deck 99) (Deck 99) :=
  (mixedPhysicalExchange s.k s.hknm).step

end Setup

section Blocks

/-- The left pile block is the original left positions. -/
theorem mixedPileBlock0_eq_leftPositions : mixedPileBlock 0 = leftPositions 99 50 hm50 := by
  ext x
  rw [mixedPileBlock0_mem_iff, memLeftPositions_val]

/-- The right pile block is the original right positions. -/
theorem mixedPileBlock1_eq_rightPositions : mixedPileBlock 1 = rightPositions 99 50 hm50 := by
  ext x
  rw [mixedPileBlock1_mem_iff, memRightPositions_val]

/-- The marked set (original-owner cards) is the original left positions. -/
theorem markedSet_eq_leftPositions : markedSet 99 50 hm50 = leftPositions 99 50 hm50 := by
  show (Finset.univ : Finset (Fin 50)).image (Fin.castLE hm50)
    = (Finset.univ : Finset (Fin 50)).image (Fin.castLE hm50)
  rfl

/-- The left cards of the identity deck are the original left positions. -/
theorem leftCards_one : leftCards 99 50 hm50 d0 = leftPositions 99 50 hm50 := by
  show (leftPositions 99 50 hm50).image (fun p => d0 p) = leftPositions 99 50 hm50
  have h : (fun p : Fin 99 => d0 p) = id := by funext p; rfl
  rw [h, Finset.image_id]

/-- The deck→membership observation factors as `memFun ∘ obsAlloc`. -/
theorem membership_eq_memFun_obsAlloc :
    membership 99 50 hm50
      = fun d => memFun (obsAlloc mixedPileBlock mixedPileBlock_isPartition d) := by
  funext d
  apply Subtype.ext
  show leftCards 99 50 hm50 d = pileCard (obsAlloc mixedPileBlock mixedPileBlock_isPartition d) 0
  rw [obsAlloc_pileCard, mixedPileBlock0_eq_leftPositions]
  rfl

end Blocks

section DetHelpers

/-- The deterministic observation of a composite map factors through `comp`. -/
theorem det_comp_det {γ : Type*} (g : Deck 99 → γ) (f : γ → Membership 99 50) :
    FiniteKernel.deterministic (fun d => f (g d))
      = FiniteKernel.comp (FiniteKernel.deterministic g) (FiniteKernel.deterministic f) := by
  funext d
  show Dist.pointMass (f (g d))
    = FiniteKernel.comp (FiniteKernel.deterministic g) (FiniteKernel.deterministic f) d
  have hcomp : FiniteKernel.comp (FiniteKernel.deterministic g) (FiniteKernel.deterministic f) d
      = FiniteKernel.apply (FiniteKernel.deterministic g d) (FiniteKernel.deterministic f) := rfl
  rw [hcomp, show FiniteKernel.deterministic g d = Dist.pointMass (g d) from rfl,
    FiniteKernel.deterministic_apply_pointMass]

/-- For a point-mass start, pushing through a kernel and then a map equals
evaluating the composed kernel at the point. -/
theorem apply_pointMass_map_det {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (K : FiniteKernel α β) (f : β → γ) (d : α) :
    (FiniteKernel.apply (Dist.pointMass d) K).map f
      = (FiniteKernel.comp K (FiniteKernel.deterministic f)) d := by
  rw [FiniteKernel.apply_pointMass, ← FiniteKernel.apply_deterministic_eq_map]
  rfl

end DetHelpers

section Reachability

variable (A : Allocation 99 2 (fun i => (mixedPileBlock i).card))

/-- Cards not in allocation pile `0` but in a target membership lie in pile `1`. -/
theorem sdiff_pile0_subset_pile1 (T : Membership 99 50) :
    T.1 \ pileCard A 0 ⊆ pileCard A 1 := by
  intro x hx
  obtain ⟨hxT, hx0⟩ := Finset.mem_sdiff.mp hx
  have hlt := (A.val x).isLt
  have hcase : (A.val x).val = 0 ∨ (A.val x).val = 1 := by omega
  rcases hcase with h | h
  · have hmem : x ∈ pileCard A 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, Fin.eq_of_val_eq h⟩
    exact absurd hmem hx0
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, Fin.eq_of_val_eq h⟩

/-- The sdiff–union identity (a): removing the exchanged image from the pile
leaves exactly the held-back cards `U`. -/
theorem pile0_sdiff_union_identity_a {U V : Finset (Fin 99)}
    (hU : U ⊆ pileCard A 0) (hV : V ⊆ pileCard A 1) :
    pileCard A 0 \ ((pileCard A 0 \ U) ∪ V) = U := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx0, hnot⟩ := Finset.mem_sdiff.mp hx
    by_contra hxU
    exact hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx0, hxU⟩)))
  · intro hx
    refine Finset.mem_sdiff.mpr ⟨hU hx, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 hx
    · exact (Finset.disjoint_right.mp (pileCard_disjoint A ne01) (hV h2)) (hU hx)

/-- The sdiff–union identity (b): intersecting the exchanged image with the
complement of the pile leaves exactly the incoming cards `V`. -/
theorem pile0_sdiff_union_identity_b {U V : Finset (Fin 99)}
    (hU : U ⊆ pileCard A 0) (hV : V ⊆ pileCard A 1) :
    ((pileCard A 0 \ U) ∪ V) \ pileCard A 0 = V := by
  ext x
  constructor
  · intro hx
    obtain ⟨hunion, hx0⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp hunion with h1 | h2
    · exact absurd (Finset.mem_sdiff.mp h1).1 hx0
    · exact h2
  · intro hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hx), ?_⟩
    intro hx0
    exact (Finset.disjoint_right.mp (pileCard_disjoint A ne01) (hV hx)) hx0

/-- The union identity for the backward reconstruction: held-back cards union
incoming cards rebuild the target membership. -/
theorem pile0_union_sdiff_identity (T : Membership 99 50) :
    (pileCard A 0 \ (pileCard A 0 \ T.1)) ∪ (T.1 \ pileCard A 0) = T.1 := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- The left pile of the exchanged allocation: held-back cards union incoming
cards. -/
theorem memFun_fpa_pileCard0 (k : Nat)
    (z : Pick ((mixedPileBlock 0)).card k × Pick ((mixedPileBlock 1)).card k) :
    pileCard (fixedPairAlloc A 0 1 k ne01 z) 0
      = (pileCard A 0 \ mapPick A 0 z.1) ∪ mapPick A 1 z.2 := by
  show Finset.univ.filter (fun x => fixedPairOwner A 0 1 k z x = (0 : Fin 2))
    = (pileCard A 0 \ mapPick A 0 z.1) ∪ mapPick A 1 z.2
  exact fixedPairOwner_filter_i A 0 1 k ne01 z

/-- Reachability characterization: the `memFun` image of the fixed-pair
exchange map is exactly the memberships that trade `k` cards each way with the
left pile of `A`. -/
theorem memFun_fpa_range_iff (k : Nat) (T : Membership 99 50) :
    (∃ z : Pick ((mixedPileBlock 0)).card k × Pick ((mixedPileBlock 1)).card k,
      memFun (fixedPairAlloc A 0 1 k ne01 z) = T) ↔
    ((pileCard A 0 \ T.1).card = k ∧ (T.1 \ pileCard A 0).card = k) := by
  constructor
  · rintro ⟨z, hz⟩
    have hval : pileCard (fixedPairAlloc A 0 1 k ne01 z) 0 = T.1 :=
      congrArg Subtype.val hz
    rw [memFun_fpa_pileCard0 A k z] at hval
    constructor
    · have h1 : pileCard A 0 \ T.1 = mapPick A 0 z.1 := by
        rw [← hval]
        exact pile0_sdiff_union_identity_a A (mapPick_subset A 0 z.1)
          (mapPick_subset A 1 z.2)
      rw [h1, mapPick_card]
    · have h2 : T.1 \ pileCard A 0 = mapPick A 1 z.2 := by
        rw [← hval]
        exact pile0_sdiff_union_identity_b A (mapPick_subset A 0 z.1)
          (mapPick_subset A 1 z.2)
      rw [h2, mapPick_card]
  · rintro ⟨hA, hB⟩
    have hsubU : ∀ x ∈ pileCard A 0 \ T.1, x ∈ pileCard A 0 :=
      fun x hx => (Finset.mem_sdiff.mp hx).1
    have hsubV : ∀ x ∈ T.1 \ pileCard A 0, x ∈ pileCard A 1 :=
      sdiff_pile0_subset_pile1 A T
    let z' : Pick ((mixedPileBlock 0)).card k × Pick ((mixedPileBlock 1)).card k :=
      (pickOfCardSet' A 0 (pileCard A 0 \ T.1) hsubU hA,
        pickOfCardSet' A 1 (T.1 \ pileCard A 0) hsubV hB)
    have hz1 : z'.1 = pickOfCardSet' A 0 (pileCard A 0 \ T.1) hsubU hA := rfl
    have hz2 : z'.2 = pickOfCardSet' A 1 (T.1 \ pileCard A 0) hsubV hB := rfl
    refine ⟨z', ?_⟩
    apply Subtype.ext
    show pileCard (fixedPairAlloc A 0 1 k ne01 z') 0 = T.1
    rw [memFun_fpa_pileCard0 A k z', hz1, hz2,
      mapPick_pickOfCardSet' A 0 (pileCard A 0 \ T.1) hsubU hA,
      mapPick_pickOfCardSet' A 1 (T.1 \ pileCard A 0) hsubV hB]
    exact pile0_union_sdiff_identity A T

/-- The composite `memFun ∘ fixedPairAlloc` is injective: the exchanged
allocation's left pile determines both picked card sets. -/
theorem memFun_fpa_injective (k : Nat) :
    Function.Injective (fun z : Pick ((mixedPileBlock 0)).card k ×
      Pick ((mixedPileBlock 1)).card k => memFun (fixedPairAlloc A 0 1 k ne01 z)) := by
  intro z1 z2 h
  have hval : pileCard (fixedPairAlloc A 0 1 k ne01 z1) 0
      = pileCard (fixedPairAlloc A 0 1 k ne01 z2) 0 := congrArg Subtype.val h
  rw [memFun_fpa_pileCard0 A k z1, memFun_fpa_pileCard0 A k z2] at hval
  have hVeq : mapPick A 1 z1.2 = mapPick A 1 z2.2 := by
    ext x
    constructor
    · intro hx
      have this : x ∈ (pileCard A 0 \ mapPick A 0 z1.1) ∪ mapPick A 1 z1.2 :=
        Finset.mem_union.mpr (Or.inr hx)
      rw [hval] at this
      simp only [Finset.mem_union, Finset.mem_sdiff] at this
      have hxnot : x ∉ pileCard A 0 :=
        Finset.disjoint_right.mp (pileCard_disjoint A ne01) (mapPick_subset A 1 z1.2 hx)
      rcases this with ⟨hxX, -⟩ | hx2
      · exact absurd hxX hxnot
      · exact hx2
    · intro hx
      have this : x ∈ (pileCard A 0 \ mapPick A 0 z2.1) ∪ mapPick A 1 z2.2 :=
        Finset.mem_union.mpr (Or.inr hx)
      rw [← hval] at this
      simp only [Finset.mem_union, Finset.mem_sdiff] at this
      have hxnot : x ∉ pileCard A 0 :=
        Finset.disjoint_right.mp (pileCard_disjoint A ne01) (mapPick_subset A 1 z2.2 hx)
      rcases this with ⟨hxX, -⟩ | hx1
      · exact absurd hxX hxnot
      · exact hx1
  have hEq : pileCard A 0 \ mapPick A 0 z1.1 = pileCard A 0 \ mapPick A 0 z2.1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxX, hxU₁⟩ := Finset.mem_sdiff.mp hx
      have this : x ∈ (pileCard A 0 \ mapPick A 0 z1.1) ∪ mapPick A 1 z1.2 :=
        Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxX, hxU₁⟩))
      rw [hval] at this
      simp only [Finset.mem_union, Finset.mem_sdiff] at this
      rcases this with ⟨_, hxU₂⟩ | hx2
      · exact Finset.mem_sdiff.mpr ⟨hxX, hxU₂⟩
      · have hxY : x ∈ pileCard A 1 := mapPick_subset A 1 z2.2 hx2
        exact absurd hxX (Finset.disjoint_right.mp (pileCard_disjoint A ne01) hxY)
    · intro hx
      obtain ⟨hxX, hxU₂⟩ := Finset.mem_sdiff.mp hx
      have this : x ∈ (pileCard A 0 \ mapPick A 0 z2.1) ∪ mapPick A 1 z2.2 :=
        Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxX, hxU₂⟩))
      rw [← hval] at this
      simp only [Finset.mem_union, Finset.mem_sdiff] at this
      rcases this with ⟨_, hxU₁⟩ | hx1
      · exact Finset.mem_sdiff.mpr ⟨hxX, hxU₁⟩
      · have hxY : x ∈ pileCard A 1 := mapPick_subset A 1 z1.2 hx1
        exact absurd hxX (Finset.disjoint_right.mp (pileCard_disjoint A ne01) hxY)
  have hU1e2 : mapPick A 0 z1.1 = mapPick A 0 z2.1 := by
    have h' : pileCard A 0 \ (pileCard A 0 \ mapPick A 0 z1.1)
        = pileCard A 0 \ (pileCard A 0 \ mapPick A 0 z2.1) := by rw [hEq]
    rw [sdiff_out _ _ (mapPick_subset A 0 z1.1),
      sdiff_out _ _ (mapPick_subset A 0 z2.1)] at h'
    exact h'
  exact Prod.ext (mapPick_injective A 0 k hU1e2) (mapPick_injective A 1 k hVeq)

end Reachability

section FixedPairLift

/-- The admissible record attached to an exchange size `k` in the 99/50/50
Commander split: the bridge's literal `N m r`, with the pile capacities read
off `mixedPileBlock`.  Marked `@[reducible]` so the `N`/`m`/`k` projections
iota-reduce to the literals `99`/`50`/`k` even at `implicit` transparency —
otherwise `subsetExchangeMembershipKernel (admK …) (memFun A)` has a
dependent carrier `Membership (admK …).N (admK …).m` that is stuck there. -/
@[reducible]
def admK (k : Nat) (hk0 : 0 < k) (hki : k ≤ (mixedPileBlock 0).card)
    (hkj : k ≤ (mixedPileBlock 1).card) : ExchangeAdmissible where
  N := 99
  m := 50
  r := 50
  k := k
  h0m := by norm_num
  hmn := by norm_num
  hrN := by norm_num
  hk0 := hk0
  hkm := by
    have h := hki
    rw [mixedPileBlock_card0] at h
    omega
  hknm := by
    have h := hkj
    rw [mixedPileBlock_card1] at h
    omega

/-- `admK` at a chain step's own size is exactly that step's admissible
certificate. -/
theorem admK_eq_admissible (s : ChainStep 99 50 50) :
    admK s.k s.hk0 (by rw [mixedPileBlock_card0]; exact s.hkm)
      (by rw [mixedPileBlock_card1]; exact s.hknm)
      = s.admissible spec50 := rfl

/-- The allocation-level fixed-pair kernel pushed through the left-pile
observation is exactly the subset-exchange membership kernel at the matching
admissible certificate. -/
theorem fixedPairKernel_map_memFun
    (A : Allocation 99 2 (fun i => (mixedPileBlock i).card))
    (k : Nat) (hk0 : 0 < k) (hki : k ≤ (mixedPileBlock 0).card)
    (hkj : k ≤ (mixedPileBlock 1).card) :
    (fixedPairKernel A 0 1 k ne01 hki hkj).map memFun
      = subsetExchangeMembershipKernel (admK k hk0 hki hkj) (memFun A) := by
  classical
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro T
  show Dist.mass ((fixedPairKernel A 0 1 k ne01 hki hkj).map memFun) T
    = Dist.mass (subsetExchangeMembershipKernel (admK k hk0 hki hkj) (memFun A)) T
  haveI : Nonempty (Pick (mixedPileBlock 0).card k × Pick (mixedPileBlock 1).card k) :=
    fixedPair_nonempty A 0 1 k ne01 hki hkj
  have hLHS : Dist.mass ((fixedPairKernel A 0 1 k ne01 hki hkj).map memFun) T
      = if ∃ z, memFun (fixedPairAlloc A 0 1 k ne01 z) = T
          then (Fintype.card (Pick (mixedPileBlock 0).card k
            × Pick (mixedPileBlock 1).card k) : Rat)⁻¹
          else 0 := by
    have hmap : (fixedPairKernel A 0 1 k ne01 hki hkj).map memFun
        = (GSR.uniformDist (Pick (mixedPileBlock 0).card k
            × Pick (mixedPileBlock 1).card k)).map
          (fun z => memFun (fixedPairAlloc A 0 1 k ne01 z)) := by
      unfold fixedPairKernel
      rw [Convexity.StdSimplex.map_map]
    rw [hmap]
    exact GSR.map_injective_uniform_mass _ (memFun_fpa_injective A k) T
  rw [hLHS, subsetExchangeMembershipKernel_mass_ite]
  have hcond : (∃ z, memFun (fixedPairAlloc A 0 1 k ne01 z) = T)
      ↔ (memFun A ∈ ReachSet (admK k hk0 hki hkj).N (admK k hk0 hki hkj).m
          (admK k hk0 hki hkj).k (Nat.le_of_lt (admK k hk0 hki hkj).hmn)
          (admK k hk0 hki hkj).hkm (admK k hk0 hki hkj).hknm T) := by
    rw [memFun_fpa_range_iff A k]
    simp only [ReachSet, memFun, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have hcardNat : Fintype.card (Pick (mixedPileBlock 0).card k
      × Pick (mixedPileBlock 1).card k)
      = Nat.choose 50 k * Nat.choose 49 k := by
    rw [Fintype.card_prod, Pick.card, Pick.card, mixedPileBlock_card0,
      mixedPileBlock_card1]
  have hcard : (Fintype.card (Pick (mixedPileBlock 0).card k
      × Pick (mixedPileBlock 1).card k) : Rat)
      = (BernoulliLaplaceGeneral.transitionDenominator (admK k hk0 hki hkj).N
          (admK k hk0 hki hkj).m (admK k hk0 hki hkj).k : Rat) := by
    rw [hcardNat]
    rfl
  simp only [hcond, hcard]

end FixedPairLift

section PrefixChain

/-- The subset-exchange membership kernel of one typed exchange step, stated at
the bridge's **fixed** membership space `Membership 99 50` (the step's
admissible certificate has `N = 99`, `m = 50` by iota).  Fixing the carrier
type keeps the step list uniform for `compList`. -/
noncomputable def stepSubEx (s : ChainStep 99 50 50) :
    FiniteKernel (Membership 99 50) (Membership 99 50) :=
  subsetExchangeMembershipKernel (s.admissible spec50)

/-- The kernel-level square for one fixed-pair exchange pushed through the
left-pile observation, at the bridge's literal admissible certificate. -/
theorem comp_fixedPair_det_memFun (k : Nat) (hk0 : 0 < k)
    (hki : k ≤ (mixedPileBlock 0).card) (hkj : k ≤ (mixedPileBlock 1).card) :
    FiniteKernel.comp (fun A => fixedPairKernel A 0 1 k ne01 hki hkj)
        (FiniteKernel.deterministic memFun)
      = FiniteKernel.comp (FiniteKernel.deterministic memFun)
        (fun A => subsetExchangeMembershipKernel (admK k hk0 hki hkj) A) := by
  funext A
  have h1 : FiniteKernel.apply (fixedPairKernel A 0 1 k ne01 hki hkj)
      (FiniteKernel.deterministic memFun)
      = (fixedPairKernel A 0 1 k ne01 hki hkj).map memFun :=
    GSR.apply_deterministic _ _
  have h2 : FiniteKernel.apply (FiniteKernel.deterministic memFun A)
      (fun A => subsetExchangeMembershipKernel (admK k hk0 hki hkj) A)
      = subsetExchangeMembershipKernel (admK k hk0 hki hkj) (memFun A) := by
    show FiniteKernel.apply (Dist.pointMass (memFun A))
        (fun A => subsetExchangeMembershipKernel (admK k hk0 hki hkj) A)
      = subsetExchangeMembershipKernel (admK k hk0 hki hkj) (memFun A)
    rw [FiniteKernel.apply_pointMass]
  show FiniteKernel.apply (fixedPairKernel A 0 1 k ne01 hki hkj)
      (FiniteKernel.deterministic memFun)
    = FiniteKernel.apply (FiniteKernel.deterministic memFun A)
      (fun A => subsetExchangeMembershipKernel (admK k hk0 hki hkj) A)
  rw [h1, fixedPairKernel_map_memFun A k hk0 hki hkj, h2]

/-- The kernel-level square for one physical exchange step: the deck-level
physical subset exchange followed by the deterministic membership observation
equals the deterministic observation followed by the subset-exchange
membership kernel at that step's admissible certificate. -/
theorem physical_step_membership_square (s : ChainStep 99 50 50) :
    FiniteKernel.comp (physStep s)
        (FiniteKernel.deterministic (membership 99 50 hm50))
      = FiniteKernel.comp (FiniteKernel.deterministic (membership 99 50 hm50))
        (stepSubEx s) := by
  have hP1 : s.k ≤ (mixedPileBlock 0).card := by
    rw [mixedPileBlock_card0]
    exact s.hkm
  have hP2 : s.k ≤ (mixedPileBlock 1).card := by
    rw [mixedPileBlock_card1]
    exact s.hknm
  have hstep : physStep s
      = physicalFixedPairKernel mixedPileBlock mixedPileBlock_isPartition
        0 1 s.k ne01 hP1 hP2 := rfl
  have hmem : membership 99 50 hm50
      = fun d => memFun (obsAlloc mixedPileBlock mixedPileBlock_isPartition d) :=
    membership_eq_memFun_obsAlloc
  calc FiniteKernel.comp (physStep s)
        (FiniteKernel.deterministic (membership 99 50 hm50))
      = FiniteKernel.comp
          (physicalFixedPairKernel mixedPileBlock mixedPileBlock_isPartition
            0 1 s.k ne01 hP1 hP2)
          (FiniteKernel.deterministic
            (fun d => memFun (obsAlloc mixedPileBlock mixedPileBlock_isPartition d))) := by
        rw [hstep, hmem]
    _ = FiniteKernel.comp
          (physicalFixedPairKernel mixedPileBlock mixedPileBlock_isPartition
            0 1 s.k ne01 hP1 hP2)
          (FiniteKernel.comp
            (FiniteKernel.deterministic (obsAlloc mixedPileBlock mixedPileBlock_isPartition))
            (FiniteKernel.deterministic memFun)) := by
        rw [det_comp_det]
    _ = FiniteKernel.comp
          (FiniteKernel.comp
            (physicalFixedPairKernel mixedPileBlock mixedPileBlock_isPartition
              0 1 s.k ne01 hP1 hP2)
            (FiniteKernel.deterministic (obsAlloc mixedPileBlock mixedPileBlock_isPartition)))
          (FiniteKernel.deterministic memFun) := by
        rw [← FiniteKernel.comp_assoc]
    _ = FiniteKernel.comp
          (FiniteKernel.comp
            (FiniteKernel.deterministic (obsAlloc mixedPileBlock mixedPileBlock_isPartition))
            (fun A => fixedPairKernel A 0 1 s.k ne01 hP1 hP2))
          (FiniteKernel.deterministic memFun) := by
        rw [physicalFixedPairKernel_obsAlloc_square mixedPileBlock
          mixedPileBlock_isPartition 0 1 s.k ne01 hP1 hP2]
    _ = FiniteKernel.comp
          (FiniteKernel.deterministic (obsAlloc mixedPileBlock mixedPileBlock_isPartition))
          (FiniteKernel.comp
            (fun A => fixedPairKernel A 0 1 s.k ne01 hP1 hP2)
            (FiniteKernel.deterministic memFun)) := by
        rw [FiniteKernel.comp_assoc]
    _ = FiniteKernel.comp
          (FiniteKernel.deterministic (obsAlloc mixedPileBlock mixedPileBlock_isPartition))
          (FiniteKernel.comp
            (FiniteKernel.deterministic memFun)
            (fun A => subsetExchangeMembershipKernel (admK s.k s.hk0 hP1 hP2) A)) := by
        rw [comp_fixedPair_det_memFun s.k s.hk0 hP1 hP2]
    _ = FiniteKernel.comp (FiniteKernel.deterministic (membership 99 50 hm50))
        (stepSubEx s) := by
        rw [← FiniteKernel.comp_assoc, ← det_comp_det, ← hmem]
        rfl

/-- The prefix square for a whole typed exchange list: the physical subset
exchanges commute with the deterministic membership observation, becoming the
subset-exchange membership exchanges. -/
theorem compList_square {l : List (ChainStep 99 50 50)} :
    FiniteKernel.comp (compList (l.map physStep))
        (FiniteKernel.deterministic (membership 99 50 hm50))
      = FiniteKernel.comp (FiniteKernel.deterministic (membership 99 50 hm50))
        (compList (l.map stepSubEx)) := by
  induction l with
  | nil =>
    show FiniteKernel.comp FiniteKernel.identity
        (FiniteKernel.deterministic (membership 99 50 hm50))
      = FiniteKernel.comp (FiniteKernel.deterministic (membership 99 50 hm50))
        FiniteKernel.identity
    rw [FiniteKernel.comp_id_left, FiniteKernel.comp_id_right]
  | cons s rest ih =>
    simp only [List.map_cons, compList_cons]
    rw [FiniteKernel.comp_assoc, ih, ← FiniteKernel.comp_assoc,
      physical_step_membership_square s, FiniteKernel.comp_assoc]

/-- The count-fiber lift intertwines the subset-exchange list with the
macroscopic Bernoulli–Laplace chain kernel: transporting the exchange list
through `u50` gives the chain kernel transported through `u50`. -/
theorem ucfm_compList (steps : List (ChainStep 99 50 50)) :
    FiniteKernel.comp u50
        (compList (steps.map stepSubEx))
      = FiniteKernel.comp (ChainSpec.kernel spec50 steps) u50 := by
  induction steps with
  | nil =>
    show FiniteKernel.comp u50 FiniteKernel.identity
      = FiniteKernel.comp FiniteKernel.identity u50
    rw [FiniteKernel.comp_id_right, FiniteKernel.comp_id_left]
  | cons s rest ih =>
    -- Intertwining at the *fixed* carrier `BLState 99 50 50`: `g4MacroIntertwining`
    -- at `s.admissible spec50` is definitionally this (its `blExchangeKernel`
    -- equals `ChainSpec.stepKernel spec50 s`, and `u50 = ucfm (s.admissible …)`).
    have hstep : FiniteKernel.comp u50 (stepSubEx s)
      = FiniteKernel.comp (ChainSpec.stepKernel spec50 s) u50 :=
      g4MacroIntertwining (s.admissible spec50)
    simp only [List.map_cons, compList_cons, ChainSpec.kernel_cons]
    rw [← FiniteKernel.comp_assoc, hstep, FiniteKernel.comp_assoc, ih,
      ← FiniteKernel.comp_assoc]

end PrefixChain

section FrameBridge

/-- The Commander membership observation and the two-pile `Membership 99 50`
observation are the same map: both read the 50 card identities sitting in the
original left positions. -/
theorem CMK_membership_eq (d : Deck 99) :
    CommanderMembershipKernels.membership d = membership 99 50 hm50 d := by
  apply Subtype.ext
  show CommanderPermutation.leftCards d = leftCards 99 50 hm50 d
  show (Finset.univ : Finset (Fin 50)).image
      (fun i => d (CommanderPermutation.leftPosition i))
    = (leftPositions 99 50 hm50).image (fun p => d p)
  have heq : ∀ i : Fin 50, (Fin.castLE hm50 i : Fin 99)
      = CommanderPermutation.leftPosition i := fun i => Fin.ext rfl
  rw [leftPositions, Finset.image_image]
  apply Finset.image_congr
  intro i _
  show d (CommanderPermutation.leftPosition i) = d (Fin.castLE hm50 i)
  rw [← heq i]

/-- The two membership observations are the same function. -/
theorem CMK_membership_eq_fun :
    CommanderMembershipKernels.membership = fun d => membership 99 50 hm50 d :=
  funext CMK_membership_eq

/-- The fiber sets of the two membership observations coincide. -/
theorem fiberSet_CMK_eq (x : Membership 99 50) :
    FiberDisintegration.fiberSet CommanderMembershipKernels.membership x
      = FiberDisintegration.fiberSet (membership 99 50 hm50) x := by
  rw [FiberDisintegration.fiberSet]
  apply Finset.filter_congr
  intro b _
  show CommanderMembershipKernels.membership b = x
    ↔ membership 99 50 hm50 b = x
  constructor
  · intro h
    rw [← CMK_membership_eq b]
    exact h
  · intro h
    rw [CMK_membership_eq b]
    exact h

/-- The Commander perfect-local resample kernel and the two-pile `localLift`
are the same kernel. -/
theorem CMK_localLift_eq :
    CommanderMembershipKernels.localLift = localLift 99 50 hm50 := by
  classical
  funext x
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro d
  show Dist.mass (CommanderMembershipKernels.localLift x) d
    = Dist.mass (localLift 99 50 hm50 x) d
  rw [CommanderMembershipKernels.localLift_mass]
  show (if CommanderMembershipKernels.membership d = x
        then ((FiberDisintegration.fiberSet
          CommanderMembershipKernels.membership x).card : Rat)⁻¹
        else 0)
      = Dist.mass (FiberDisintegration.fiberLaw (membership 99 50 hm50)
          (membership_surjective 99 50 hm50) x) d
  rw [FiberDisintegration.fiberLaw_mass, CMK_membership_eq d, fiberSet_CMK_eq x]

end FrameBridge

section PrefixBridge

/-- Double map composition for lists. -/
theorem map_map_comp {α β γ : Type*} (l : List α) (g : α → β) (f : β → γ) :
    (l.map g).map f = l.map (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]

/-- Pointwise congruence for list maps. -/
theorem map_congr_list {α β : Type*} {l : List α} {f g : α → β} :
    (∀ x ∈ l, f x = g x) → l.map f = l.map g := by
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    rw [List.map_cons, List.map_cons, h a (List.mem_cons.mpr (Or.inl rfl)),
      ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))]

/-- The typed step list recovers the candidate exchange sequence: mapping
`chainStepsOf` back through `ChainStep.k` is the identity. -/
theorem chainStepsOf_map_k (seq : List Nat)
    (hlegal : ∀ k ∈ seq, 0 < k ∧ k ≤ 50 ∧ k ≤ 99 - 50) :
    ((chainStepsOf seq hlegal : List (ChainStep 99 50 50)).map ChainStep.k) = seq := by
  have aux : ∀ (l : List Nat)
      (g : ∀ k, 0 < k ∧ k ≤ 50 ∧ k ≤ 99 - 50 → ChainStep 99 50 50)
      (hg : ∀ k h, ChainStep.k (g k h) = k)
      (H : ∀ k ∈ l, 0 < k ∧ k ≤ 50 ∧ k ≤ 99 - 50),
      (List.pmap g l H).map ChainStep.k = l := by
    intro l
    induction l with
    | nil => intro g hg H; rfl
    | cons a l ih =>
      intro g hg H
      have hrec := ih g hg (List.forall_mem_cons.1 H).2
      rw [List.pmap_cons, List.map_cons, hrec, hg]
  exact aux seq (fun k hk => { k := k, hk0 := hk.1, hkm := hk.2.1, hknm := hk.2.2 })
    (fun k h => rfl) hlegal

/-- The physical step list of the exchange prefix, mapped through
`CostedKernel.step`, equals the typed chain-step list mapped through `physStep`. -/
theorem exchangeList_step_map_eq (c : MixedCandidate) (hk : ∀ k ∈ c.seq, k ≤ 49)
    (hlegal : ∀ k ∈ c.seq, 0 < k ∧ k ≤ 50 ∧ k ≤ 99 - 50) :
    (mixedExchangeList c hk).map CostedKernel.step
      = (chainStepsOf c.seq hlegal).map physStep := by
  rw [show mixedExchangeList c hk
      = c.seq.attach.map
        (fun x => mixedPhysicalExchange x.val (hk x.val x.property)) from rfl,
    show (chainStepsOf c.seq hlegal : List (ChainStep 99 50 50))
      = List.pmap (fun k hk => { k := k, hk0 := hk.1, hkm := hk.2.1, hknm := hk.2.2 })
        c.seq hlegal from rfl,
    List.pmap_eq_map_attach, map_map_comp, map_map_comp]
  apply map_congr_list
  intro x _
  rfl

/-- The protocol kernel of the exchange prefix is the compendium of the typed
physical step kernels. -/
theorem kernelOfCosted_mixedExchangeList_eq (c : MixedCandidate)
    (hk : ∀ k ∈ c.seq, k ≤ 49)
    (hlegal : ∀ k ∈ c.seq, 0 < k ∧ k ≤ 50 ∧ k ≤ 99 - 50) :
    ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)
      = compList ((chainStepsOf c.seq hlegal).map physStep) := by
  show compList ((mixedExchangeList c hk).map CostedKernel.step)
      = compList ((chainStepsOf c.seq hlegal).map physStep)
  rw [exchangeList_step_map_eq c hk hlegal]

/-- The count fiber at the start macrostate `x = m` is a singleton, so the
uniform count-fiber lift maps the macrostate point mass to the point mass of
the actual initial membership. -/
theorem u50_x0 : u50 x0 = Dist.pointMass M0 := by
  classical
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro j
  show Dist.mass (u50 x0) j = Dist.mass (Dist.pointMass M0) j
  have hmass : Dist.mass (u50 x0) j
      = (if (countInPile pStar.N pStar.m pStar.r (Nat.le_of_lt pStar.hmn)
            pStar.hrN j).val = x0.val
          then (1 : Rat) / ↑(countFiberMemb pStar.N pStar.m pStar.r pStar.hrN x0).card
          else 0) :=
    uniformCountFiberMembership_mass pStar x0 j
  have hcard : (countFiberMemb pStar.N pStar.m pStar.r pStar.hrN x0).card = 1 := by
    rw [countFiberMemb_card pStar.N pStar.m pStar.r
      (Nat.le_of_lt pStar.hmn) pStar.hrN x0]
    show Nat.choose 50 50 * Nat.choose 49 0 = 1
    decide
  have hcond : ((countInPile pStar.N pStar.m pStar.r (Nat.le_of_lt pStar.hmn)
        pStar.hrN j).val = x0.val) ↔ j = M0 := by
    constructor
    · intro h
      have h' : (j.1 ∩ markedSet 99 50 hm50).card = 50 := h
      have hcardj : (j.1).card = 50 := j.2
      have hjs : j.1 ⊆ markedSet 99 50 hm50 := by
        have hI : j.1 ∩ markedSet 99 50 hm50 = j.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [hcardj, h'])
        rw [← hI]
        exact Finset.inter_subset_right
      have hms : markedSet 99 50 hm50 ⊆ j.1 := by
        have hI' : j.1 ∩ markedSet 99 50 hm50 = markedSet 99 50 hm50 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [h', markedSet_card 99 50 hm50])
        rw [← hI']
        exact Finset.inter_subset_left
      have h2 : j.1 = markedSet 99 50 hm50 := Finset.Subset.antisymm hjs hms
      apply Subtype.ext
      show j.1 = M0.val
      rw [h2, markedSet_eq_leftPositions]
      have hM0 : M0.val = leftPositions 99 50 hm50 := by
        show leftCards 99 50 hm50 d0 = leftPositions 99 50 hm50
        exact leftCards_one
      rw [hM0]
    · intro h
      have h' : (j.1 ∩ markedSet 99 50 hm50).card = 50 := by
        rw [h, show M0 = membership 99 50 hm50 d0 from rfl]
        show (leftCards 99 50 hm50 d0 ∩ markedSet 99 50 hm50).card = 50
        rw [leftCards_one, markedSet_eq_leftPositions, Finset.inter_self,
          leftPositions_card 99 50 hm50]
      exact h'
  simp only [hmass, hcond, hcard, Nat.cast_one, div_one, Dist.mass_pointMass]

/-- The exchange prefix commutes with the membership observation: pushing the
physical prefix law through `membership` equals running the macroscopic
Bernoulli–Laplace chain from the start macrostate and lifting through `u50`. -/
theorem prefix_map_membership (c : MixedCandidate) (hk : ∀ k ∈ c.seq, k ≤ 49)
    (hlegal : ∀ k ∈ c.seq, 0 < k ∧ k ≤ 50 ∧ k ≤ 99 - 50) :
    (FiniteKernel.apply (Dist.pointMass d0)
        (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk))).map
        (membership 99 50 hm50)
      = FiniteKernel.apply
        (ChainSpec.law spec50 (chainStepsOf c.seq hlegal) (Dist.pointMass x0)) u50 := by
  have hL : (FiniteKernel.apply (Dist.pointMass d0)
        (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk))).map
        (membership 99 50 hm50)
      = FiniteKernel.apply (Dist.pointMass M0)
        (compList ((chainStepsOf c.seq hlegal).map stepSubEx)) := by
    rw [apply_pointMass_map_det, kernelOfCosted_mixedExchangeList_eq c hk hlegal,
      compList_square]
    have hdet : FiniteKernel.deterministic (membership 99 50 hm50) d0
        = Dist.pointMass M0 := rfl
    show FiniteKernel.apply
        (FiniteKernel.deterministic (membership 99 50 hm50) d0)
        (compList ((chainStepsOf c.seq hlegal).map stepSubEx))
      = FiniteKernel.apply (Dist.pointMass M0)
        (compList ((chainStepsOf c.seq hlegal).map stepSubEx))
    rw [hdet]
  have hR : FiniteKernel.apply
      (ChainSpec.law spec50 (chainStepsOf c.seq hlegal) (Dist.pointMass x0)) u50
      = FiniteKernel.apply (Dist.pointMass M0)
        (compList ((chainStepsOf c.seq hlegal).map stepSubEx)) := by
    show FiniteKernel.apply
        (FiniteKernel.apply (Dist.pointMass x0)
          (ChainSpec.kernel spec50 (chainStepsOf c.seq hlegal)))
        u50
      = FiniteKernel.apply (Dist.pointMass M0)
        (compList ((chainStepsOf c.seq hlegal).map stepSubEx))
    rw [FiniteKernel.apply_comp, ← ucfm_compList, ← FiniteKernel.apply_comp,
      FiniteKernel.apply_pointMass, u50_x0]
  rw [hL, hR]

end PrefixBridge

section Terminal

/-- The uniform deck law is the BL stationary law at the Commander certificate,
lifted through the count-fiber lift and the perfect-local resample. -/
theorem huni : GSR.uniformDist (Deck 99)
    = FiniteKernel.apply (BernoulliLaplaceGeneral.blStationaryDist pStar)
      (FiniteKernel.comp u50 (localLift 99 50 hm50)) :=
  (apply_blStationary_ucfm_locallift_eq_uniformDeck pStar).symm

/-- The two-step lift recovers the macro observation: composing `u50` and
`localLift` and then reading the marked count is the identity on macrostates. -/
theorem hrec50 : FiniteKernel.comp
    (FiniteKernel.comp u50 (localLift 99 50 hm50))
    (FiniteKernel.deterministic (project pStar)) = FiniteKernel.identity :=
  hrecover pStar

/-- The prefix-plus-terminal-riffle law equals the macroscopic chain law
lifted through the count-fiber lift and the perfect-local resample. -/
theorem hbridge (c : MixedCandidate) (hk : ∀ k ∈ c.seq, k ≤ 49)
    (hlegal : ∀ k ∈ c.seq, 0 < k ∧ k ≤ 50 ∧ k ≤ 99 - 50) :
    FiniteKernel.apply
        (FiniteKernel.apply (Dist.pointMass d0)
          (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)))
        (FiniteDeck.permutationActionKernel Gate6Crux.rho99Ideal)
      = FiniteKernel.apply
        (ChainSpec.law spec50 (chainStepsOf c.seq hlegal) (Dist.pointMass x0))
        (FiniteKernel.comp u50 (localLift 99 50 hm50)) := by
  rw [riffleApply]
  have hmap : (FiniteKernel.apply (Dist.pointMass d0)
        (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk))).map
        CommanderMembershipKernels.membership
      = (FiniteKernel.apply (Dist.pointMass d0)
        (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk))).map
        (membership 99 50 hm50) := by
    rw [CMK_membership_eq_fun]
  rw [hmap, CMK_localLift_eq, prefix_map_membership c hk hlegal,
    FiniteKernel.apply_comp]

/-- The prefix-plus-terminal-riffle law is within `reducedChainTV` of uniform:
the terminal riffle leg is an exact TV isometry of the lift, so only the
macroscopic chain distance survives. -/
theorem riffleTV_le_reducedChainTV (c : MixedCandidate)
    (hk : ∀ k ∈ c.seq, k ≤ 49)
    (hlegal : ∀ k ∈ c.seq, 0 < k ∧ k ≤ 50 ∧ k ≤ 99 - 50) :
    Dist.tv
      (FiniteKernel.apply
        (FiniteKernel.apply (Dist.pointMass d0)
          (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)))
        (FiniteDeck.permutationActionKernel Gate6Crux.rho99Ideal))
      (GSR.uniformDist (Deck 99))
      ≤ reducedChainTV 99 50 50 c.seq := by
  rw [hbridge c hk hlegal, huni]
  have hiso : Dist.tv
      (FiniteKernel.apply
        (ChainSpec.law spec50 (chainStepsOf c.seq hlegal) (Dist.pointMass x0))
        (FiniteKernel.comp u50 (localLift 99 50 hm50)))
      (FiniteKernel.apply
        (BernoulliLaplaceGeneral.blStationaryDist pStar)
        (FiniteKernel.comp u50 (localLift 99 50 hm50)))
      = Dist.tv
        (ChainSpec.law spec50 (chainStepsOf c.seq hlegal) (Dist.pointMass x0))
        (BernoulliLaplaceGeneral.blStationaryDist pStar) :=
    FiberDisintegration.tv_lift_isometry
      (FiniteKernel.comp u50 (localLift 99 50 hm50)) (project pStar) hrec50 _ _
  rw [hiso]
  have hred : reducedChainTV 99 50 50
      ((chainStepsOf c.seq hlegal : List (ChainStep 99 50 50)).map ChainStep.k)
      = reducedChainTV 99 50 50 c.seq :=
    congrArg (reducedChainTV 99 50 50) (chainStepsOf_map_k c.seq hlegal)
  rw [← hred, reducedChainTV_eq_half_abs_sum spec50
    (chainStepsOf c.seq hlegal) hm50mem]
  exact le_of_eq rfl

end Terminal

section Soundness

/-- Every exchange size in a list produced by `permutationsOfLength` lies in
the declared size list. -/
theorem elements_of_mem_permutationsOfLength {sizes : List Nat} :
    ∀ {len : Nat} {seq : List Nat}, seq ∈ permutationsOfLength sizes len →
      ∀ x ∈ seq, x ∈ sizes := by
  intro len
  induction len with
  | zero =>
    intro seq h
    simp [permutationsOfLength] at h
    subst h
    simp
  | succ len ih =>
    intro seq h
    simp only [permutationsOfLength] at h
    rw [List.mem_flatMap] at h
    obtain ⟨xs, hxs, hseq⟩ := h
    rw [List.mem_map] at hseq
    obtain ⟨s, hs, heq⟩ := hseq
    intro x hx
    rw [← heq] at hx
    have hx2 : x ∈ s :: xs := hx
    rcases List.mem_cons.mp hx2 with rfl | hx'
    · exact hs
    · exact ih hxs x hx'

/-- Every exchange size in a list produced by `exchangeSeqs` lies in the
declared size list. -/
theorem elements_of_mem_exchangeSeqs {maxLen : Nat} {sizes seq : List Nat}
    (h : seq ∈ exchangeSeqs maxLen sizes) : ∀ x ∈ seq, x ∈ sizes := by
  rw [exchangeSeqs, List.mem_flatMap] at h
  obtain ⟨len, _, hseq⟩ := h
  exact elements_of_mem_permutationsOfLength hseq

/-- The exchange sequence of a candidate in the mixed domain lies in the
declared size list. -/
theorem seq_of_mem_mixedDomain {maxLen : Nat} {sizes : List Nat}
    {rLo rHi sLo sHi : Nat} {c : MixedCandidate}
    (h : c ∈ mixedDomain maxLen sizes rLo rHi sLo sHi) :
    ∀ x ∈ c.seq, x ∈ sizes := by
  rw [mixedDomain, List.mem_flatMap] at h
  obtain ⟨seq, hseq, hc⟩ := h
  rw [List.mem_flatMap] at hc
  obtain ⟨i, _, hc'⟩ := hc
  rw [List.mem_map] at hc'
  obtain ⟨j, _, heq⟩ := hc'
  have hbet : { seq := seq, r := rLo + i, s := sLo + j } = c := heq
  have hcseq : c.seq = seq := by
    rw [← hbet]
  rw [hcseq]
  exact elements_of_mem_exchangeSeqs hseq

/-- **The certified mixed protocol is sound.**  The full physical protocol —
the exchange prefix followed by `c.r` left and `c.s` right riffles — drives
the identity deck to within `mixedCertifiedBudget c` of uniform, in exact
total variation. -/
theorem mixedPhysicalList_sound (c : MixedCandidate)
    (hk : ∀ k ∈ c.seq, k ≤ 49)
    (hlegal : ∀ k ∈ c.seq, 0 < k ∧ k ≤ 50 ∧ k ≤ 99 - 50) :
    Dist.tv
      (FiniteKernel.apply (Dist.pointMass d0)
        (ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk)))
      (GSR.uniformDist (Deck 99))
      ≤ mixedCertifiedBudget c := by
  have h1 : Dist.tv
      (FiniteKernel.apply (Dist.pointMass d0)
        (ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk)))
      (GSR.uniformDist (Deck 99))
      = Dist.tv
        (FiniteKernel.apply
          (FiniteKernel.apply (Dist.pointMass d0)
            (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)))
          (ProtocolCertificate.kernelOfCosted
            (List.replicate c.r mixedPhysicalLeftRiffle ++
              List.replicate c.s mixedPhysicalRightRiffle)))
        (GSR.uniformDist (Deck 99)) := by
    rw [mixedPhysicalList_kernel_split c hk, ← FiniteKernel.apply_comp]
  have hrow : Dist.tv
      (FiniteKernel.apply
        (FiniteKernel.apply (Dist.pointMass d0)
          (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)))
        (ProtocolCertificate.kernelOfCosted
          (List.replicate c.r mixedPhysicalLeftRiffle ++
            List.replicate c.s mixedPhysicalRightRiffle)))
      (FiniteKernel.apply
        (FiniteKernel.apply (Dist.pointMass d0)
          (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)))
        (FiniteDeck.permutationActionKernel Gate6Crux.rho99Ideal))
      ≤ (productTVNum 50 49 (2 ^ c.r) (2 ^ c.s) : Rat)
        / productTVDen 50 49 (2 ^ c.r) (2 ^ c.s) :=
    apply_tv_of_row_bound
      (ProtocolCertificate.kernelOfCosted
        (List.replicate c.r mixedPhysicalLeftRiffle ++
          List.replicate c.s mixedPhysicalRightRiffle))
      (FiniteDeck.permutationActionKernel Gate6Crux.rho99Ideal)
      (FiniteKernel.apply (Dist.pointMass d0)
        (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)))
      _ (fun x => mixedTerminal_rowTV_le c x)
  have hriffle : Dist.tv
      (FiniteKernel.apply
        (FiniteKernel.apply (Dist.pointMass d0)
          (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)))
        (FiniteDeck.permutationActionKernel Gate6Crux.rho99Ideal))
      (GSR.uniformDist (Deck 99))
      ≤ reducedChainTV 99 50 50 c.seq :=
    riffleTV_le_reducedChainTV c hk hlegal
  have hstep2 : Dist.tv
      (FiniteKernel.apply (Dist.pointMass d0)
        (ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk)))
      (GSR.uniformDist (Deck 99))
      ≤ Dist.tv
          (FiniteKernel.apply
            (FiniteKernel.apply (Dist.pointMass d0)
              (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)))
            (ProtocolCertificate.kernelOfCosted
              (List.replicate c.r mixedPhysicalLeftRiffle ++
                List.replicate c.s mixedPhysicalRightRiffle)))
          (FiniteKernel.apply
            (FiniteKernel.apply (Dist.pointMass d0)
              (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)))
            (FiniteDeck.permutationActionKernel Gate6Crux.rho99Ideal))
        + Dist.tv
          (FiniteKernel.apply
            (FiniteKernel.apply (Dist.pointMass d0)
              (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)))
            (FiniteDeck.permutationActionKernel Gate6Crux.rho99Ideal))
          (GSR.uniformDist (Deck 99)) := by
    rw [h1]
    exact Dist.tv_triangle _ _ _
  have hstep3 : Dist.tv
      (FiniteKernel.apply
        (FiniteKernel.apply (Dist.pointMass d0)
          (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)))
        (ProtocolCertificate.kernelOfCosted
          (List.replicate c.r mixedPhysicalLeftRiffle ++
            List.replicate c.s mixedPhysicalRightRiffle)))
      (FiniteKernel.apply
        (FiniteKernel.apply (Dist.pointMass d0)
          (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)))
        (FiniteDeck.permutationActionKernel Gate6Crux.rho99Ideal))
      + Dist.tv
        (FiniteKernel.apply
          (FiniteKernel.apply (Dist.pointMass d0)
            (ProtocolCertificate.kernelOfCosted (mixedExchangeList c hk)))
          (FiniteDeck.permutationActionKernel Gate6Crux.rho99Ideal))
        (GSR.uniformDist (Deck 99))
      ≤ (productTVNum 50 49 (2 ^ c.r) (2 ^ c.s) : Rat)
          / productTVDen 50 49 (2 ^ c.r) (2 ^ c.s)
        + reducedChainTV 99 50 50 c.seq :=
    add_le_add hrow hriffle
  have hstep4 : (productTVNum 50 49 (2 ^ c.r) (2 ^ c.s) : Rat)
        / productTVDen 50 49 (2 ^ c.r) (2 ^ c.s)
        + reducedChainTV 99 50 50 c.seq ≤ mixedCertifiedBudget c := by
    rw [mixedCertifiedBudget, add_comm]
  exact le_trans hstep2 (le_trans hstep3 hstep4)

/-- **Feasible candidates certify below `1/1000`.**  Any candidate in the
mixed optimization domain with certified budget under `1/1000` has actual
total variation under `1/1000` on its full physical protocol list. -/
theorem mixedPhysicalList_tv_lt_of_feasible (c : MixedCandidate)
    (hk : ∀ k ∈ c.seq, k ≤ 49) (hfeas : mixedFeasibleProd c) :
    Dist.tv
      (FiniteKernel.apply (Dist.pointMass d0)
        (ProtocolCertificate.kernelOfCosted (mixedPhysicalList c hk)))
      (GSR.uniformDist (Deck 99)) < 1 / 1000 := by
  obtain ⟨hdom, hbud⟩ := hfeas
  have hlegal : ∀ k ∈ c.seq, 0 < k ∧ k ≤ 50 ∧ k ≤ 99 - 50 := by
    intro k hkm
    have hsizes : k ∈ ([24, 25, 26] : List Nat) :=
      seq_of_mem_mixedDomain hdom k hkm
    simp at hsizes
    omega
  exact lt_of_le_of_lt (mixedPhysicalList_sound c hk hlegal) hbud

end Soundness

end FiniteDeck
end Shufflemath