module

public import Shufflemath.FiniteDeck.FixedPairExchange
public import Shufflemath.FiniteDeck.AllocationProjection

-- Only what the results use; the full file is `Earlier/FiniteDeck/PhysicalFixedPair.lean`.

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

open Classical

variable {N p : Nat}

/-!
# Physical fixed-pair kernel (guide §3.1/§3.2)

The faithful position-level counterpart of the allocation-side fixed-pair
exchange kernel (`FixedPairExchange.fixedPairKernel`): the noise consists of
`k`-subsets of the *position* blocks `P i` and `P j` of a positional partition
`P`, and the kernel acts on the current deck by the position involution that
swaps the two picked sets.  The observation map `obsAlloc P hP` then lands the
physical kernel on the allocation-side fixed-pair kernel — the commuting
square of guide §3.2, by transport of the uniform law along the
image-by-deck bijection between position picks and fiber card picks.

No `decide`/`native_decide` anywhere; the matching between the two picked
sets is chosen (`Fintype.equivOfCardEq`), exactly like `pileEquivOf`.
-/

/-- The position-pick type: `k`-subsets of the position block `P i`. -/
def physicalPick (P : Fin p → Finset (Fin N)) (i : Fin p) (k : Nat) : Type :=
  {U : Finset (Fin N) // U ∈ (P i).powersetCard k}

/-- The (arbitrary) matching between the two picked position blocks, as an
    equivalence of their underlying subtypes.  This is the faithful position-level
    analogue of the card-side `pileEquivOf` — it encodes the pairing `x ↦ s x`
    chosen by the kernel. -/
noncomputable def matchingEquiv (P : Fin p → Finset (Fin N)) (i j : Fin p) (k : Nat)
    (z : physicalPick P i k × physicalPick P j k) : ↥z.1.1 ≃ ↥z.2.1 := by
  have hcard : Fintype.card ↥z.1.1 = Fintype.card ↥z.2.1 := by
    simp [Fintype.card_coe, (Finset.mem_powersetCard.mp z.1.2).2,
      (Finset.mem_powersetCard.mp z.2.2).2]
  exact Fintype.equivOfCardEq hcard

/-- The raw position involution for a noise pick `z`: swap the two picked sets
    through the matching `matchingEquiv`. -/
noncomputable def physicalSwapMap (P : Fin p → Finset (Fin N)) (i j : Fin p) (k : Nat)
    (z : physicalPick P i k × physicalPick P j k) (x : Fin N) : Fin N :=
  if hx : x ∈ z.1.1 then ((matchingEquiv P i j k z) ⟨x, hx⟩).val
  else if hy : x ∈ z.2.1 then ((matchingEquiv P i j k z).symm ⟨x, hy⟩).val
  else x

/-- The two picked position sets do not overlap (they live in distinct
    partition blocks, and `i ≠ j`). -/
theorem physicalPick_no_overlap (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (i j : Fin p) (hij : i ≠ j) (k : Nat)
    (z : physicalPick P i k × physicalPick P j k) :
    ∀ x, x ∈ z.1.1 → x ∈ z.2.1 → False := by
  intro x hx hy
  have hxP : x ∈ P i := (Finset.mem_powersetCard.mp z.1.2).1 hx
  have hyP : x ∈ P j := (Finset.mem_powersetCard.mp z.2.2).1 hy
  exact hij (hP.2 i j x hxP hyP)

/-- The raw position involution applied to a picked `i`-position. -/
theorem physicalSwapMap_eq_U (P : Fin p → Finset (Fin N)) (i j : Fin p) (k : Nat)
    (z : physicalPick P i k × physicalPick P j k) (x : Fin N) (hx : x ∈ z.1.1) :
    physicalSwapMap P i j k z x = ((matchingEquiv P i j k z) ⟨x, hx⟩).val := by
  simp [physicalSwapMap, hx]

/-- The raw position involution applied to a picked `j`-position (not in `U`). -/
theorem physicalSwapMap_eq_V (P : Fin p → Finset (Fin N)) (i j : Fin p) (k : Nat)
    (z : physicalPick P i k × physicalPick P j k) (x : Fin N)
    (hx : x ∉ z.1.1) (hy : x ∈ z.2.1) :
    physicalSwapMap P i j k z x = ((matchingEquiv P i j k z).symm ⟨x, hy⟩).val := by
  simp [physicalSwapMap, hx, hy]

/-- The raw position involution applied to an outside position. -/
theorem physicalSwapMap_eq_outside (P : Fin p → Finset (Fin N)) (i j : Fin p) (k : Nat)
    (z : physicalPick P i k × physicalPick P j k) (x : Fin N)
    (hx : x ∉ z.1.1) (hy : x ∉ z.2.1) :
    physicalSwapMap P i j k z x = x := by
  simp [physicalSwapMap, hx, hy]

/-- The raw position involution is an involution. -/
theorem physicalSwapMap_involutive (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : physicalPick P i k × physicalPick P j k) :
    Function.Involutive (physicalSwapMap P i j k z) := by
  classical
  intro x
  by_cases hx : x ∈ z.1.1
  · -- x ∈ U: s x = e⟨x,hx⟩ ∈ V, and ∉ U
    have h1 := physicalSwapMap_eq_U P i j k z x hx
    have hval_mem : ((matchingEquiv P i j k z) ⟨x, hx⟩).val ∈ z.2.1 :=
      (matchingEquiv P i j k z ⟨x, hx⟩).2
    have hval_not : ((matchingEquiv P i j k z) ⟨x, hx⟩).val ∉ z.1.1 := by
      intro h
      exact physicalPick_no_overlap P hP i j hij k z _ h hval_mem
    have hcomp : physicalSwapMap P i j k z (physicalSwapMap P i j k z x) = x := by
      rw [h1]
      have h2 := physicalSwapMap_eq_V P i j k z _ hval_not hval_mem
      rw [h2]
      have hval_eq : (⟨((matchingEquiv P i j k z) ⟨x, hx⟩).val, hval_mem⟩ : ↥z.2.1)
          = (matchingEquiv P i j k z ⟨x, hx⟩) := Subtype.ext rfl
      rw [hval_eq]
      rw [Equiv.symm_apply_apply]
    exact hcomp
  · by_cases hy : x ∈ z.2.1
    · -- x ∈ V: s x = e.symm⟨x,hy⟩ ∈ U, and ∉ V
      have h1 := physicalSwapMap_eq_V P i j k z x hx hy
      have hval_mem : ((matchingEquiv P i j k z).symm ⟨x, hy⟩).val ∈ z.1.1 :=
        ((matchingEquiv P i j k z).symm ⟨x, hy⟩).2
      have hval_not : ((matchingEquiv P i j k z).symm ⟨x, hy⟩).val ∉ z.2.1 := by
        intro h
        exact physicalPick_no_overlap P hP i j hij k z _ hval_mem h
      have hcomp : physicalSwapMap P i j k z (physicalSwapMap P i j k z x) = x := by
        rw [h1]
        have h2 := physicalSwapMap_eq_U P i j k z _ hval_mem
        rw [h2]
        have hval_eq : (⟨((matchingEquiv P i j k z).symm ⟨x, hy⟩).val, hval_mem⟩ : ↥z.1.1)
            = ((matchingEquiv P i j k z).symm ⟨x, hy⟩) := Subtype.ext rfl
        rw [hval_eq]
        rw [Equiv.apply_symm_apply]
      exact hcomp
    · -- x ∉ U ∧ x ∉ V
      have h1 := physicalSwapMap_eq_outside P i j k z x hx hy
      rw [h1]
      have h2 := physicalSwapMap_eq_outside P i j k z x hx hy
      rw [h2]

/-- The physical fixed-pair swap permutation: the deck involution that exchanges
    the two picked position sets through `matchingEquiv`. -/
noncomputable def physicalSwapEquiv (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : physicalPick P i k × physicalPick P j k) : Equiv.Perm (Fin N) := by
  have hinvol := physicalSwapMap_involutive P hP i j k hij z
  exact Equiv.ofBijective (physicalSwapMap P i j k z)
    ⟨fun x y h => by
      have h2 : (physicalSwapMap P i j k z) (physicalSwapMap P i j k z x) =
        (physicalSwapMap P i j k z) (physicalSwapMap P i j k z y) := by rw [h]
      rw [hinvol x, hinvol y] at h2
      exact h2,
     fun y => ⟨(physicalSwapMap P i j k z) y, by rw [hinvol y]⟩⟩

/-- The swap permutation applies as the raw map. -/
theorem physicalSwapEquiv_apply (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : physicalPick P i k × physicalPick P j k) (x : Fin N) :
    (physicalSwapEquiv P hP i j k hij z) x = physicalSwapMap P i j k z x := by
  rfl

/-- The swap permutation is its own inverse. -/
theorem physicalSwapEquiv_symm_apply (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : physicalPick P i k × physicalPick P j k) (y : Fin N) :
    (physicalSwapEquiv P hP i j k hij z).symm y = (physicalSwapEquiv P hP i j k hij z) y := by
  apply Equiv.injective (physicalSwapEquiv P hP i j k hij z)
  rw [Equiv.apply_symm_apply, physicalSwapEquiv_apply, physicalSwapEquiv_apply]
  exact (physicalSwapMap_involutive P hP i j k hij z y).symm

/-- The card pick of a position finset in pile `i`: the pick in the fiber of the
    observed allocation whose card set is the image of the position finset. -/
noncomputable def positionCardPick (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (i : Fin p) (k : Nat)
    (U : physicalPick P i k) :
    Pick ((P i).card) k :=
  pickOfCardSet' (obsAlloc P hP d) i (U.1.image d)
    (fun x hx => by
      obtain ⟨y, hyU, hyx⟩ := Finset.mem_image.mp hx
      rw [obsAlloc_pileCard P hP d i]
      exact Finset.mem_image.mpr ⟨y, (Finset.mem_powersetCard.mp U.2).1 hyU, hyx⟩)
    (by rw [Finset.card_image_of_injective _ d.injective, (Finset.mem_powersetCard.mp U.2).2])

/-- The mapPick card set of a physical position pick is the card image of the
    position finset. -/
theorem mapPick_positionCardPick (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (i : Fin p) (k : Nat) (U : physicalPick P i k) :
    mapPick (obsAlloc P hP d) i (positionCardPick P hP d i k U) = U.1.image d := by
  rw [positionCardPick, mapPick_pickOfCardSet']

/-- **Pointwise identity** (guide §3.1): observing the deck after the physical
    fixed-pair swap is the same allocation as the fixed-pair exchange applied to
    the observed allocation. -/
theorem obsAlloc_physicalSwap (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : physicalPick P i k × physicalPick P j k) :
    obsAlloc P hP ((physicalSwapEquiv P hP i j k hij z).trans d) =
      fixedPairAlloc (obsAlloc P hP d) i j k hij
        (positionCardPick P hP d i k z.1, positionCardPick P hP d j k z.2) := by
  classical
  apply Subtype.ext
  funext x
  have hsymm : ((physicalSwapEquiv P hP i j k hij z).trans d).symm x =
      (physicalSwapEquiv P hP i j k hij z) (d.symm x) := by
    rw [Equiv.symm_trans, Equiv.trans_apply, physicalSwapEquiv_symm_apply]
  have hLHS : (obsAlloc P hP ((physicalSwapEquiv P hP i j k hij z).trans d)).val x =
      pileOwner P hP ((physicalSwapEquiv P hP i j k hij z) (d.symm x)) := by
    show pileOwner P hP (((physicalSwapEquiv P hP i j k hij z).trans d).symm x) = _
    rw [hsymm]
  have hmapU : mapPick (obsAlloc P hP d) i (positionCardPick P hP d i k z.1) = z.1.1.image d := by
    rw [mapPick_positionCardPick]
  have hmapV : mapPick (obsAlloc P hP d) j (positionCardPick P hP d j k z.2) = z.2.1.image d := by
    rw [mapPick_positionCardPick]
  rw [hLHS]
  by_cases hqU : d.symm x ∈ z.1.1
  · -- x ∈ U: s q = e⟨q,hq⟩ ∈ V → pile j; x ∈ image → RHS = j
    have h1 := physicalSwapMap_eq_U P i j k z (d.symm x) hqU
    have hval_mem : ((matchingEquiv P i j k z) ⟨d.symm x, hqU⟩).val ∈ z.2.1 :=
      (matchingEquiv P i j k z ⟨d.symm x, hqU⟩).2
    have hP_j : ((matchingEquiv P i j k z) ⟨d.symm x, hqU⟩).val ∈ P j :=
      (Finset.mem_powersetCard.mp z.2.2).1 hval_mem
    have hx_image : x ∈ z.1.1.image d := by
      rw [Finset.mem_image]
      exact ⟨d.symm x, hqU, by rw [Equiv.apply_symm_apply]⟩
    rw [physicalSwapEquiv_apply, h1]
    have hLHS_j : pileOwner P hP ((matchingEquiv P i j k z) ⟨d.symm x, hqU⟩).val = j := by
      rw [pileOwner_iff]
      exact hP_j
    rw [hLHS_j]
    simp only [fixedPairAlloc, fixedPairOwner, hmapU, hmapV]
    rw [ite_eq_left hx_image]
  · by_cases hqV : d.symm x ∈ z.2.1
    · -- x ∈ V: s q = e.symm⟨q,hq⟩ ∈ U → pile i; x ∈ image → RHS = i
      have h1 := physicalSwapMap_eq_V P i j k z (d.symm x) hqU hqV
      have hval_mem : ((matchingEquiv P i j k z).symm ⟨d.symm x, hqV⟩).val ∈ z.1.1 :=
        ((matchingEquiv P i j k z).symm ⟨d.symm x, hqV⟩).2
      have hP_i : ((matchingEquiv P i j k z).symm ⟨d.symm x, hqV⟩).val ∈ P i :=
        (Finset.mem_powersetCard.mp z.1.2).1 hval_mem
      have hx_image : x ∈ z.2.1.image d := by
        rw [Finset.mem_image]
        exact ⟨d.symm x, hqV, by rw [Equiv.apply_symm_apply]⟩
      have hx_not_U : x ∉ z.1.1.image d := by
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨y, hyU, hyx⟩ := hmem
        have hsymm : y = d.symm x := by
          rw [← hyx]
          exact (Equiv.symm_apply_apply d y).symm
        rw [hsymm] at hyU
        exact hqU hyU
      rw [physicalSwapEquiv_apply, h1]
      have hLHS_i : pileOwner P hP ((matchingEquiv P i j k z).symm ⟨d.symm x, hqV⟩).val = i := by
        rw [pileOwner_iff]
        exact hP_i
      rw [hLHS_i]
      simp only [fixedPairAlloc, fixedPairOwner, hmapU, hmapV]
      rw [ite_eq_right hx_not_U, ite_eq_left hx_image]
    · -- outside: s q = q; x ∉ both images → RHS = A.val x
      have h1 := physicalSwapMap_eq_outside P i j k z (d.symm x) hqU hqV
      rw [physicalSwapEquiv_apply, h1]
      have hx_not_U : x ∉ z.1.1.image d := by
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨y, hyU, hyx⟩ := hmem
        have hsymm : y = d.symm x := by
          rw [← hyx]
          exact (Equiv.symm_apply_apply d y).symm
        rw [hsymm] at hyU
        exact hqU hyU
      have hx_not_V : x ∉ z.2.1.image d := by
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨y, hyV, hyx⟩ := hmem
        have hsymm : y = d.symm x := by
          rw [← hyx]
          exact (Equiv.symm_apply_apply d y).symm
        rw [hsymm] at hyV
        exact hqV hyV
      simp only [fixedPairAlloc, fixedPairOwner, hmapU, hmapV]
      rw [ite_eq_right hx_not_U, ite_eq_right hx_not_V]
      -- both sides reduce to pileOwner P hP (d.symm x)
      rfl
