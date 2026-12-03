module

public import Shufflemath.FiniteDeck.FixedPairExchange
public import Shufflemath.FiniteDeck.AllocationProjection
public import Shufflemath.FiniteDeck.MultiExchange
public import Shufflemath.GSR
public import Shufflemath.Markov
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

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

instance (P : Fin p → Finset (Fin N)) (i : Fin p) (k : Nat) :
    Fintype (physicalPick P i k) :=
  Fintype.subtype ((P i).powersetCard k) (fun _ => Iff.rfl)

theorem physicalPick.card (P : Fin p → Finset (Fin N)) (i : Fin p) (k : Nat) :
    Fintype.card (physicalPick P i k) = Nat.choose (P i).card k := by
  have hSub : Fintype.card (physicalPick P i k) = ((P i).powersetCard k).card := by
    simp only [physicalPick]
    exact Fintype.card_coe _
  rw [hSub, Finset.card_powersetCard]

theorem physicalPick.nonempty (P : Fin p → Finset (Fin N)) (i : Fin p) (k : Nat)
    (h : k ≤ (P i).card) : Nonempty (physicalPick P i k) := by
  obtain ⟨U, hU⟩ := Finset.powersetCard_nonempty_of_le h
  exact ⟨⟨U, hU⟩⟩

/-- The fixed size-bijection for one position pile: `Fin ((P i).card) ≃ ↥(P i)`. -/
noncomputable def posEquivOf (P : Fin p → Finset (Fin N)) (i : Fin p) :
    Equiv (Fin ((P i).card)) {x : Fin N // x ∈ P i} := by
  have hcard : Fintype.card (Fin ((P i).card)) =
      Fintype.card {x : Fin N // x ∈ P i} := by
    simp [Fintype.card_coe]
  exact Fintype.equivOfCardEq hcard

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

/-- The physical fixed-pair kernel: from a deck `d`, pick a pair of `k`-subsets of
    the position blocks `P i` and `P j` (uniformly), and return the deck in which
    the picked position sets are exchanged through `matchingEquiv`. -/
noncomputable def physicalFixedPairKernel (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (hki : k ≤ (P i).card) (hkj : k ≤ (P j).card) :
    FiniteKernel (Deck N) (Deck N) := by
  haveI : Nonempty (physicalPick P i k × physicalPick P j k) :=
    ⟨⟨Classical.choice (physicalPick.nonempty P i k hki),
      Classical.choice (physicalPick.nonempty P j k hkj)⟩⟩
  exact fun d => (GSR.uniformDist (physicalPick P i k × physicalPick P j k)).map
    (fun z => (physicalSwapEquiv P hP i j k hij z).trans d)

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

/-- The card-image of a position finset built from a card pick lies in the
    powersetCard of the partition block. -/
theorem image_symm_image_subset_card (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (i : Fin p) (k : Nat) (z' : Pick ((P i).card) k) :
    ((mapPick (obsAlloc P hP d) i z').image d.symm) ∈ (P i).powersetCard k := by
  rw [Finset.mem_powersetCard]
  constructor
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hypile : y ∈ pileCard (obsAlloc P hP d) i := mapPick_subset (obsAlloc P hP d) i z' hy
    rw [obsAlloc_pileCard P hP d i] at hypile
    rw [Finset.mem_image] at hypile
    obtain ⟨w, hwP, hwy⟩ := hypile
    have hwx : x = w := by
      rw [← hyx]
      rw [← hwy]
      rw [Equiv.symm_apply_apply]
    exact hwx ▸ hwP
  · rw [Finset.card_image_of_injective _ (d.symm).injective, mapPick_card]

/-- The image-by-deck (and its inverse by deck-symm) round trip is the identity. -/
theorem image_symm_image_eq (d : Deck N) (W : Finset (Fin N)) :
    (W.image d.symm).image d = W := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    rw [Finset.mem_image] at hy
    obtain ⟨z, hzW, hz⟩ := hy
    subst hz
    rw [Equiv.apply_symm_apply] at hyx
    rw [← hyx]
    exact hzW
  · intro hxW
    rw [Finset.mem_image]
    exact ⟨d.symm x, by rw [Finset.mem_image]; exact ⟨x, hxW, rfl⟩, Equiv.apply_symm_apply d x⟩

theorem image_image_symm_eq (d : Deck N) (W : Finset (Fin N)) :
    (W.image d).image d.symm = W := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    rw [Finset.mem_image] at hy
    obtain ⟨z, hzW, hz⟩ := hy
    subst hz
    rw [Equiv.symm_apply_apply] at hyx
    rw [← hyx]
    exact hzW
  · intro hxW
    rw [Finset.mem_image]
    exact ⟨d x, by rw [Finset.mem_image]; exact ⟨x, hxW, rfl⟩, Equiv.symm_apply_apply d x⟩

/-- The mapPick card set of a physical position pick is the card image of the
    position finset. -/
theorem mapPick_positionCardPick (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (i : Fin p) (k : Nat) (U : physicalPick P i k) :
    mapPick (obsAlloc P hP d) i (positionCardPick P hP d i k U) = U.1.image d := by
  rw [positionCardPick, mapPick_pickOfCardSet']

/-- The card pick of a position finset built from `W` maps to `W`'s card image. -/
theorem positionCardPick_image_symm_image (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (i : Fin p) (k : Nat) (z' : Pick ((P i).card) k) :
    positionCardPick P hP d i k ⟨(mapPick (obsAlloc P hP d) i z').image d.symm,
        image_symm_image_subset_card P hP d i k z'⟩ = z' := by
  exact mapPick_injective (obsAlloc P hP d) i k (by
    show mapPick (obsAlloc P hP d) i
      (positionCardPick P hP d i k ⟨(mapPick (obsAlloc P hP d) i z').image d.symm,
        image_symm_image_subset_card P hP d i k z'⟩) =
      mapPick (obsAlloc P hP d) i z'
    rw [mapPick_positionCardPick P hP d i k ⟨(mapPick (obsAlloc P hP d) i z').image d.symm,
      image_symm_image_subset_card P hP d i k z'⟩]
    exact image_symm_image_eq d (mapPick (obsAlloc P hP d) i z'))

/-- **The fiber bijection** (guide §3.2): the map `U ↦ U.image d` is a bijection
    between position picks in `P i` and fiber card picks of the observed
    allocation `A = obsAlloc P hP d`; the two local equivalences combine by
    `Equiv.prodCongr`. -/
noncomputable def positionFiberEquiv (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (d : Deck N) (i : Fin p) (k : Nat) :
    Pick ((P i).card) k ≃ physicalPick P i k := by
  classical
  refine Equiv.mk
    (fun z' => ⟨(mapPick (obsAlloc P hP d) i z').image d.symm, image_symm_image_subset_card P hP d i k z'⟩)
    (fun U => positionCardPick P hP d i k U)
    (fun z' => positionCardPick_image_symm_image P hP d i k z')
    (fun U => by
      apply Subtype.ext
      show (mapPick (obsAlloc P hP d) i (positionCardPick P hP d i k U)).image d.symm = U.1
      rw [mapPick_positionCardPick]
      rw [image_image_symm_eq])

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

/-- **Row-level identity** (guide §3.2): the deck-level physical fixed-pair
kernel applied to `d`, pushed through the allocation observation, equals the
allocation-level fixed-pair kernel applied to the observed allocation. -/
theorem physicalFixedPairKernel_obsAlloc_eq_fixedPairKernel (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (d : Deck N) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (hki : k ≤ (P i).card) (hkj : k ≤ (P j).card) :
    (physicalFixedPairKernel P hP i j k hij hki hkj d).map (obsAlloc P hP) =
      fixedPairKernel (obsAlloc P hP d) i j k hij hki hkj := by
  haveI : Nonempty (physicalPick P i k × physicalPick P j k) :=
    ⟨⟨Classical.choice (physicalPick.nonempty P i k hki),
      Classical.choice (physicalPick.nonempty P j k hkj)⟩⟩
  haveI : Nonempty (Pick ((P i).card) k × Pick ((P j).card) k) :=
    fixedPair_nonempty (obsAlloc P hP d) i j k hij hki hkj
  rw [physicalFixedPairKernel]
  rw [Convexity.StdSimplex.map_map]
  have hfn : (fun z : physicalPick P i k × physicalPick P j k =>
      obsAlloc P hP ((physicalSwapEquiv P hP i j k hij z).trans d)) =
      (fun z : physicalPick P i k × physicalPick P j k =>
        fixedPairAlloc (obsAlloc P hP d) i j k hij
          (positionCardPick P hP d i k z.1, positionCardPick P hP d j k z.2)) := by
    funext z
    exact obsAlloc_physicalSwap P hP d i j k hij z
  rw [hfn]
  have hcomp : (fun z : physicalPick P i k × physicalPick P j k =>
      fixedPairAlloc (obsAlloc P hP d) i j k hij
        (positionCardPick P hP d i k z.1, positionCardPick P hP d j k z.2)) =
      (fun w : Pick ((P i).card) k × Pick ((P j).card) k =>
        fixedPairAlloc (obsAlloc P hP d) i j k hij w) ∘
      ((positionFiberEquiv P hP d i k).prodCongr (positionFiberEquiv P hP d j k)).symm := by
    funext z
    rfl
  rw [hcomp, Convexity.StdSimplex.map_comp]
  rw [GSR.map_bijective_uniformDist ((positionFiberEquiv P hP d i k).prodCongr (positionFiberEquiv P hP d j k)).symm]
  rfl

/-- **The kernel commuting square** (guide §3.2): the deck-level physical
fixed-pair kernel followed by the deterministic allocation observation equals the
deterministic observation followed by the allocation-level fixed-pair kernel.
This is strong lumpability for random position subset exchange. -/
theorem physicalFixedPairKernel_obsAlloc_square (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (hki : k ≤ (P i).card) (hkj : k ≤ (P j).card) :
    FiniteKernel.comp (physicalFixedPairKernel P hP i j k hij hki hkj)
      (FiniteKernel.deterministic (obsAlloc P hP)) =
      FiniteKernel.comp (FiniteKernel.deterministic (obsAlloc P hP))
        (fun A => fixedPairKernel A i j k hij hki hkj) := by
  funext d
  change FiniteKernel.apply (physicalFixedPairKernel P hP i j k hij hki hkj d)
      (FiniteKernel.deterministic (obsAlloc P hP)) =
    FiniteKernel.apply (Dist.pointMass (obsAlloc P hP d))
      (fun A => fixedPairKernel A i j k hij hki hkj)
  rw [GSR.apply_deterministic, physicalFixedPairKernel_obsAlloc_eq_fixedPairKernel P hP d i j k hij hki hkj,
      FiniteKernel.apply_pointMass]
