module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

public import Shufflemath.FiniteDeck.FixedPairExchange
public import Shufflemath.FiniteDeck.HistogramKernel
public import Shufflemath.FiniteDeck.ProfileCount

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

variable {N p c : Nat} {n : Fin p → Nat} {color : Fin N → Fin c}

/-!
# Product-of-binomial quotient mass for the fixed-pair kernel (C1b)
-/

def profileUpdateH (H : (Fin p × Fin c) → Int) (i j : Fin p) (a b : Fin c → Nat) :
    (Fin p × Fin c) → Int :=
  fun (l, h) => H (l, h)
    + (if l = i then (b h : Int) - a h else 0)
    + (if l = j then (a h : Int) - b h else 0)

noncomputable def pickProfileNat (color : Fin N → Fin c) (A : Allocation N p n) (i : Fin p)
    (k : Nat) (u : Pick (n i) k) (h : Fin c) : Nat :=
  ((mapPick A i u).filter (fun x => color x = h)).card

/-- **Color-filtered pile `i` of the exchanged allocation.** -/
theorem pileCard_fixedPairAlloc_filter_i (A : Allocation N p n) (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (z : Pick (n i) k × Pick (n j) k) (h : Fin c) :
    (Finset.univ.filter (fun x => fixedPairOwner A i j k z x = i ∧ color x = h)) =
      ((pileCard A i \ mapPick A i z.1).filter (fun x => color x = h)) ∪
        (mapPick A j z.2).filter (fun x => color x = h) := by
  have hdist : ∀ y : Fin N, y ∈ mapPick A i z.1 → y ∉ mapPick A j z.2 := by
    intro y hy hrj
    exact (Disjoint.forall_ne_finset (pileCard_disjoint A hij)
      (mapPick_subset A i z.1 hy) (mapPick_subset A j z.2 hrj)) rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_sdiff]
  dsimp only [fixedPairOwner]
  by_cases hU : x ∈ mapPick A i z.1
  · simp only [ite_eq_left hU]
    constructor
    · intro ⟨h, _⟩
      exact (hij h.symm).elim
    · intro hr
      rcases hr with ⟨⟨_, hnot_pick⟩, _⟩ | ⟨hrw, _⟩
      · exact (hnot_pick hU).elim
      · exact (hdist x hU hrw).elim
  · simp only [ite_eq_right hU]
    by_cases hV : x ∈ mapPick A j z.2
    · simp only [ite_eq_left hV]
      constructor
      · intro ⟨_, hc⟩
        exact Or.inr ⟨hV, hc⟩
      · intro hr
        rcases hr with ⟨⟨_, _⟩, hc⟩ | ⟨hrw, hc⟩
        · exact ⟨trivial, hc⟩
        · exact ⟨trivial, hc⟩
    · simp only [ite_eq_right hV]
      constructor
      · intro ⟨hmem, hc⟩
        have hmem_pile : x ∈ pileCard A i := by
          simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hmem
        exact Or.inl ⟨⟨hmem_pile, hU⟩, hc⟩
      · intro hr
        rcases hr with ⟨⟨hmem_pile, _⟩, hc⟩ | ⟨hrw, _⟩
        · have hmem : A.val x = i := by
            simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_pile
            exact hmem_pile
          exact ⟨hmem, hc⟩
        · exact (hV hrw).elim

/-- **Color-filtered pile `j` of the exchanged allocation.** -/
theorem pileCard_fixedPairAlloc_filter_j (A : Allocation N p n) (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (z : Pick (n i) k × Pick (n j) k) (h : Fin c) :
    (Finset.univ.filter (fun x => fixedPairOwner A i j k z x = j ∧ color x = h)) =
      ((pileCard A j \ mapPick A j z.2).filter (fun x => color x = h)) ∪
        (mapPick A i z.1).filter (fun x => color x = h) := by
  have hdist : ∀ y : Fin N, y ∈ mapPick A j z.2 → y ∉ mapPick A i z.1 := by
    intro y hy hrj
    exact (Disjoint.forall_ne_finset (pileCard_disjoint A hij)
      (mapPick_subset A i z.1 hrj) (mapPick_subset A j z.2 hy)) rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_sdiff]
  dsimp only [fixedPairOwner]
  by_cases hU : x ∈ mapPick A i z.1
  · simp only [ite_eq_left hU]
    constructor
    · intro ⟨_, hc⟩
      exact Or.inr ⟨hU, hc⟩
    · intro hr
      rcases hr with ⟨_, hc⟩ | ⟨_, hc⟩
      · exact ⟨trivial, hc⟩
      · exact ⟨trivial, hc⟩
  · simp only [ite_eq_right hU]
    by_cases hV : x ∈ mapPick A j z.2
    · simp only [ite_eq_left hV]
      constructor
      · intro ⟨h, _⟩
        exact (hij h).elim
      · intro hr
        rcases hr with ⟨⟨_, hnot_pick⟩, _⟩ | ⟨hrw, _⟩
        · exact (hnot_pick hV).elim
        · exact (hdist x hV hrw).elim
    · simp only [ite_eq_right hV]
      constructor
      · intro ⟨hmem, hc⟩
        have hmem_pile : x ∈ pileCard A j := by
          simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hmem
        exact Or.inl ⟨⟨hmem_pile, hV⟩, hc⟩
      · intro hr
        rcases hr with ⟨⟨hmem_pile, _⟩, hc⟩ | ⟨hrw, _⟩
        · have hmem : A.val x = j := by
            simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_pile
            exact hmem_pile
          exact ⟨hmem, hc⟩
        · exact (hU hrw).elim

/-- **Product-of-binomial count (C1b numerator).**  The number of exchange choices
    `(u, v)` whose outgoing profiles are `(a, b)` — with `∑ h, a h = k` and
    `∑ h, b h = k` — equals the product of the per-color binomial coefficients for
    the two piles. -/
theorem productOfBinomial_count (A : Allocation N p n) (i j : Fin p) (k : Nat)
    (a b : Fin c → Nat) (hsum_a : ∑ h, a h = k) (hsum_b : ∑ h, b h = k) :
    (pickProfileFamily color A i k a).card * (pickProfileFamily color A j k b).card =
      (∏ h, Nat.choose ((pileCard A i).filter (fun x => color x = h)).card (a h)) *
      (∏ h, Nat.choose ((pileCard A j).filter (fun x => color x = h)).card (b h)) := by
  rw [pickProfileFamily_card A i k a hsum_a, pickProfileFamily_card A j k b hsum_b]

/-- **The color-h profile of the exchanged pile `i`.** -/
theorem pileCard_fixedPairAlloc_filter_card_i (A : Allocation N p n) (i j : Fin p) (k : Nat)
    (_hij : i ≠ j) (z : Pick (n i) k × Pick (n j) k) (h : Fin c) :
    ((pileCard A i \ mapPick A i z.1).filter (fun x => color x = h)).card =
      ((pileCard A i).filter (fun x => color x = h)).card -
        ((mapPick A i z.1).filter (fun x => color x = h)).card := by
  classical
  have hsub : mapPick A i z.1 ⊆ pileCard A i := mapPick_subset A i z.1
  have hfilter_sdiff :
      (pileCard A i \ mapPick A i z.1).filter (fun x => color x = h) =
        (pileCard A i).filter (fun x => color x = h) \ (mapPick A i z.1).filter (fun x => color x = h) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hsub' : (mapPick A i z.1).filter (fun x => color x = h) ⊆ (pileCard A i).filter (fun x => color x = h) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨hsub hx.1, hx.2⟩
  rw [hfilter_sdiff, Finset.card_sdiff_of_subset hsub']

/-- The pile-`i` cards of the exchanged allocation. -/
theorem pileCard_fixedPairAlloc_i (A : Allocation N p n) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : Pick (n i) k × Pick (n j) k) :
    pileCard (fixedPairAlloc A i j k hij z) i = (pileCard A i \ mapPick A i z.1) ∪ mapPick A j z.2 := by
  exact fixedPairOwner_filter_i A i j k hij z

/-- The pile-`j` cards of the exchanged allocation. -/
theorem pileCard_fixedPairAlloc_j (A : Allocation N p n) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : Pick (n i) k × Pick (n j) k) :
    pileCard (fixedPairAlloc A i j k hij z) j = (pileCard A j \ mapPick A j z.2) ∪ mapPick A i z.1 := by
  exact fixedPairOwner_filter_j A i j k hij z


/-- **The exchanged-pile-`i` profile sum (color `h`).** -/
theorem fixedPairAlloc_histCard_i (A : Allocation N p n) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : Pick (n i) k × Pick (n j) k) (h : Fin c) :
    ((pileCard A i \ mapPick A i z.1).filter (fun x => color x = h)).card +
      ((mapPick A j z.2).filter (fun x => color x = h)).card =
      ((pileCard A i).filter (fun x => color x = h)).card -
        ((mapPick A i z.1).filter (fun x => color x = h)).card +
        ((mapPick A j z.2).filter (fun x => color x = h)).card := by
  rw [pileCard_fixedPairAlloc_filter_card_i]
  omega

/-- The exchanged pile-`i` histogram at color `h` via the pile-`i` card set. -/
theorem fixedPairAlloc_histCard_i_eq (A : Allocation N p n) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : Pick (n i) k × Pick (n j) k) (h : Fin c) :
    ((pileCard (fixedPairAlloc A i j k hij z) i).filter (fun x => color x = h)).card =
      ((pileCard A i).filter (fun x => color x = h)).card -
        ((mapPick A i z.1).filter (fun x => color x = h)).card +
        ((mapPick A j z.2).filter (fun x => color x = h)).card := by
  have h1 : pileCard (fixedPairAlloc A i j k hij z) i = (pileCard A i \ mapPick A i z.1) ∪ mapPick A j z.2 :=
    pileCard_fixedPairAlloc_i A i j k hij z
  rw [h1, Finset.filter_union]
  have hdisj : Disjoint ((pileCard A i \ mapPick A i z.1).filter (fun x => color x = h))
      ((mapPick A j z.2).filter (fun x => color x = h)) := by
    apply Finset.disjoint_left.mpr
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    rcases hx1 with ⟨hmem_sdiff, _⟩
    rcases hx2 with ⟨hmem_pick, _⟩
    rw [Finset.mem_sdiff] at hmem_sdiff
    have hmem_pile : x ∈ pileCard A i := hmem_sdiff.1
    have hsub_j : x ∈ pileCard A j := mapPick_subset A j z.2 hmem_pick
    have hdisc : Disjoint (pileCard A i) (pileCard A j) := pileCard_disjoint A hij
    have hnone : (x ∈ pileCard A i) ∧ (x ∈ pileCard A j) → False := by
      intro h
      exact (Disjoint.forall_ne_finset hdisc h.1 h.2) rfl
    exact hnone ⟨hmem_pile, hsub_j⟩
  have hc : ((pileCard A i \ mapPick A i z.1).filter (fun x => color x = h)).card +
        ((mapPick A j z.2).filter (fun x => color x = h)).card =
        ((pileCard (fixedPairAlloc A i j k hij z) i).filter (fun x => color x = h)).card := by
    rw [h1, Finset.filter_union]
    rw [Finset.card_union_of_disjoint hdisj]
  rw [Finset.card_union_of_disjoint hdisj]
  rw [pileCard_fixedPairAlloc_filter_card_i A i j k hij z h]


/-- **The owner-histogram is the pile-card color filter.** -/
theorem ownerHist_eq (A : Allocation N p n) (i : Fin p) (h : Fin c) :
    ownerHist color A (i, h) = ((pileCard A i).filter (fun x => color x = h)).card := by
  simp only [ownerHist, ownerCell, pileCard, Prod.mk.injEq, Finset.filter_filter,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The exchanged-pile-`i` diagonal: the owner-histogram form (C1b).** -/
theorem fixedPairAlloc_ownerHist_i (A : Allocation N p n) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : Pick (n i) k × Pick (n j) k) (h : Fin c) :
    ownerHist color (fixedPairAlloc A i j k hij z) (i, h) =
      ownerHist color A (i, h) - pickProfile color A i k z.1 h + pickProfile color A j k z.2 h := by
  rw [ownerHist_eq, ownerHist_eq]
  rw [fixedPairAlloc_histCard_i_eq A i j k hij z]
  simp only [pickProfile]

/-- **The signed (underflow-free) update form.**  The signed histogram at (i, h)
    of the exchanged allocation is the old signed histogram plus the signed
    profile update `- a_h + b_h`. -/
theorem fixedPairAlloc_signedHist_i (A : Allocation N p n) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : Pick (n i) k × Pick (n j) k) (h : Fin c) :
    signedHist color (fixedPairAlloc A i j k hij z) (i, h) =
      signedHist color A (i, h) + ((pickProfile color A j k z.2 h : Int) - (pickProfile color A i k z.1 h : Int)) := by
  simp only [signedHist]
  rw [fixedPairAlloc_ownerHist_i]
  have h_le : ownerHist color A (i, h) ≥ pickProfile color A i k z.1 h := by
    rw [ownerHist_eq]
    unfold pickProfile
    exact Finset.card_le_card (Finset.filter_subset_filter (mapPick_subset A i z.1) (p := fun x => color x = h))
  simp only [Int.ofNat_eq_natCast]
  rw [Int.natCast_add, Int.natCast_sub h_le]
  ring

/-- **Pile `l` (l ≠ i, j) of the exchanged allocation is unchanged.** -/
theorem pileCard_fixedPairAlloc_other (A : Allocation N p n) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : Pick (n i) k × Pick (n j) k) (l : Fin p) (hil : l ≠ i) (hlj : l ≠ j) :
    pileCard (fixedPairAlloc A i j k hij z) l = pileCard A l := by
  ext x
  simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  dsimp only [fixedPairAlloc, fixedPairOwner]
  constructor
  · intro hx
    by_cases hU : x ∈ mapPick A i z.1
    · simp only [ite_eq_left hU] at hx
      exact (hlj hx.symm).elim
    · simp only [ite_eq_right hU] at hx
      by_cases hV : x ∈ mapPick A j z.2
      · simp only [ite_eq_left hV] at hx
        exact (hil hx.symm).elim
      · simp only [ite_eq_right hV] at hx
        exact hx
  · intro hx
    have hj_pile : x ∉ mapPick A j z.2 := by
      intro hV'
      have hx_j : x ∈ pileCard A j := mapPick_subset A j z.2 hV'
      have hval_j : A.val x = j := (Finset.mem_filter.mp hx_j).2
      have hval_l : A.val x = l := hx
      exact hlj (hval_l.symm.trans hval_j)
    have hi_pile : x ∉ mapPick A i z.1 := by
      intro hU'
      have hx_i : x ∈ pileCard A i := mapPick_subset A i z.1 hU'
      have hval_i : A.val x = i := (Finset.mem_filter.mp hx_i).2
      have hval_l : A.val x = l := hx
      exact hil (hval_l.symm.trans hval_i)
    simp only [ite_eq_right hi_pile, ite_eq_right hj_pile]
    exact hx

/-- **The exchanged-pile-`j` histogram at color `h` (owner-histogram form).** -/
theorem fixedPairAlloc_ownerHist_j (A : Allocation N p n) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : Pick (n i) k × Pick (n j) k) (h : Fin c) :
    ownerHist color (fixedPairAlloc A i j k hij z) (j, h) =
      ownerHist color A (j, h) - pickProfile color A j k z.2 h + pickProfile color A i k z.1 h := by
  rw [ownerHist_eq, ownerHist_eq]
  have h1 : pileCard (fixedPairAlloc A i j k hij z) j = (pileCard A j \ mapPick A j z.2) ∪ mapPick A i z.1 :=
    pileCard_fixedPairAlloc_j A i j k hij z
  have hfilter_sdiff_j :
      (pileCard A j \ mapPick A j z.2).filter (fun x => color x = h) =
        (pileCard A j).filter (fun x => color x = h) \ (mapPick A j z.2).filter (fun x => color x = h) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hsub'_j : (mapPick A j z.2).filter (fun x => color x = h) ⊆ (pileCard A j).filter (fun x => color x = h) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨mapPick_subset A j z.2 hx.1, hx.2⟩
  have hdisj_j : Disjoint ((pileCard A j \ mapPick A j z.2).filter (fun x => color x = h))
      ((mapPick A i z.1).filter (fun x => color x = h)) := by
    apply Finset.disjoint_left.mpr
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    rcases hx1 with ⟨hmem_sdiff, _⟩
    rcases hx2 with ⟨hmem_pick, _⟩
    rw [Finset.mem_sdiff] at hmem_sdiff
    have hmem_pile : x ∈ pileCard A j := hmem_sdiff.1
    have hsub_i : x ∈ pileCard A i := mapPick_subset A i z.1 hmem_pick
    have hdisc : Disjoint (pileCard A i) (pileCard A j) := pileCard_disjoint A hij
    have hnone : (x ∈ pileCard A j) ∧ (x ∈ pileCard A i) → False := by
      intro hh
      exact (Disjoint.forall_ne_finset hdisc hh.2 hh.1) rfl
    exact hnone ⟨hmem_pile, hsub_i⟩
  have hcard : ((pileCard (fixedPairAlloc A i j k hij z) j).filter (fun x => color x = h)).card =
      ((pileCard A j).filter (fun x => color x = h)).card -
        ((mapPick A j z.2).filter (fun x => color x = h)).card +
        ((mapPick A i z.1).filter (fun x => color x = h)).card := by
    rw [h1, Finset.filter_union]
    rw [Finset.card_union_of_disjoint hdisj_j]
    rw [hfilter_sdiff_j, Finset.card_sdiff_of_subset hsub'_j]
  rw [hcard]
  simp only [pickProfile]

/-- **The exchanged signed-diagonal at pile `j` (underflow-free form).** -/
theorem fixedPairAlloc_signedHist_j (A : Allocation N p n) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (z : Pick (n i) k × Pick (n j) k) (h : Fin c) :
    signedHist color (fixedPairAlloc A i j k hij z) (j, h) =
      signedHist color A (j, h) + ((pickProfile color A i k z.1 h : Int) - (pickProfile color A j k z.2 h : Int)) := by
  simp only [signedHist]
  rw [fixedPairAlloc_ownerHist_j]
  have h_le : ownerHist color A (j, h) ≥ pickProfile color A j k z.2 h := by
    rw [ownerHist_eq]
    unfold pickProfile
    exact Finset.card_le_card (Finset.filter_subset_filter (mapPick_subset A j z.2) (p := fun x => color x = h))
  simp only [Int.ofNat_eq_natCast]
  rw [Int.natCast_add, Int.natCast_sub h_le]
  ring

/-- **The pile `l ≠ i, j` owner-histogram is unchanged.** -/
theorem fixedPairAlloc_ownerHist_other (A : Allocation N p n) (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (z : Pick (n i) k × Pick (n j) k) (l : Fin p) (hil : l ≠ i) (hlj : l ≠ j) (h : Fin c) :
    ownerHist color (fixedPairAlloc A i j k hij z) (l, h) = ownerHist color A (l, h) := by
  have hp : pileCard (fixedPairAlloc A i j k hij z) l = pileCard A l :=
    pileCard_fixedPairAlloc_other A i j k hij z l hil hlj
  rw [ownerHist_eq, ownerHist_eq, hp]


/-- **The profile-update identity (C1b).**  The signed histogram of the
    exchanged allocation is the old signed histogram updated by the
    profile-update rectangle `profileUpdateH`. -/
theorem fixedPairAlloc_signedHist_eq_update (A : Allocation N p n) (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (z : Pick (n i) k × Pick (n j) k) :
    signedHist color (fixedPairAlloc A i j k hij z) =
      profileUpdateH (signedHist color A) i j
        (pickProfile color A i k z.1) (pickProfile color A j k z.2) := by
  funext ⟨l, h⟩
  show signedHist color (fixedPairAlloc A i j k hij z) (l, h) =
    signedHist color A (l, h) +
      (if l = i then (pickProfile color A j k z.2 h : Int) - (pickProfile color A i k z.1 h : Int) else 0) +
      (if l = j then (pickProfile color A i k z.1 h : Int) - (pickProfile color A j k z.2 h : Int) else 0)
  by_cases h_i : l = i
  · subst h_i
    rw [fixedPairAlloc_signedHist_i]
    simp only [if_pos rfl, if_neg (show (l ≠ j) from hij), ↓reduceIte, add_zero, zero_add]
  · by_cases h_j : l = j
    · subst h_j
      rw [fixedPairAlloc_signedHist_j]
      simp only [if_neg h_i, if_pos rfl, ↓reduceIte, add_zero, zero_add]
    · simp only [signedHist]
      rw [fixedPairAlloc_ownerHist_other A i j k hij z l h_i h_j h]
      simp only [if_neg h_i, if_neg h_j, ↓reduceIte, add_zero, zero_add, signedHist]

end FiniteDeck
end Shufflemath
