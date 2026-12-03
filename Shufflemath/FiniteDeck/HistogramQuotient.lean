module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

public import Shufflemath.FiniteDeck.FixedPairExchange
public import Shufflemath.FiniteDeck.HistogramKernel
public import Shufflemath.FiniteDeck.ProfileCount
public import Shufflemath.FiniteDeck.ProductOfBinomial

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

/-!
# Arbitrary-pile, arbitrary-color fixed-pair histogram quotient mass (A1.2 / C1)

This module identifies the **actual fixed-pair histogram quotient mass** —
the mass the kernel places on the destination histogram table — with the
**guarded product-of-binomial sum**, for arbitrary pile sizes and arbitrary
color counts.

For legal outgoing profiles `a` and `b` (both summing to `k`) the numerator of the
guarded sum is

    (∏ h, choose (H_i h) (a h)) * (∏ h, choose (H_j h) (b h))

— the product of the two piles' per-pile per-category binomials, which is the
number of `(u, v)` pick pairs whose profiles are exactly `(a, b)`
(`pickProfileFamily_card_eq_guarded`).  Summing all outgoing profiles whose
profile update (`profileUpdateH`) lands exactly on the destination table `T`
and dividing by the two-pile denominator `choose (n i) k * choose (n j) k`
gives the quotient mass.  Impossible profiles (either profile not summing to
`k`) contribute zero.

The two main theorems:

* `fixedPairQuotientMass_eq_guardedNumeratorSum` — the definitional
  identification: the quotient mass equals the guarded product-of-binomial
  sum over outgoing profiles landing on `T` (divided by the denominator).
* `fixedPairQuotientMass_eq_kernelMassSum` — the kernel-side identification:
  the quotient mass equals the sum of kernel mass over every allocation whose
  destination histogram is `T` (the "actual quotient mass").
-/

variable {N p c : Nat} {n : Fin p → Nat} {color : Fin N → Fin c}

/-- The signed histogram at `(l, h)` comes from `ownerHist`; it reads as a
    natural-number count. -/
theorem signedHist_toNat_eq_ownerHist (A : Allocation N p n) (l : Fin p) (h : Fin c) :
    ((signedHist color A) (l, h)).toNat = ownerHist color A (l, h) := by
  simp [signedHist]

/-- The profile of a size-`k` pick in pile `i` sums to `k`: the per-category
    filters of the pick's card set partition the set. -/
theorem pickProfile_sum (color : Fin N → Fin c) (A : Allocation N p n) (i : Fin p) (k : Nat) (u : Pick (n i) k) :
    ∑ h : Fin c, pickProfile color A i k u h = k := by
  classical
  let hf (h : Fin c) := (mapPick A i u).filter (fun x => color x = h)
  have hdisj : ((Finset.univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint hf := by
    intros a _ b _ hne
    change Disjoint (hf a) (hf b)
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    subst y
    simp only [hf, Finset.mem_filter] at hx hy
    exact hne (hx.2.symm.trans hy.2)
  have hcover : ((Finset.univ : Finset (Fin c)).biUnion hf) = mapPick A i u := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hf, Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨hxc, _⟩⟩; exact hxc
    · intro hxc; exact ⟨color x, ⟨hxc, rfl⟩⟩
  calc (∑ h : Fin c, pickProfile color A i k u h)
      = (Finset.univ : Finset (Fin c)).sum (fun h => (hf h).card) := by
        simp only [pickProfile, hf]
    _ = ((Finset.univ : Finset (Fin c)).biUnion hf).card :=
        (Finset.card_biUnion hdisj).symm
    _ = (mapPick A i u).card := congrArg Finset.card hcover
    _ = k := mapPick_card A i u

/-- A profile not summing to `k` has an empty pick family: every real pick
    has profile summing to `k`. -/
theorem pickProfileFamily_empty_of_sum_ne (A : Allocation N p n) (i : Fin p) (k : Nat)
    {a : Fin c → Nat} (h : ∑ j, a j ≠ k) :
    pickProfileFamily color A i k a = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  rw [pickProfileFamily, Finset.mem_filter] at hu
  have hsum := pickProfile_sum color A i k u
  simp only [hu.2] at hsum
  exact h hsum

/-- The raw numerator of the guarded product-of-binomial sum for outgoing
    profiles `(a, b)` (the two piles' per-category counts): the product of the
    two per-pile per-category binomials, or `0` when either profile is not a
    legal outgoing profile (a size-`k` pick's profile always sums to `k`). -/
noncomputable def guardedProfileNumerator (H : (Fin p × Fin c) → Int) (i j : Fin p) (k : Nat)
    (a b : Fin c → Nat) : Nat :=
  if (∑ h, a h = k) ∧ (∑ h, b h = k) then
    (∏ h, Nat.choose (H (i, h)).toNat (a h)) * (∏ h, Nat.choose (H (j, h)).toNat (b h))
  else 0

theorem guardedProfileNumerator_zero_of_sum_ne {H : (Fin p × Fin c) → Int}
    {i j : Fin p} {k : Nat} {a b : Fin c → Nat}
    (h : ¬(∑ h, a h = k ∧ ∑ h, b h = k)) :
    guardedProfileNumerator H i j k a b = 0 := by
  rw [guardedProfileNumerator, if_neg h]

/-- The guarded numerator equals the number of profile-exact `(u, v)` pick
    pairs (independence of the two piles). -/
theorem pickProfileFamily_card_eq_guarded (A : Allocation N p n) (i j : Fin p) (k : Nat)
    (a b : Fin c → Nat) :
    (pickProfileFamily color A i k a).card * (pickProfileFamily color A j k b).card =
      guardedProfileNumerator (signedHist color A) i j k a b := by
  by_cases h : (∑ h, a h = k) ∧ (∑ h, b h = k)
  · rw [guardedProfileNumerator, if_pos h, pickProfileFamily_card A i k a h.1,
      pickProfileFamily_card A j k b h.2]
    have hi : ∀ hh : Fin c,
        ((signedHist color A) (i, hh)).toNat =
          ((pileCard A i).filter (fun x => color x = hh)).card := by
      intro hh
      rw [signedHist_toNat_eq_ownerHist A i hh, ownerHist_eq]
    have hj : ∀ hh : Fin c,
        ((signedHist color A) (j, hh)).toNat =
          ((pileCard A j).filter (fun x => color x = hh)).card := by
      intro hh
      rw [signedHist_toNat_eq_ownerHist A j hh, ownerHist_eq]
    simp only [hi, hj]
  · have hcase : (¬(∑ j, a j = k)) ∨ (¬(∑ j, b j = k)) := by
      by_contra hcontra
      push_neg at hcontra
      exact h ⟨hcontra.1, hcontra.2⟩
    rw [guardedProfileNumerator, if_neg h]
    rcases hcase with hsum_a | hsum_b
    · rw [pickProfileFamily_empty_of_sum_ne A i k hsum_a, Finset.card_empty, zero_mul]
    · rw [pickProfileFamily_empty_of_sum_ne A j k hsum_b, Finset.card_empty, mul_zero]


/-! ## The quotient-mass definition -/

/-- The filtered pick-pair set with destination table `T`. -/
noncomputable def destTableFiber (color : Fin N → Fin c) (A : Allocation N p n)
    (H T : (Fin p × Fin c) → Int) (i j : Fin p) (k : Nat) :
    Finset (Pick (n i) k × Pick (n j) k) :=
  (Finset.univ : Finset (Pick (n i) k × Pick (n j) k)).filter
    (fun z => profileUpdateH H i j (pickProfile color A i k z.1) (pickProfile color A j k z.2) = T)

/-- The exact fixed-pair histogram quotient mass of destination table `T`
    (arbitrary piles, arbitrary colors): the number of pick pairs whose
    destination table is `T`, divided by the two-pile denominator
    `choose (n i) k * choose (n j) k`. -/
noncomputable def fixedPairQuotientMass (color : Fin N → Fin c) (A : Allocation N p n)
    (H T : (Fin p × Fin c) → Int) (i j : Fin p) (k : Nat) : Rat :=
  (destTableFiber color A H T i j k).card / ((Nat.choose (n i) k * Nat.choose (n j) k : Nat) : Rat)

/-- The fiber of a profile pair `(a, b)` in the `T`-filtered univ: exactly
    the product of the two profile families. -/
theorem destTableFiber_filter_card
    (color : Fin N → Fin c) (A : Allocation N p n) (i j : Fin p) (k : Nat)
    (H T : (Fin p × Fin c) → Int) (a b : Fin c → Nat)
    (hT : profileUpdateH H i j a b = T) :
    ((destTableFiber color A H T i j k).filter
      (fun z => (pickProfile color A i k z.1, pickProfile color A j k z.2) = (a, b))).card =
      (pickProfileFamily color A i k a).card * (pickProfileFamily color A j k b).card := by
  classical
  have h : (destTableFiber color A H T i j k).filter
      (fun z => (pickProfile color A i k z.1, pickProfile color A j k z.2) = (a, b))
      = (pickProfileFamily color A i k a).product (pickProfileFamily color A j k b) := by
    ext ab
    rcases ab with ⟨u, v⟩
    simp only [destTableFiber, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.product_eq_sprod, Finset.mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨_h_T, huv, hv⟩
      have hu' : u ∈ pickProfileFamily color A i k a := by
        rw [pickProfileFamily, Finset.mem_filter]
        exact ⟨Finset.mem_univ u, fun j => congrFun huv j⟩
      have hv' : v ∈ pickProfileFamily color A j k b := by
        rw [pickProfileFamily, Finset.mem_filter]
        exact ⟨Finset.mem_univ v, fun j => congrFun hv j⟩
      exact ⟨hu', hv'⟩
    · rintro ⟨hu', hv'⟩
      rw [pickProfileFamily, Finset.mem_filter] at hu' hv'
      have hu_eq : pickProfile color A i k u = a := funext (fun j => hu'.2 j)
      have hv_eq : pickProfile color A j k v = b := funext (fun j => hv'.2 j)
      exact ⟨by rw [hu_eq, hv_eq]; exact hT, hu_eq, hv_eq⟩
  rw [h, Finset.product_eq_sprod, Finset.card_product]

/-- Summing the `(a, b)`-profile fibers over their disjoint union gives the
    numerator of the quotient mass: the number of pick pairs landing on `T`. -/
theorem card_destinationTable_eq_sum_image
    (color : Fin N → Fin c) (A : Allocation N p n) (i j : Fin p) (k : Nat)
    (H T : (Fin p × Fin c) → Int) :
    (destTableFiber color A H T i j k).card =
      ∑ ab ∈ (destTableFiber color A H T i j k).image
          (fun z => (pickProfile color A i k z.1, pickProfile color A j k z.2)),
        (pickProfileFamily color A i k ab.1).card * (pickProfileFamily color A j k ab.2).card := by
  classical
  have hfiber : ∀ ab : (Fin c → Nat) × (Fin c → Nat),
      ab ∈ (destTableFiber color A H T i j k).image
          (fun z => (pickProfile color A i k z.1, pickProfile color A j k z.2)) →
      ((destTableFiber color A H T i j k).filter
        (fun z => (pickProfile color A i k z.1, pickProfile color A j k z.2) = ab)).card =
        (pickProfileFamily color A i k ab.1).card * (pickProfileFamily color A j k ab.2).card := by
    intro ab hab
    rw [Finset.mem_image] at hab
    obtain ⟨z0, hz0, hprof⟩ := hab
    simp only [destTableFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hz0
    have himage : profileUpdateH H i j ab.1 ab.2 = T := by
      have huv1 : pickProfile color A i k z0.1 = ab.1 := congrArg Prod.fst hprof
      have huv2 : pickProfile color A j k z0.2 = ab.2 := congrArg Prod.snd hprof
      rw [huv1, huv2] at hz0
      exact hz0
    exact destTableFiber_filter_card color A i j k H T ab.1 ab.2 himage
  have hcard := Finset.card_eq_sum_card_image
      (fun z => (pickProfile color A i k z.1, pickProfile color A j k z.2))
      (destTableFiber color A H T i j k)
  rw [hcard]
  refine Finset.sum_congr rfl fun ab hab ↦ hfiber ab hab

/-- **The quotient-mass identification.**  The exact fixed-pair histogram
    quotient mass of destination table `T` — the number of pick pairs whose
    destination table is `T`, divided by the two-pile denominator — equals the
    guarded product-of-binomial sum over the outgoing profiles whose profile
    update lands exactly on `T`, divided by the same denominator. -/
theorem fixedPairQuotientMass_eq_guardedNumeratorSum
    (color : Fin N → Fin c) (A : Allocation N p n) (i j : Fin p) (k : Nat)
    (H T : (Fin p × Fin c) → Int) :
    fixedPairQuotientMass color A H T i j k =
      (∑ ab ∈ (destTableFiber color A H T i j k).image
          (fun z => (pickProfile color A i k z.1, pickProfile color A j k z.2)),
        guardedProfileNumerator (signedHist color A) i j k ab.1 ab.2)
      / ((Nat.choose (n i) k * Nat.choose (n j) k : Nat) : Rat) := by
  classical
  rw [fixedPairQuotientMass, card_destinationTable_eq_sum_image]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro ab _
  exact pickProfileFamily_card_eq_guarded A i j k ab.1 ab.2

/-! ## The bijection: range points with table `T` ↔ pick pairs with update `T` -/

/-- The number of range points (exchanged allocations) whose destination
    histogram is `T` equals the number of pick pairs whose profile update is
    `T` — the table-restricted uniform-range bijection. -/
theorem tableRestrictedRange_card
    (color : Fin N → Fin c) (A : Allocation N p n) (i j : Fin p) (k : Nat)
    (hij : i ≠ j) (T) :
    Fintype.card {B : Allocation N p n // signedHist color B = T ∧
        ∃ z : Pick (n i) k × Pick (n j) k, fixedPairAlloc A i j k hij z = B} =
      (destTableFiber color A (signedHist color A) T i j k).card := by
  let f : {z : Pick (n i) k × Pick (n j) k //
      profileUpdateH (signedHist color A) i j (pickProfile color A i k z.1) (pickProfile color A j k z.2) = T} →
      {B : Allocation N p n // signedHist color B = T ∧
        ∃ z : Pick (n i) k × Pick (n j) k, fixedPairAlloc A i j k hij z = B} :=
    fun z => ⟨fixedPairAlloc A i j k hij z.1,
      by rw [fixedPairAlloc_signedHist_eq_update A i j k hij z.1]; exact z.2, ⟨z.1, rfl⟩⟩
  have hInj : Function.Injective f := by
    intro z w h
    exact Subtype.ext (fixedPairAlloc_injective A i j k hij (Subtype.ext_iff.mp h))
  have hSurj : Function.Surjective f := by
    intro B
    obtain ⟨hz_T, hz_ex⟩ := B.2
    obtain ⟨z, hz⟩ := hz_ex
    have hzT : profileUpdateH (signedHist color A) i j (pickProfile color A i k z.1) (pickProfile color A j k z.2) = T := by
      rw [← hz] at hz_T
      rw [fixedPairAlloc_signedHist_eq_update A i j k hij z] at hz_T
      exact hz_T
    exact ⟨⟨z, hzT⟩, Subtype.ext hz⟩
  have hc : Fintype.card {z : Pick (n i) k × Pick (n j) k //
      profileUpdateH (signedHist color A) i j (pickProfile color A i k z.1) (pickProfile color A j k z.2) = T} =
      Fintype.card {B : Allocation N p n // signedHist color B = T ∧
        ∃ z : Pick (n i) k × Pick (n j) k, fixedPairAlloc A i j k hij z = B} :=
    Fintype.card_congr (Equiv.ofBijective f ⟨hInj, hSurj⟩)
  rw [← hc, Fintype.card_subtype]
  rfl

/-- **The quotient mass is the kernel mass over the destination table.**
    The exact fixed-pair histogram quotient mass of destination table `T`
    equals the sum of the kernel's mass over every range point whose
    destination histogram is `T` (the "actual quotient mass"). -/
theorem fixedPairQuotientMass_eq_kernelMassSum
    (color : Fin N → Fin c) (A : Allocation N p n) (i j : Fin p) (k : Nat) (hij : i ≠ j)
    (hki : k ≤ n i) (hkj : k ≤ n j) (T) :
    fixedPairQuotientMass color A (signedHist color A) T i j k =
      ∑ B : {B : Allocation N p n // signedHist color B = T ∧
        ∃ z : Pick (n i) k × Pick (n j) k, fixedPairAlloc A i j k hij z = B},
        Dist.mass (fixedPairKernel A i j k hij hki hkj) B.1 := by
  classical
  have hmass : ∀ B : {B : Allocation N p n // signedHist color B = T ∧
      ∃ z : Pick (n i) k × Pick (n j) k, fixedPairAlloc A i j k hij z = B},
      Dist.mass (fixedPairKernel A i j k hij hki hkj) B.1 =
        ((Nat.choose (n i) k * Nat.choose (n j) k : Nat) : Rat)⁻¹ := by
    intro B
    simp only [fixedPairKernel_mass_choose A i j k hij hki hkj B.1, ite_eq_left B.2.2]
    simp [Nat.cast_mul]
  have hnz : (↑((n i).choose k * (n j).choose k : Nat) : Rat) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.ne_of_gt (Nat.choose_pos hki)) (Nat.ne_of_gt (Nat.choose_pos hkj)))
  rw [fixedPairQuotientMass,
    show (destTableFiber color A (signedHist color A) T i j k).card =
      Fintype.card {B : Allocation N p n // signedHist color B = T ∧
        ∃ z : Pick (n i) k × Pick (n j) k, fixedPairAlloc A i j k hij z = B} from
      (tableRestrictedRange_card color A i j k hij T).symm]
  simp only [hmass]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]

end FiniteDeck
end Shufflemath