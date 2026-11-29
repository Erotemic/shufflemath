module

public import Mathlib.Tactic
public import Shufflemath.FiniteDeck.BoundaryBlock

@[expose] public section

/-!
# Boundary-block expectation (§4.2, L5 quantitative projection)

For fixed coordinate `i`, the event `i ∈ boundaryBlock ell k` is equivalent to the
`i`-th card's label being the unique k-th statistic of the restriction to the
remaining coordinates (`boundaryBlock_mem_iff_statistic` + `statistic_exists_unique`).
Hence the fiber {ell | i ∈ boundaryBlock ell k} is in bijection with the restriction
arrays (`boundaryFiberEquiv`), its cardinality is `a ^ (n - 1)`, and the fair
(uniform) expected block size is `n / a` (`expectedBlockCard_fair`). For independent
biased labels the event probability is at most `pmax` and the expectation is at most
`n * pmax` (`biasedEvent_le_pmax`, `expectedBlockCard_biased`) — the bounds the §4.3
coupling integrates against.
-/

namespace Shufflemath.FiniteDeck

/-- The full array built from a restriction, with the given label at `i`. -/
def fullFromRest {n a : Nat} (i : Fin n) (rest : {j : Fin n // j ≠ i} → Fin a) (stat : Fin a) : Fin n → Fin a :=
  fun j => if h : j = i then stat else rest ⟨j, h⟩

/-- The dummy full array built from a restriction; the value at `i` is never counted. -/
noncomputable def dummyFromRest {n a : Nat} (i : Fin n) (ha : 0 < a) (rest : {j : Fin n // j ≠ i} → Fin a) : Fin n → Fin a :=
  fullFromRest i rest ⟨0, ha⟩

/-- The k-th statistic of the restriction, witnessed through the dummy full array. -/
noncomputable def statOfRest {n a : Nat} (i : Fin n) (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ n - 1) (ha : 0 < a)
    (rest : {j : Fin n // j ≠ i} → Fin a) : Fin a :=
  (statistic_exists_unique (dummyFromRest i ha rest) i k hk1 hk2 ha).choose

lemma statOfRest_spec {n a : Nat} (i : Fin n) (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ n - 1) (ha : 0 < a)
    (rest : {j : Fin n // j ≠ i} → Fin a) :
    restBelowCount (dummyFromRest i ha rest) i (statOfRest i k hk1 hk2 ha rest) < k ∧
      k ≤ restLeCount (dummyFromRest i ha rest) i (statOfRest i k hk1 hk2 ha rest) :=
  (statistic_exists_unique (dummyFromRest i ha rest) i k hk1 hk2 ha).choose_spec.1

lemma restBelowCount_fullFromRest {n a : Nat} (i : Fin n) (ha : 0 < a) (rest : {j : Fin n // j ≠ i} → Fin a)
    (stat : Fin a) (j : Fin a) :
    restBelowCount (fullFromRest i rest stat) i j =
      restBelowCount (dummyFromRest i ha rest) i j := by
  have heq : ∀ x : Fin n, x ≠ i → ((fullFromRest i rest stat) x) = ((dummyFromRest i ha rest) x) := by
    intro x hx
    simp only [fullFromRest, dummyFromRest, dite_eq_right hx]
  have hfilters : ((Finset.univ : Finset (Fin n)).erase i).filter fun x => ((fullFromRest i rest stat) x).val < (j).val =
      ((Finset.univ : Finset (Fin n)).erase i).filter fun x => ((dummyFromRest i ha rest) x).val < (j).val := by
    apply Finset.filter_congr
    intro x hx
    have hx' : x ≠ i := by
      simp only [Finset.mem_erase, Finset.mem_univ] at hx
      exact hx.1
    rw [heq x hx']
  rw [restBelowCount, restBelowCount, hfilters]

lemma restLeCount_fullFromRest {n a : Nat} (i : Fin n) (ha : 0 < a) (rest : {j : Fin n // j ≠ i} → Fin a)
    (stat : Fin a) (j : Fin a) :
    restLeCount (fullFromRest i rest stat) i j =
      restLeCount (dummyFromRest i ha rest) i j := by
  have heq : ∀ x : Fin n, x ≠ i → ((fullFromRest i rest stat) x) = ((dummyFromRest i ha rest) x) := by
    intro x hx
    simp only [fullFromRest, dummyFromRest, dite_eq_right hx]
  have hfilters : ((Finset.univ : Finset (Fin n)).erase i).filter fun x => ((fullFromRest i rest stat) x).val ≤ (j).val =
      ((Finset.univ : Finset (Fin n)).erase i).filter fun x => ((dummyFromRest i ha rest) x).val ≤ (j).val := by
    apply Finset.filter_congr
    intro x hx
    have hx' : x ≠ i := by
      simp only [Finset.mem_erase, Finset.mem_univ] at hx
      exact hx.1
    rw [heq x hx']
  rw [restLeCount, restLeCount, hfilters]

lemma statOfRest_fullFromRest_spec {n a : Nat} (i : Fin n) (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ n - 1) (ha : 0 < a)
    (rest : {j : Fin n // j ≠ i} → Fin a) :
    restBelowCount (fullFromRest i rest (statOfRest i k hk1 hk2 ha rest)) i (statOfRest i k hk1 hk2 ha rest) < k ∧
      k ≤ restLeCount (fullFromRest i rest (statOfRest i k hk1 hk2 ha rest)) i (statOfRest i k hk1 hk2 ha rest) := by
  rw [restBelowCount_fullFromRest, restLeCount_fullFromRest]
  exact statOfRest_spec i k hk1 hk2 ha rest

theorem statOfRest_restriction_eq_val {n a : Nat} (i : Fin n) (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ n - 1) (ha : 0 < a)
    (ell : Fin n → Fin a) (h : i ∈ boundaryBlock ell k) :
    statOfRest i k hk1 hk2 ha (fun q => ell q.val) = ell i := by
  have heq : ∀ j : Fin a, restBelowCount (dummyFromRest i ha (fun q => ell q.val)) i j = restBelowCount ell i j := by
    intro j
    have hrw : ∀ x : Fin n, x ≠ i → ((dummyFromRest i ha (fun q => ell q.val)) x) = (ell x) := by
      intro x hx
      simp only [dummyFromRest, fullFromRest, dite_eq_right hx]
    have hfilters : ((Finset.univ : Finset (Fin n)).erase i).filter fun x => ((dummyFromRest i ha (fun q => ell q.val)) x).val < (j).val =
        ((Finset.univ : Finset (Fin n)).erase i).filter fun x => (ell x).val < (j).val := by
      apply Finset.filter_congr
      intro x hx
      have hx' : x ≠ i := by
        simp only [Finset.mem_erase, Finset.mem_univ] at hx
        exact hx.1
      rw [hrw x hx']
    rw [restBelowCount, restBelowCount, hfilters]
  have heq2 : ∀ j : Fin a, restLeCount (dummyFromRest i ha (fun q => ell q.val)) i j = restLeCount ell i j := by
    intro j
    have hrw : ∀ x : Fin n, x ≠ i → ((dummyFromRest i ha (fun q => ell q.val)) x) = (ell x) := by
      intro x hx
      simp only [dummyFromRest, fullFromRest, dite_eq_right hx]
    have hfilters : ((Finset.univ : Finset (Fin n)).erase i).filter fun x => ((dummyFromRest i ha (fun q => ell q.val)) x).val ≤ (j).val =
        ((Finset.univ : Finset (Fin n)).erase i).filter fun x => (ell x).val ≤ (j).val := by
      apply Finset.filter_congr
      intro x hx
      have hx' : x ≠ i := by
        simp only [Finset.mem_erase, Finset.mem_univ] at hx
        exact hx.1
      rw [hrw x hx']
    rw [restLeCount, restLeCount, hfilters]
  have hmem := boundaryBlock_mem_iff_statistic ell i k |>.mp h
  have hspec : restBelowCount (dummyFromRest i ha (fun q => ell q.val)) i (ell i) < k ∧
      k ≤ restLeCount (dummyFromRest i ha (fun q => ell q.val)) i (ell i) := by
    rw [heq, heq2]
    exact hmem
  exact (statistic_exists_unique (dummyFromRest i ha (fun q => ell q.val)) i k hk1 hk2 ha).unique
    (statOfRest_spec i k hk1 hk2 ha (fun q => ell q.val)) hspec

/-- The explicit fiber bijection: arrays with `i ∈ boundaryBlock` are determined by their
restriction, and are built back via `fullFromRest` at the k-th statistic of the restriction. -/
noncomputable def boundaryFiberEquiv {n a : Nat} (i : Fin n) (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ n - 1) (ha : 0 < a) :
    {ell : Fin n → Fin a // i ∈ boundaryBlock ell k} ≃ ({j : Fin n // j ≠ i} → Fin a) where
  toFun h := fun q => h.1 q.val
  invFun rest := ⟨fullFromRest i rest (statOfRest i k hk1 hk2 ha rest),
    have hstatval : (fullFromRest i rest (statOfRest i k hk1 hk2 ha rest)) i = statOfRest i k hk1 hk2 ha rest := by
      simp [fullFromRest]
    have hspec : restBelowCount (fullFromRest i rest (statOfRest i k hk1 hk2 ha rest)) i ((fullFromRest i rest (statOfRest i k hk1 hk2 ha rest)) i) < k ∧
        k ≤ restLeCount (fullFromRest i rest (statOfRest i k hk1 hk2 ha rest)) i ((fullFromRest i rest (statOfRest i k hk1 hk2 ha rest)) i) := by
      rw [hstatval]
      exact statOfRest_fullFromRest_spec i k hk1 hk2 ha rest
    (boundaryBlock_mem_iff_statistic (fullFromRest i rest (statOfRest i k hk1 hk2 ha rest)) i k).mpr hspec⟩
  left_inv h := by
    obtain ⟨ell, hmem⟩ := h
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · rw [hj]
      show fullFromRest i (fun q => ell q.val) (statOfRest i k hk1 hk2 ha (fun q => ell q.val)) i = ell i
      simp [fullFromRest]
      exact statOfRest_restriction_eq_val i k hk1 hk2 ha ell hmem
    · show fullFromRest i (fun q => ell q.val) (statOfRest i k hk1 hk2 ha (fun q => ell q.val)) j = ell j
      simp only [fullFromRest, dite_eq_right hj]
  right_inv rest := by
    funext q
    show (fullFromRest i rest (statOfRest i k hk1 hk2 ha rest)) q.val = rest q
    simp only [fullFromRest, dite_eq_right q.property]

/-- The boundary-block fiber has exactly `a ^ (n - 1)` elements. -/
theorem card_fiber_eq {n a : Nat} (i : Fin n) (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ n - 1) (ha : 0 < a) :
    Fintype.card {ell : Fin n → Fin a // i ∈ boundaryBlock ell k} = a ^ (n - 1) := by
  rw [Fintype.card_congr (boundaryFiberEquiv i k hk1 hk2 ha)]
  rw [Fintype.card_pi]
  have hsub : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    have h1 : Fintype.card {j : Fin n // j = i} = 1 := Fintype.card_subtype_eq i
    rw [Fintype.card_subtype_compl]
    rw [Fintype.card_fin, h1]
  rw [Finset.prod_const, Fintype.card_fin, Finset.card_univ, hsub]

/-- The fair probability that coordinate `i` lies in the boundary block is `1 / a`. -/
theorem uniform_prob_fiber_block {n a : Nat} (i : Fin n) (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ n - 1) (ha : 0 < a) :
    (Fintype.card {ell : Fin n → Fin a // i ∈ boundaryBlock ell k} : Rat) /
        (Fintype.card (Fin n → Fin a) : Rat) = (1 : Rat) / a := by
  have hn : 0 < n := by omega
  rw [card_fiber_eq i k hk1 hk2 ha, Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_pow, Nat.cast_pow]
  have htop : n = 1 + (n - 1) := by omega
  nth_rewrite 2 [htop]
  rw [pow_add, pow_one]
  field_simp

/-- The fair expectation of the boundary-block size is `n / a`. -/
theorem expectedBlockCard_fair {n a : Nat} (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ n - 1) (ha : 0 < a) :
    ∑ i : Fin n, (Fintype.card {ell : Fin n → Fin a // i ∈ boundaryBlock ell k} : Rat) /
        (Fintype.card (Fin n → Fin a) : Rat) = (n : Rat) / a := by
  have hper : ∀ i : Fin n, (Fintype.card {ell : Fin n → Fin a // i ∈ boundaryBlock ell k} : Rat) /
      (Fintype.card (Fin n → Fin a) : Rat) = (1 : Rat) / a :=
    fun i => uniform_prob_fiber_block i k hk1 hk2 ha
  rw [Finset.sum_congr rfl (fun i _ => hper i)]
  simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, div_eq_mul_inv]

/-- Factorization of the biased mass along `fullFromRest`: the value at `i` is the statistic,
the remaining coordinates are the restriction. -/
lemma biasedMass_fullFromRest (p : Fin a → Rat) (i : Fin n) (rest : {j : Fin n // j ≠ i} → Fin a) (stat : Fin a) :
    ∏ j : Fin n, p (fullFromRest i rest stat j) = p stat * ∏ q : {j : Fin n // j ≠ i}, p (rest q) := by
  have hsplit := Fintype.prod_eq_mul_prod_subtype_ne (fun j => p (fullFromRest i rest stat j)) i
  rw [hsplit]
  rw [show fullFromRest i rest stat i = stat from by simp [fullFromRest]]
  have hprod : ∏ q : {j : Fin n // j ≠ i}, p (fullFromRest i rest stat q.1) = ∏ q : {j : Fin n // j ≠ i}, p (rest q) := by
    refine Finset.prod_congr rfl ?_
    intro q _
    show p (fullFromRest i rest stat q.1) = p (rest q)
    congr 1
    simp only [fullFromRest, dite_eq_right q.property]
  rw [hprod]

/-- The total mass of the restriction (product-sum over the erased coordinates) is 1. -/
lemma restrictionTotal (p : Fin a → Rat) (hp_total : ∑ i, p i = 1)
    (i : Fin n) :
    ∑ rest : {j : Fin n // j ≠ i} → Fin a, ∏ q : {j : Fin n // j ≠ i}, p (rest q) = 1 := by
  have huniv : (Finset.univ : Finset ({j : Fin n // j ≠ i} → Fin a)) =
      Fintype.piFinset (fun _ : {j : Fin n // j ≠ i} ↦ Finset.univ) :=
    (Finset.eq_univ_of_forall fun rest ↦
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _).symm
  rw [huniv]
  rw [Finset.sum_prod_piFinset]
  simp [hp_total]

/-- The biased event sum over the fiber equals the sum over the restriction,
weighted by the statistic label's probability. -/
lemma biasedEvent_eq_restriction_sum (p : Fin a → Rat) (ha : 0 < a) (i : Fin n) (k : Nat)
    (hk1 : 0 < k) (hk2 : k ≤ n - 1) :
    ∑ h : {ell : Fin n → Fin a // i ∈ boundaryBlock ell k}, ∏ j : Fin n, p (h.1 j) =
      ∑ rest : {j : Fin n // j ≠ i} → Fin a, p (statOfRest i k hk1 hk2 ha rest) * ∏ q : {j : Fin n // j ≠ i}, p (rest q) := by
  have key : ∑ h : {ell : Fin n → Fin a // i ∈ boundaryBlock ell k}, ∏ j : Fin n, p (h.1 j) =
      ∑ rest : {j : Fin n // j ≠ i} → Fin a, ∏ j : Fin n, p (((boundaryFiberEquiv i k hk1 hk2 ha).symm rest).1 j) :=
    Fintype.sum_equiv (boundaryFiberEquiv i k hk1 hk2 ha) _ _ (fun h => by rw [Equiv.symm_apply_apply])
  rw [key]
  apply Finset.sum_congr rfl
  intro rest _
  show ∏ j : Fin n, p (((boundaryFiberEquiv i k hk1 hk2 ha).symm rest).1 j) =
    p (statOfRest i k hk1 hk2 ha rest) * ∏ q : {j : Fin n // j ≠ i}, p (rest q)
  rw [show ((boundaryFiberEquiv i k hk1 hk2 ha).symm rest).1 = fullFromRest i rest (statOfRest i k hk1 hk2 ha rest) from rfl]
  exact biasedMass_fullFromRest p i rest _

/-- The biased probability that coordinate `i` lies in the boundary block is at most `pmax`. -/
lemma biasedEvent_le_pmax (p : Fin a → Rat) (ha : 0 < a) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1)
    (pmax : Rat) (hpmax : ∀ j, p j ≤ pmax) (i : Fin n) (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ n - 1) :
    ∑ h : {ell : Fin n → Fin a // i ∈ boundaryBlock ell k}, ∏ j : Fin n, p (h.1 j) ≤ pmax := by
  rw [biasedEvent_eq_restriction_sum p ha i k hk1 hk2]
  calc ∑ rest : {j : Fin n // j ≠ i} → Fin a, p (statOfRest i k hk1 hk2 ha rest) * ∏ q : {j : Fin n // j ≠ i}, p (rest q)
      ≤ ∑ rest : {j : Fin n // j ≠ i} → Fin a, pmax * ∏ q : {j : Fin n // j ≠ i}, p (rest q) := by
        refine Finset.sum_le_sum fun rest _ => ?_
        exact mul_le_mul_of_nonneg_right (hpmax _)
          (by apply Finset.prod_nonneg; intro q _; exact hp_nonneg _)
    _ = pmax * ∑ rest : {j : Fin n // j ≠ i} → Fin a, ∏ q : {j : Fin n // j ≠ i}, p (rest q) :=
        (Finset.mul_sum Finset.univ (fun rest : {j : Fin n // j ≠ i} → Fin a => ∏ q : {j : Fin n // j ≠ i}, p (rest q)) pmax).symm
    _ = pmax := by
        rw [restrictionTotal p hp_total i, mul_one]

/-- The biased expectation of the boundary-block size is at most `n * pmax`. -/
theorem expectedBlockCard_biased (p : Fin a → Rat) (ha : 0 < a) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1)
    (pmax : Rat) (hpmax : ∀ j, p j ≤ pmax) (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ n - 1) :
    ∑ i : Fin n, ∑ h : {ell : Fin n → Fin a // i ∈ boundaryBlock ell k}, ∏ j : Fin n, p (h.1 j) ≤ (n : Rat) * pmax := by
  calc ∑ i : Fin n, ∑ h : {ell : Fin n → Fin a // i ∈ boundaryBlock ell k}, ∏ j : Fin n, p (h.1 j)
      ≤ ∑ i : Fin n, pmax := by
        refine Finset.sum_le_sum fun i _ => biasedEvent_le_pmax p ha hp_nonneg hp_total pmax hpmax i k hk1 hk2
    _ = (n : Rat) * pmax := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

end Shufflemath.FiniteDeck
