module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Boundary blocks of a label array (§4.1, L5 quantitative projection)

The deterministic combinatorics the L5 quantitative bound (guide §4) is built on.
For an array of labels `ell : Fin n → Fin a`, the **boundary block** is the set of
original positions whose label straddles the k-th sorted slot — the crossing label
`j` is the unique label with `L(j) < k < L(j) + E(j)`, where `L(j) = #{i | ell i < j}`
and `E(j) = #{i | ell i = j}`.

Deliverables (all deterministic, no dependent list deletion):

* `boundaryBlock` — the original positions in the crossing block (a `Finset`);
* `boundaryBlock_mem` — membership iff the boundary predicate;
* `boundaryLabel_unique` — at most one label satisfies the boundary predicate;
* `boundaryBlock_same_label` / `boundaryBlock_eq_filter_of_nonempty` —
  when nonempty the block is exactly the position fiber of the unique boundary label;
* `boundaryBlock_empty_iff` — empty iff no label satisfies the predicate;
* `restBelowCount` / `restLeCount` — the restricted (`erase i`) weak and strict
  label counts;
* `statistic_exists_unique` — exactly one label is the k-th smallest label of the
  array restricted to the remaining coordinates (the k-th statistic), for `0 < k ≤ n - 1`;
* `boundaryBlock_mem_iff_statistic` — the key equivalence:
  `i ∈ boundaryBlock ell k` iff `ell i` is the k-th statistic of the restriction
  to the remaining coordinates (`restBelowCount i (ell i) < k ≤ restLeCount i (ell i)`).

The expectation identity (§4.2) and the TV bound (§4.3) are **not** in this module;
they are the next slice (L5 quantitative, §4.2–§4.3) and are deliberately left open.
-/

namespace Shufflemath.FiniteDeck

variable {n a : Nat} (ell : Fin n → Fin a)

/-! ## Counts over the whole array -/

/-- Number of positions with label strictly below `j`. -/
noncomputable def labelBelowCount (j : Fin a) : Nat :=
  ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val < (j).val).card

/-- Number of positions with label equal to `j`. -/
noncomputable def labelEqCount (j : Fin a) : Nat :=
  ((Finset.univ : Finset (Fin n)).filter fun i => ell i = j).card

/-- Number of positions with label at most `j`. -/
noncomputable def labelLeCount (j : Fin a) : Nat :=
  labelBelowCount ell j + labelEqCount ell j

/-- The weak label count over the whole array is the filter of `≤ j`. -/
theorem labelLeCount_eq_filter (j : Fin a) :
    labelLeCount ell j =
      ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val ≤ (j).val).card := by
  have hunion : (Finset.univ : Finset (Fin n)).filter (fun i => (ell i).val ≤ (j).val) =
      (Finset.univ.filter fun i => (ell i).val < (j).val) ∪
        (Finset.univ.filter fun i => ell i = j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
    constructor
    · intro h
      by_cases h' : (ell i).val = (j).val
      · exact Or.inr (Fin.ext h')
      · exact Or.inl (by omega)
    · rintro (h | h)
      · exact Nat.le_of_lt h
      · rw [h]
  have hdisj : Disjoint
      (Finset.univ.filter fun i => (ell i).val < (j).val)
      (Finset.univ.filter fun i => ell i = j) := by
    rw [Finset.disjoint_left]
    intro i hi hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hx
    have h3 : (ell i).val = (j).val := by rw [hx]
    omega
  have hnd : ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val ≤ (j).val).card =
      labelBelowCount ell j + labelEqCount ell j := by
    rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj]
    rfl
  exact hnd.symm

/-- `≤ j₁`-labeled positions are all `< j₂`-labeled when `j₁ < j₂`: the weak
    count at `j₁` is at most the strict count at `j₂`. -/
theorem le_labelBelowCount_of_lt {j₁ j₂ : Fin a} (hj : (j₁).val < (j₂).val) :
    labelLeCount ell j₁ ≤ labelBelowCount ell j₂ := by
  have hsub : (Finset.univ.filter fun i => (ell i).val ≤ (j₁).val) ⊆
      (Finset.univ.filter fun i => (ell i).val < (j₂).val) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_le_of_lt hi hj
  have hnd := Finset.card_le_card hsub
  rw [← labelLeCount_eq_filter] at hnd
  exact hnd

/-! ## Counts over the restriction to the remaining coordinates -/

/-- Number of *remaining* positions (all but `i`) with label strictly below `j`. -/
noncomputable def restBelowCount (i : Fin n) (j : Fin a) : Nat :=
  (((Finset.univ : Finset (Fin n)).erase i).filter fun x => (ell x).val < (j).val).card

/-- Number of *remaining* positions with label at most `j` — the weak count. -/
noncomputable def restLeCount (i : Fin n) (j : Fin a) : Nat :=
  (((Finset.univ : Finset (Fin n)).erase i).filter fun x => (ell x).val ≤ (j).val).card

theorem restBelowCount_eq (i : Fin n) (j : Fin a) :
    restBelowCount ell i j =
      if (ell i).val < (j).val then labelBelowCount ell j - 1
      else labelBelowCount ell j := by
  rw [restBelowCount, Finset.filter_erase]
  by_cases hi : i ∈ (Finset.univ.filter fun x => (ell x).val < (j).val)
  · rw [Finset.card_erase_of_mem hi]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [ite_eq_left hi]
    rfl
  · rw [Finset.erase_eq_of_notMem hi]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [ite_eq_right hi]
    rfl

theorem restLeCount_eq (i : Fin n) (j : Fin a) :
    restLeCount ell i j =
      if (ell i).val ≤ (j).val then labelLeCount ell j - 1
      else labelLeCount ell j := by
  rw [restLeCount, Finset.filter_erase]
  by_cases hi : i ∈ (Finset.univ.filter fun x => (ell x).val ≤ (j).val)
  · rw [Finset.card_erase_of_mem hi]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [ite_eq_left hi, ← labelLeCount_eq_filter]
  · rw [Finset.erase_eq_of_notMem hi]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [ite_eq_right hi, ← labelLeCount_eq_filter]

/-! ## The boundary block -/

/-- The boundary block of the label array at cut `k`: the positions whose label
    satisfies the boundary predicate `L(ell i) < k < L(ell i) + E(ell i)`. -/
noncomputable def boundaryBlock (k : Nat) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun i =>
    labelBelowCount ell (ell i) < k ∧ k < labelBelowCount ell (ell i) + labelEqCount ell (ell i)

/-- Membership in the boundary block is exactly the boundary predicate. -/
theorem boundaryBlock_mem (k : Nat) (i : Fin n) :
    i ∈ boundaryBlock ell k ↔
      labelBelowCount ell (ell i) < k ∧ k < labelBelowCount ell (ell i) + labelEqCount ell (ell i) := by
  simp only [boundaryBlock, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The boundary predicate is satisfied by at most one label. -/
theorem boundaryLabel_unique {k : Nat} {j₁ j₂ : Fin a}
    (h1 : labelBelowCount ell j₁ < k ∧ k < labelBelowCount ell j₁ + labelEqCount ell j₁)
    (h2 : labelBelowCount ell j₂ < k ∧ k < labelBelowCount ell j₂ + labelEqCount ell j₂) :
    j₁ = j₂ := by
  by_cases h12 : (j₁).val < (j₂).val
  · have hle := le_labelBelowCount_of_lt ell h12
    rw [labelLeCount] at hle
    omega
  · by_cases h21 : (j₂).val < (j₁).val
    · have hle := le_labelBelowCount_of_lt ell h21
      rw [labelLeCount] at hle
      omega
    · exact Fin.ext (by omega : (j₁).val = (j₂).val)

/-- All members of the boundary block share one label (the unique boundary label). -/
theorem boundaryBlock_same_label (k : Nat) {i j : Fin n}
    (h1 : i ∈ boundaryBlock ell k) (h2 : j ∈ boundaryBlock ell k) :
    ell i = ell j := by
  have hp1 := boundaryBlock_mem ell k i |>.mp h1
  have hp2 := boundaryBlock_mem ell k j |>.mp h2
  exact boundaryLabel_unique ell hp1 hp2

/-- When nonempty, the boundary block equals the position fiber of its unique
    label — the full `j`-label block, no partial prefix of it. -/
theorem boundaryBlock_eq_filter_of_nonempty (k : Nat)
    (h : (boundaryBlock ell k).Nonempty) :
    ∃ j : Fin a, boundaryBlock ell k =
      (Finset.univ : Finset (Fin n)).filter fun i => ell i = j := by
  obtain ⟨i, hi⟩ := h
  refine ⟨ell i, ?_⟩
  ext x
  constructor
  · intro hx
    have heq : ell x = ell i := boundaryBlock_same_label ell k hx hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact heq
  · intro hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hpred : labelBelowCount ell (ell i) < k ∧
        k < labelBelowCount ell (ell i) + labelEqCount ell (ell i) :=
      boundaryBlock_mem ell k i |>.mp hi
    simp only [boundaryBlock, Finset.mem_filter, Finset.mem_univ, true_and] at ⊢
    rw [hx]
    exact hpred

/-- The empty characterization: the boundary block is empty iff no label
    satisfies the boundary predicate. -/
theorem boundaryBlock_empty_iff {k : Nat} :
    (boundaryBlock ell k) = ∅ ↔
      ∀ j : Fin a, ¬(labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j) := by
  constructor
  · intro h j hj
    have hE : 0 < labelEqCount ell j := by omega
    rw [labelEqCount] at hE
    have hexists : ∃ i, i ∈ (Finset.univ.filter fun i => ell i = j) := Finset.card_pos.mp hE
    obtain ⟨i, hi⟩ := hexists
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hmem : i ∈ boundaryBlock ell k := by
      rw [boundaryBlock_mem ell k i, hi]
      exact hj
    rw [h] at hmem
    simp at hmem
  · intro h
    ext x
    constructor
    · intro hx
      simp only [boundaryBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact (h (ell x) hx).elim
    · intro hx
      exact absurd hx (by simp)

/-- The cardinality of the boundary block (when nonempty): it is the size of the
    boundary label's position fiber. -/
theorem boundaryBlock_card_of_nonempty (k : Nat)
    (h : (boundaryBlock ell k).Nonempty) :
    ∃ j : Fin a, (boundaryBlock ell k).card = labelEqCount ell j := by
  obtain ⟨j, hj⟩ := boundaryBlock_eq_filter_of_nonempty ell k h
  exact ⟨j, by
    rw [hj]
    rfl⟩

/-! ## The k-th statistic of the restriction -/

/-- The boundary block membership is exactly the restriction-statistic
    characterization: `i ∈ boundaryBlock ell k` iff `ell i` is the k-th
    smallest label of the array restricted to the remaining coordinates. -/
theorem boundaryBlock_mem_iff_statistic (i : Fin n) (k : Nat) :
    i ∈ boundaryBlock ell k ↔
      restBelowCount ell i (ell i) < k ∧ k ≤ restLeCount ell i (ell i) := by
  have hLB : restBelowCount ell i (ell i) = labelBelowCount ell (ell i) := by
    rw [restBelowCount_eq, ite_eq_right (lt_irrefl _)]
  have hLR : restLeCount ell i (ell i) =
      labelBelowCount ell (ell i) + labelEqCount ell (ell i) - 1 := by
    rw [restLeCount_eq, ite_eq_left (le_refl _), labelLeCount]
  rw [boundaryBlock_mem ell k i, hLB, hLR]
  constructor
  · intro h
    exact ⟨h.1, by omega⟩
  · intro h
    exact ⟨h.1, by omega⟩

/-- Exactly one label is the k-th smallest label of the restriction to the
    remaining coordinates, for `0 < k ≤ n - 1` and `0 < a`: the k-th statistic.

    Existence: the weak count at the top label is `n - 1 ≥ k`, so the filtered set
    `{j | restLeCount i j ≥ k}` is nonempty; take its minimum — its below count is
    `< k`, using the predecessor argument (the predecessor label has weak count < k,
    so its below count does too — and `restBelowCount j* = restLeCount (pred j*)`).
    Uniqueness: two labels satisfying the characterization would give
    `restLeCount j₁ ≤ restBelowCount j₂` (all positions with label ≤ j₁ have
    label < j₂) and `restBelowCount j₁ < k ≤ restLeCount j₁`, a contradiction. -/
theorem statistic_exists_unique (i : Fin n) (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ n - 1) (ha : 0 < a) :
    ∃! j : Fin a, restBelowCount ell i j < k ∧ k ≤ restLeCount ell i j := by
  -- uniqueness
  have huniq : ∀ j₁ j₂ : Fin a,
      restBelowCount ell i j₁ < k ∧ k ≤ restLeCount ell i j₁ →
      restBelowCount ell i j₂ < k ∧ k ≤ restLeCount ell i j₂ →
      j₁ = j₂ := by
    intro j₁ j₂ ⟨hL1, hW1⟩ ⟨hL2, hW2⟩
    by_cases hlt : (j₁).val < (j₂).val
    · by_contra hne
      have hsub : (((Finset.univ : Finset (Fin n)).erase i).filter fun x => (ell x).val ≤ (j₁).val) ⊆
          (((Finset.univ : Finset (Fin n)).erase i).filter fun x => (ell x).val < (j₂).val) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ] at hx ⊢
        exact ⟨hx.1, lt_of_le_of_lt hx.2 hlt⟩
      have hle := Finset.card_le_card hsub
      have hLE : restLeCount ell i j₁ ≤ restBelowCount ell i j₂ := hle
      omega
    · by_cases hlt2 : (j₂).val < (j₁).val
      · by_contra hne
        have hsub : (((Finset.univ : Finset (Fin n)).erase i).filter fun x => (ell x).val ≤ (j₂).val) ⊆
            (((Finset.univ : Finset (Fin n)).erase i).filter fun x => (ell x).val < (j₁).val) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ] at hx ⊢
          exact ⟨hx.1, lt_of_le_of_lt hx.2 hlt2⟩
        have hle := Finset.card_le_card hsub
        have hLE : restLeCount ell i j₂ ≤ restBelowCount ell i j₁ := hle
        omega
      · exact Fin.ext (by omega : (j₁).val = (j₂).val)
  -- existence
  have hn1 : 1 ≤ n := by omega
  have htop_weak : k ≤ restLeCount ell i ⟨a - 1, Nat.sub_one_lt (by omega : a ≠ 0)⟩ := by
    have hfilter : ((Finset.univ : Finset (Fin n)).erase i).filter
        (fun x => (ell x).val ≤ (⟨a - 1, Nat.sub_one_lt (by omega : a ≠ 0)⟩ : Fin a).val) =
        (Finset.univ : Finset (Fin n)).erase i := by
      apply Finset.filter_true_of_mem
      intro x _
      have hlt : (ell x).val < a := (ell x).isLt
      have htop : (⟨a - 1, Nat.sub_one_lt (by omega : a ≠ 0)⟩ : Fin a).val = a - 1 := rfl
      rw [htop]
      omega
    have hcard : ((Finset.univ : Finset (Fin n)).erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i : i ∈ (Finset.univ : Finset (Fin n))),
        Finset.card_univ, Fintype.card_fin]
    rw [restLeCount, hfilter, hcard]
    exact hk2
  let S := (Finset.univ : Finset (Fin a)).filter fun j => k ≤ restLeCount ell i j
  have hS_nonempty : S.Nonempty := by
    refine ⟨⟨a - 1, Nat.sub_one_lt (by omega : a ≠ 0)⟩, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact htop_weak
  let jstar := S.min' hS_nonempty
  have hstar_mem := S.min'_mem hS_nonempty
  have hstar_weak : k ≤ restLeCount ell i jstar := by
    have h := Finset.mem_filter.mp hstar_mem
    exact h.2
  have hstar_below : restBelowCount ell i jstar < k := by
    by_cases hz : (jstar : Fin a).val = 0
    · have hzero : ((Finset.univ : Finset (Fin n)).erase i).filter
          (fun x => (ell x).val < (jstar : Fin a).val) = ∅ := by
        apply Finset.filter_false_of_mem
        intro x _
        rw [hz]
        simp
      rw [restBelowCount, hzero, Finset.card_empty]
      exact Nat.lt_of_lt_of_le hk1 (by omega)
    · have hpred_lt : 0 < (jstar : Fin a).val := by omega
      have hpred_not_in : (⟨(jstar : Fin a).val - 1, by omega⟩ : Fin a) ∉ S := by
        intro hmem
        have hle := Finset.min'_le S _ hmem
        -- pred < jstar by val comparison; contradicts jstar ≤ pred
        have hps : (⟨(jstar : Fin a).val - 1, by omega⟩ : Fin a) < jstar := by
          show (⟨(jstar : Fin a).val - 1, by omega⟩ : Fin a).val < (jstar : Fin a).val
          rw [show (⟨(jstar : Fin a).val - 1, by omega⟩ : Fin a).val = (jstar : Fin a).val - 1 from rfl]
          omega
        omega
      have hpred_weak : restLeCount ell i ⟨(jstar : Fin a).val - 1, by omega⟩ < k := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpred_not_in
        push Not at hpred_not_in
        exact hpred_not_in
      have hbelow_eq : restBelowCount ell i jstar =
          restLeCount ell i ⟨(jstar : Fin a).val - 1, by omega⟩ := by
        have hstep : ∀ v : Nat, v < (jstar : Fin a).val ↔ v ≤ (jstar : Fin a).val - 1 := by
          intro v
          have hz : 0 < (jstar : Fin a).val := by omega
          omega
        have hsets : (((Finset.univ : Finset (Fin n)).erase i).filter fun x => (ell x).val < (jstar : Fin a).val) =
            (((Finset.univ : Finset (Fin n)).erase i).filter fun x => (ell x).val ≤ (jstar : Fin a).val - 1) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_filter]
          constructor
          · intro hx
            exact ⟨hx.1, (hstep _).mp hx.2⟩
          · intro hx
            exact ⟨hx.1, (hstep _).mpr hx.2⟩
        rw [restBelowCount, hsets, restLeCount]
      rw [hbelow_eq]
      exact hpred_weak
  refine ⟨jstar, ⟨hstar_below, hstar_weak⟩, fun j hj =>
    huniq jstar j ⟨hstar_below, hstar_weak⟩ hj |>.symm⟩

end Shufflemath.FiniteDeck
