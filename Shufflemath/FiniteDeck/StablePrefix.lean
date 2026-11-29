module

public import Mathlib.Tactic
public import Shufflemath.GSRF42
public import Shufflemath.FiniteDeck.BoundaryBlock
public import Shufflemath.FiniteDeck.Gate6TieRank

@[expose] public section

namespace Shufflemath

open Shufflemath.FiniteDeck

/-!
## Stable-sort prefix — deterministic crossing-block facts

The deterministic content of the L5 quantitative projection's crossing-block
argument (guide §4.3): the stable-sort prefix `selectedPrefix n a hn k ell` is the
set of positions whose stable `(label, position)` rank is below `k`.

Facts:

* `rankVal_le_labelBelowCount` — a position whose label is strictly below `j`
  has rank at most `L(j)` (`L` = `labelBelowCount`);
* `rankVal_ge_labelLeCount` — a position whose label is strictly above `j`
  has rank at least `L(j) + E(j)` (`E` = `labelEqCount`);
* `selectedPrefix_of_label_lt` / `selectedPrefix_of_label_gt` — the
  boundary-block facts: crossing positions below `j` are all selected, positions
  above `j` are all excluded;
* `selectedPrefix_card` — the selected set has exactly `min k n` elements;
* `rankVal_eq_labelBelow_add_sameBelow` — the exact counting identity
  `rankVal i = L(ell i) + sameLabelBelowCount i`;
* `selectedPrefix_mem_iff` — the exact membership characterization.

The tie-break (`tieRank`) variant and the conditional disagreement expectation
are deliberately left to the next slice.
-/

variable {n a : Nat}

/-- The stable-sort prefix (the selected set at cut `k`): positions whose stable
    `(label, position)` rank value is below `k`. -/
noncomputable def selectedPrefix (n a : Nat) (_hn : 0 < n) (k : Nat) (ell : Fin n → Fin a) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => rankVal n a ell i < k)

/-- A position whose label is strictly below `j` has rank at most `L(j)`: every
    position strictly before it in the stable order has label at most its own. -/
theorem rankVal_le_labelBelowCount (ell : Fin n → Fin a) {j : Fin a} {i : Fin n}
    (hi : (ell i).val < (j).val) :
    rankVal n a ell i ≤ labelBelowCount ell j := by
  have hsub : keyBelow n a ell i ⊆
      (Finset.univ : Finset (Fin n)).filter (fun i' => (ell i').val < (j).val) := by
    intro x hx
    simp only [keyBelow, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (keyNat_lex n a ell x i).mp hx with h | ⟨heq, _⟩
    · exact lt_trans h hi
    · have h1 : (ell x).val = (ell i).val := heq
      rw [h1]
      exact hi
  exact Finset.card_le_card hsub

/-- A position whose label is strictly above `j` has rank at least `L(j) + E(j)`:
    every position with label at most `j` sorts strictly before it. -/
theorem rankVal_ge_labelLeCount (ell : Fin n → Fin a) {j : Fin a} {i : Fin n}
    (hi : (j).val < (ell i).val) :
    labelLeCount ell j ≤ rankVal n a ell i := by
  rw [labelLeCount_eq_filter ell j]
  have hsub : (Finset.univ : Finset (Fin n)).filter (fun i' => (ell i').val ≤ (j).val) ⊆
      keyBelow n a ell i := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [keyBelow, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : (ell x).val < (ell i).val := by
      have hxj : (ell x).val ≤ (j).val := hx
      have hji : (j).val < (ell i).val := hi
      omega
    exact (keyNat_lex n a ell x i).mpr (Or.inl hlt)

  exact Finset.card_le_card hsub

/-- **Below-selected.** A position whose label is strictly below the boundary
    label `j` (satisfying the boundary predicate) is selected. -/
theorem selectedPrefix_of_label_lt (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    {i : Fin n} (hi : (ell i).val < (j).val) :
    i ∈ selectedPrefix n a hn k ell := by
  simp only [selectedPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (rankVal_le_labelBelowCount ell hi).trans_lt hj.1

/-- **Above-excluded.** A position whose label is strictly above the boundary
    label `j` (satisfying the boundary predicate) is not selected. -/
theorem selectedPrefix_of_label_gt (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    {i : Fin n} (hi : (j).val < (ell i).val) :
    i ∉ selectedPrefix n a hn k ell := by
  intro h
  simp only [selectedPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at h
  have h1 : labelLeCount ell j ≤ rankVal n a ell i := rankVal_ge_labelLeCount ell hi
  have h2 : labelBelowCount ell j + labelEqCount ell j ≤ rankVal n a ell i := h1
  omega

/-- The selected set has exactly `min k n` elements: the rank is a bijection
    onto `Fin n`, and the selected set is the preimage of the ranks `< k`. -/
theorem selectedPrefix_card (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a) :
    (selectedPrefix n a hn k ell).card = min k n := by
  have hinj : Function.Injective (fun i => rankVal n a ell i) :=
    rankVal_injective n a hn ell
  have himg : (Finset.image (fun i => rankVal n a ell i) (selectedPrefix n a hn k ell)) =
      Finset.range (min k n) := by
    apply Finset.ext
    intro r
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      simp only [selectedPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_range]
      exact Nat.lt_min.mpr ⟨hi, rankVal_lt_n n a hn ell i⟩
    · intro hr
      rw [Finset.mem_range] at hr
      obtain ⟨hk, hn2⟩ := Nat.lt_min.mp hr
      obtain ⟨i, hi⟩ := (rankEquiv n a hn ell).surjective ⟨r, hn2⟩
      have hval : rankVal n a ell i = r := by
        have hval2 := congrArg Fin.val hi
        simp only [rankEquiv_apply] at hval2
        exact hval2
      have hi' : i ∈ selectedPrefix n a hn k ell := by
        simp only [selectedPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hval]
        exact hk
      exact Finset.mem_image.mpr ⟨i, hi', hval⟩
  have hcard := Finset.card_image_of_injective (selectedPrefix n a hn k ell) hinj
  rw [himg, Finset.card_range] at hcard
  exact hcard.symm

/-! ## The exact counting identity -/

/-- The number of positions with the same label as `i` that precede it in
    index order. -/
noncomputable def sameLabelBelowCount (ell : Fin n → Fin a) (i : Fin n) : Nat :=
  ((Finset.univ : Finset (Fin n)).filter fun x => ell x = ell i ∧ x.val < i.val).card

/-- The rank of a position is exactly the number of positions with a strictly
    smaller label, plus the number of same-label positions that precede it:
    the key-order trichotomy of `keyNat_lex` splits `keyBelow` into two disjoint
    pieces. -/
theorem rankVal_eq_labelBelow_add_sameBelow (n a : Nat) (ell : Fin n → Fin a) (i : Fin n) :
    rankVal n a ell i = labelBelowCount ell (ell i) + sameLabelBelowCount ell i := by
  have hkey : keyBelow n a ell i =
      (Finset.univ : Finset (Fin n)).filter (fun x => (ell x).val < (ell i).val) ∪
        (Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val < i.val) := by
    ext x
    simp only [keyBelow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hx
      rcases (keyNat_lex n a ell x i).mp hx with h | ⟨heq, hlt⟩
      · exact Or.inl h
      · exact Or.inr ⟨Fin.ext heq, hlt⟩
    · rintro (h | ⟨heq, hlt⟩)
      · exact (keyNat_lex n a ell x i).mpr (Or.inl h)
      · exact (keyNat_lex n a ell x i).mpr (Or.inr ⟨congrArg Fin.val heq, hlt⟩)
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin n)).filter (fun x => (ell x).val < (ell i).val))
      ((Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val < i.val)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h1 : (ell x).val = (ell i).val := congrArg Fin.val hy.1
    omega
  have hcard : (keyBelow n a ell i).card =
      ((Finset.univ : Finset (Fin n)).filter (fun x => (ell x).val < (ell i).val)).card +
        ((Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val < i.val)).card := by
    rw [hkey, Finset.card_union_of_disjoint hdisj]
  have hLB : labelBelowCount ell (ell i) =
      ((Finset.univ : Finset (Fin n)).filter (fun x => (ell x).val < (ell i).val)).card := rfl
  have hSB : sameLabelBelowCount ell i =
      ((Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val < i.val)).card := rfl
  rw [rankVal, hcard, hLB, hSB]

/-- The exact membership characterization: `i` is in the stable-sort prefix at
    cut `k` iff its label-below count plus its same-label position count is
    below `k`. -/
theorem selectedPrefix_mem_iff (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a) (i : Fin n) :
    i ∈ selectedPrefix n a hn k ell ↔
      labelBelowCount ell (ell i) + sameLabelBelowCount ell i < k := by
  simp only [selectedPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [rankVal_eq_labelBelow_add_sameBelow]

end Shufflemath
