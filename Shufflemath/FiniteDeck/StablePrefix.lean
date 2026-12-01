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
* `selectedPrefix_mem_iff` — the exact membership characterization;
* `selectedPrefix_boundary_mem_iff` — a boundary-label position is selected iff
  its same-label predecessor count is below `t = k - L(j)`;
* `selectedPrefix_eq_union_boundary_fiber` — the selected set is exactly the
  below-boundary positions joined with the `t` selected boundary-label positions;
* `selectedPrefix_boundary_card` — exactly `t = k - L(j)` boundary-label
  positions are selected;
* `boundary_t_pos_lt_fiber_card` — `0 < t < E(j)` (the boundary-block size).

The tie-break (`tieRank`) variant (this slice):

* `tieRank_apply_eq_reindex_rankVal` — the tie-broken rank value is the
  reindexed rank value at the reindexed position;
* `rankVal_tieRank_le_labelBelowCount` / `rankVal_tieRank_ge_labelLeCount` —
  the same counting bounds under the tie-broken order (the reindexed lower sets
  have the same cardinality as the plain ones, via the bijection `σ`);
* `tieRankSelected_of_label_lt` / `tieRankSelected_of_label_gt` — the
  boundary-block facts hold under the tie-broken order for every tie-breaker `σ`;
* `tieRankSelected_card` — the tie-broken selected set has exactly `min k n`
  elements (the tie-broken prefix is also a `k`-subset);
* `tieRankSelected_boundary_card` — exactly `t = k - L(j)` boundary-label
  positions are selected in the tie-broken order (the same `t` as the plain
  order).

The conditional disagreement expectation is deliberately left to the next slice.
-/

variable {n a : Nat}

/-- The stable-sort prefix (the selected set at cut `k`): positions whose stable
    `(label, position)` rank value is below `k`. -/
noncomputable def selectedPrefix (n a : Nat) (_hn : 0 < n) (k : Nat) (ell : Fin n → Fin a) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => rankVal n a ell i < k)

/-- The stable-sort suffix at cut `k`: positions whose stable rank value is at
    least `n - k` — the `k` cards in the last `k` sorted positions (the set the
    left pile of the two-pile cut selects). -/
noncomputable def selectedSuffix (n a : Nat) (_hn : 0 < n) (k : Nat) (ell : Fin n → Fin a) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => n - k ≤ rankVal n a ell i)

/-- The suffix is the complement of the `n - k` prefix — the boundary of the top
    `k` sorted positions is the boundary of the first `n - k` sorted positions.
    This is the reduction that routes the left-pile suffix selection of the cut
    through the prefix law. -/
theorem selectedSuffix_eq_univ_sdiff_prefix (n a : Nat) (hn : 0 < n) (k : Nat) (hk : k ≤ n) (ell : Fin n → Fin a) :
    selectedSuffix n a hn k ell = (Finset.univ : Finset (Fin n)) \ selectedPrefix n a hn (n - k) ell := by
  ext i
  simp only [selectedSuffix, selectedPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  omega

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

/-! ## The boundary-label t-subset characterization -/

/-- A boundary-label position is selected iff its same-label predecessor count is
    below `t = k - L(j)`. -/
theorem selectedPrefix_boundary_mem_iff (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    {i : Fin n} (hi : ell i = j) :
    i ∈ selectedPrefix n a hn k ell ↔
      sameLabelBelowCount ell i < k - labelBelowCount ell j := by
  rw [selectedPrefix_mem_iff]
  rw [hi]
  have hle : labelBelowCount ell j ≤ k := hj.1.le
  omega

/-- The selected set is exactly the below-boundary positions joined with the
    boundary-label positions whose same-label predecessor count is below
    `t = k - L(j)`. -/
theorem selectedPrefix_eq_union_boundary_fiber (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j) :
    selectedPrefix n a hn k ell =
      (Finset.univ : Finset (Fin n)).filter (fun i => (ell i).val < (j).val) ∪
        (Finset.univ : Finset (Fin n)).filter
          (fun i => ell i = j ∧ sameLabelBelowCount ell i < k - labelBelowCount ell j) := by
  ext i
  rw [selectedPrefix_mem_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  have hB1 : labelBelowCount ell j < k := hj.1
  have hB2 : k < labelBelowCount ell j + labelEqCount ell j := hj.2
  by_cases hji : (ell i).val < (j).val
  · -- below boundary label: the bound holds; RHS case 1
    have hbound : labelBelowCount ell (ell i) + sameLabelBelowCount ell i < k := by
      have hsub : sameLabelBelowCount ell i ≤ labelEqCount ell (ell i) := by
        have hsub2 : (Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val < i.val) ⊆
            (Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.1
        exact Finset.card_le_card hsub2
      have h1 : labelBelowCount ell (ell i) + labelEqCount ell (ell i) ≤ labelBelowCount ell j := by
        have h1' := le_labelBelowCount_of_lt ell hji
        exact h1'
      omega
    constructor
    · intro _
      exact Or.inl hji
    · rintro (h | ⟨_, _⟩)
      · exact hbound
      · exact hbound
  · by_cases hej : ell i = j
    · -- at boundary label: iff via the arithmetic
      have hLHS : labelBelowCount ell (ell i) + sameLabelBelowCount ell i < k ↔
          sameLabelBelowCount ell i < k - labelBelowCount ell j := by
        rw [hej]
        have hle : labelBelowCount ell j ≤ k := hB1.le
        omega
      have hRHS : (ell i).val < (j).val ∨ (ell i = j ∧ sameLabelBelowCount ell i < k - labelBelowCount ell j) ↔
          sameLabelBelowCount ell i < k - labelBelowCount ell j := by
        rw [hej]
        constructor
        · rintro (h | ⟨_, h2⟩)
          · exact absurd h (lt_irrefl _)
          · exact h2
        · intro h2
          exact Or.inr ⟨rfl, h2⟩
      rw [hLHS, hRHS]
    · -- strictly above the boundary label: LHS false, RHS false
      have hlt : (j).val < (ell i).val := by
        have hle : (j).val ≤ (ell i).val := not_lt.mp hji
        have hne : (j).val ≠ (ell i).val := fun h => hej (Fin.ext h.symm)
        exact Nat.lt_of_le_of_ne hle hne
      have hrank : labelLeCount ell j ≤ rankVal n a ell i := rankVal_ge_labelLeCount ell hlt
      rw [rankVal_eq_labelBelow_add_sameBelow] at hrank
      constructor
      · intro hLHS
        exfalso
        have hLe : labelBelowCount ell j + labelEqCount ell j ≤ labelBelowCount ell (ell i) + sameLabelBelowCount ell i := hrank
        omega
      · rintro (h1 | ⟨heq, _⟩)
        · exact absurd h1 hji
        · exact absurd heq hej

/-- The number of boundary-label positions in the selected set is exactly
    `t = k - L(j)`. -/
theorem selectedPrefix_boundary_card (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (hk : k ≤ n) :
    ((selectedPrefix n a hn k ell).filter fun i => ell i = j).card = k - labelBelowCount ell j := by
  have hUnion := selectedPrefix_eq_union_boundary_fiber n a hn k ell hj
  have hBelowEmpty : ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val < (j).val).filter
      (fun i => ell i = j) = ∅ := by
    classical
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    intro heq
    have heq2 : (ell x).val = (j).val := congrArg Fin.val heq
    omega
  classical
  have hfilter : ((selectedPrefix n a hn k ell).filter fun i => ell i = j) =
      (Finset.univ : Finset (Fin n)).filter
        (fun i => ell i = j ∧ sameLabelBelowCount ell i < k - labelBelowCount ell j) := by
    rw [hUnion]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      have hEq : ell i = j := h.2
      rcases h.1 with hB | hF
      · exfalso
        have heq : (ell i).val = (j).val := congrArg Fin.val hEq
        omega
      · exact ⟨hEq, hF.2⟩
    · intro h
      exact ⟨Or.inr ⟨h.1, h.2⟩, h.1⟩
  have hBelow : ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val < (j).val).card =
      labelBelowCount ell j := rfl
  have hdisjoint : Disjoint
      ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val < (j).val)
      ((Finset.univ : Finset (Fin n)).filter (fun i => ell i = j ∧ sameLabelBelowCount ell i < k - labelBelowCount ell j)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have heq : (ell x).val = (j).val := congrArg Fin.val hy.1
    omega
  have hcard : (selectedPrefix n a hn k ell).card = min k n := selectedPrefix_card n a hn k ell
  rw [hUnion] at hcard
  rw [Finset.card_union_of_disjoint hdisjoint] at hcard
  rw [hBelow, min_eq_left hk] at hcard
  -- hcard : labelBelowCount ell j + fiber.card = k
  rw [hfilter]
  have hle : labelBelowCount ell j ≤ k := hj.1.le
  omega

/-- `t = k - L(j)` is strictly positive and strictly below the boundary-block
    fiber size `E(j)`. -/
theorem boundary_t_pos_lt_fiber_card (n a : Nat) (_hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j) :
    0 < k - labelBelowCount ell j ∧ k - labelBelowCount ell j < labelEqCount ell j := by
  omega

/-! ## The tie-rank variant -/

/-- The tie-broken selected set at cut `k`: positions whose tie-broken rank
    value is below `k`. -/
noncomputable def tieRankSelected (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun i => (tieRank n a hn ell σ i).val < k

/-- The tie-broken selected suffix at cut `k`: positions whose tie-broken rank
    value is at least `n - k`. -/
noncomputable def tieRankSuffix (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun i => n - k ≤ (tieRank n a hn ell σ i).val

/-- The tie-broken suffix is the complement of the tie-broken `n - k` prefix. -/
theorem tieRankSuffix_eq_univ_sdiff_tieRankSelected (n a : Nat) (hn : 0 < n) (k : Nat) (hk : k ≤ n)
    (ell : Fin n → Fin a) (σ : Equiv.Perm (Fin n)) :
    tieRankSuffix n a hn k ell σ = (Finset.univ : Finset (Fin n)) \ tieRankSelected n a hn (n - k) ell σ := by
  ext i
  simp only [tieRankSuffix, tieRankSelected, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  omega

/-- The tie-broken rank value is the reindexed rank value at the reindexed
    position `σ i`. -/
theorem tieRank_apply_eq_reindex_rankVal (n a : Nat) (hn : 0 < n) (ell : Fin n → Fin a)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (tieRank n a hn ell σ i).val = rankVal n a (fun j => ell (σ.symm j)) (σ i) := by
  unfold tieRank
  rw [Equiv.trans_apply]
  dsimp only [rankEquiv, Equiv.ofBijective]
  rfl

/-- A position whose label is strictly below `j` has tie-broken rank value at most
    `L(j)` — the reindexed counting bounds are the same as the plain ones. -/
theorem rankVal_tieRank_le_labelBelowCount (n a : Nat) (_hn : 0 < n) (ell : Fin n → Fin a)
    (σ : Equiv.Perm (Fin n)) {j : Fin a} {i : Fin n} (hi : (ell i).val < (j).val) :
    rankVal n a (fun x => ell (σ.symm x)) (σ i) ≤ labelBelowCount ell j := by
  have himg : (Finset.univ : Finset (Fin n)).filter (fun x => (ell (σ.symm x)).val < (j).val) =
      ((Finset.univ : Finset (Fin n)).filter (fun k => (ell k).val < (j).val)).image σ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨σ.symm x, h, Equiv.apply_symm_apply σ x⟩
    · rintro ⟨k, hk, hkj⟩
      have hk' : (ell k).val < (j).val := by
        simpa [Finset.mem_filter, Finset.mem_univ, true_and] using hk
      rw [← hkj]
      simpa [Equiv.symm_apply_apply] using hk'
  have hcard2 : ((Finset.univ : Finset (Fin n)).filter (fun x => (ell (σ.symm x)).val < (j).val)).card =
      labelBelowCount ell j := by
    rw [himg]
    rw [Finset.card_image_of_injective _ (fun x y h => by
      have h' := congrArg (σ.symm : Fin n → Fin n) h
      simpa [Equiv.apply_symm_apply] using h')]
    rfl
  have hsub : keyBelow n a (fun x => ell (σ.symm x)) (σ i) ⊆
      (Finset.univ : Finset (Fin n)).filter (fun x => (ell (σ.symm x)).val < (j).val) := by
    intro x hx
    simp only [keyBelow, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (keyNat_lex n a (fun y => ell (σ.symm y)) x (σ i)).mp hx with h | ⟨heq, _⟩
    · have heq1 : (fun y => ell (σ.symm y)) (σ i) = ell i := by
        show (ell (σ.symm (σ i))) = ell i
        rw [Equiv.symm_apply_apply]
      simp only [heq1] at h
      exact lt_trans h hi
    · have heq2 : (fun y => ell (σ.symm y)) (σ i) = ell i := by
        show (ell (σ.symm (σ i))) = ell i
        rw [Equiv.symm_apply_apply]
      simp only [heq2] at heq
      rw [heq]
      exact hi
  have hbound := Finset.card_le_card hsub
  rw [hcard2] at hbound
  exact hbound

/-- A position whose label is strictly above `j` has tie-broken rank value at least
    `L(j) + E(j)`. -/
theorem rankVal_tieRank_ge_labelLeCount (n a : Nat) (_hn : 0 < n) (ell : Fin n → Fin a)
    (σ : Equiv.Perm (Fin n)) {j : Fin a} {i : Fin n} (hi : (j).val < (ell i).val) :
    labelLeCount ell j ≤ rankVal n a (fun x => ell (σ.symm x)) (σ i) := by
  rw [labelLeCount_eq_filter ell j]
  have himg : (Finset.univ : Finset (Fin n)).filter (fun x => (ell (σ.symm x)).val ≤ (j).val) =
      ((Finset.univ : Finset (Fin n)).filter (fun k => (ell k).val ≤ (j).val)).image σ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨σ.symm x, h, Equiv.apply_symm_apply σ x⟩
    · rintro ⟨k, hk, hkj⟩
      have hk' : (ell k).val ≤ (j).val := by
        simpa [Finset.mem_filter, Finset.mem_univ, true_and] using hk
      rw [← hkj]
      simpa [Equiv.symm_apply_apply] using hk'
  have hcard2 : ((Finset.univ : Finset (Fin n)).filter (fun x => (ell (σ.symm x)).val ≤ (j).val)).card =
      labelLeCount ell j := by
    rw [himg]
    rw [Finset.card_image_of_injective _ (fun x y h => by
      have h' := congrArg (σ.symm : Fin n → Fin n) h
      simpa [Equiv.apply_symm_apply] using h')]
    rw [labelLeCount_eq_filter]
  have hsub : (Finset.univ : Finset (Fin n)).filter (fun x => (ell (σ.symm x)).val ≤ (j).val) ⊆
      keyBelow n a (fun x => ell (σ.symm x)) (σ i) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [keyBelow, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlex : ((fun y => ell (σ.symm y)) x).val < ((fun y => ell (σ.symm y)) (σ i)).val := by
      show (ell (σ.symm x)).val < (ell (σ.symm (σ i))).val
      rw [Equiv.symm_apply_apply]
      have h1 : (ell (σ.symm x)).val ≤ (j).val := hx
      have h2 : (j).val < (ell i).val := hi
      omega
    exact (keyNat_lex n a (fun y => ell (σ.symm y)) x (σ i)).mpr (Or.inl hlex)
  have hbound := Finset.card_le_card hsub
  rw [hcard2] at hbound
  rw [labelLeCount_eq_filter ell j] at hbound
  exact hbound

/-- **Below-selected (tie-rank).** A position whose label is strictly below the
    boundary label `j` is selected in the tie-broken order, for every tie-breaker. -/
theorem tieRankSelected_of_label_lt (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    {i : Fin n} (hi : (ell i).val < (j).val) (σ : Equiv.Perm (Fin n)) :
    i ∈ tieRankSelected n a hn k ell σ := by
  simp only [tieRankSelected, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [tieRank_apply_eq_reindex_rankVal]
  exact (rankVal_tieRank_le_labelBelowCount n a hn ell σ hi).trans_lt hj.1

/-- **Above-excluded (tie-rank).** A position whose label is strictly above the
    boundary label `j` is not selected in the tie-broken order, for every
    tie-breaker. -/
theorem tieRankSelected_of_label_gt (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    {i : Fin n} (hi : (j).val < (ell i).val) (σ : Equiv.Perm (Fin n)) :
    i ∉ tieRankSelected n a hn k ell σ := by
  intro h
  simp only [tieRankSelected, Finset.mem_filter, Finset.mem_univ, true_and] at h
  rw [tieRank_apply_eq_reindex_rankVal] at h
  have h1 : labelLeCount ell j ≤ rankVal n a (fun x => ell (σ.symm x)) (σ i) :=
    rankVal_tieRank_ge_labelLeCount n a hn ell σ hi
  have h2 : labelBelowCount ell j + labelEqCount ell j ≤ rankVal n a (fun x => ell (σ.symm x)) (σ i) := h1
  omega

/-- The tie-broken selected set has exactly `min k n` elements (same as the plain
    prefix). -/
theorem tieRankSelected_card (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    (σ : Equiv.Perm (Fin n)) :
    (tieRankSelected n a hn k ell σ).card = min k n := by
  have hinj : Function.Injective (fun i => (tieRank n a hn ell σ i).val) := by
    intro i j h
    have hij : tieRank n a hn ell σ i = tieRank n a hn ell σ j := Fin.ext h
    exact Equiv.injective (tieRank n a hn ell σ) hij
  have himg : (Finset.image (fun i => (tieRank n a hn ell σ i).val)
      (tieRankSelected n a hn k ell σ)) = Finset.range (min k n) := by
    apply Finset.ext
    intro r
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      simp only [tieRankSelected, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_range]
      exact Nat.lt_min.mpr ⟨hi, (tieRank n a hn ell σ i).isLt⟩
    · intro hr
      rw [Finset.mem_range] at hr
      obtain ⟨hk, hn2⟩ := Nat.lt_min.mp hr
      obtain ⟨i, hi⟩ := (tieRank n a hn ell σ).surjective ⟨r, hn2⟩
      have hval : (tieRank n a hn ell σ i).val = r := by
        have hv := congrArg Fin.val hi
        simpa using hv
      have hi' : i ∈ tieRankSelected n a hn k ell σ := by
        simp only [tieRankSelected, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hval]
        exact hk
      exact Finset.mem_image.mpr ⟨i, hi', hval⟩
  have hcard := Finset.card_image_of_injective (tieRankSelected n a hn k ell σ) hinj
  rw [himg, Finset.card_range] at hcard
  exact hcard.symm

/-- The number of boundary-label positions in the tie-broken selected set is
    exactly `t = k - L(j)` — the same `t` as the plain order. The tie-broken
    prefix is a `min-k-n` subset containing all below-boundary positions and none
    of the above-boundary positions, so the boundary-restricted card is forced. -/
theorem tieRankSelected_boundary_card (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    ((tieRankSelected n a hn k ell σ).filter (fun i => ell i = j)).card =
      k - labelBelowCount ell j := by
  classical
  have hcard : (tieRankSelected n a hn k ell σ).card = k := by
    rw [tieRankSelected_card, min_eq_left hk]
  have hbelow : ∀ i : Fin n, (ell i).val < (j).val →
      i ∈ tieRankSelected n a hn k ell σ :=
    fun i hi => tieRankSelected_of_label_lt n a hn k ell hj hi σ
  have hS_eq : tieRankSelected n a hn k ell σ =
      ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val < (j).val) ∪
        ((tieRankSelected n a hn k ell σ).filter fun i => ell i = j) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_cases hval : (ell i).val < (j).val
      · exact Or.inl hval
      · by_cases heq : ell i = j
        · exact Or.inr ⟨hi, heq⟩
        · exfalso
          have hlt : (j).val < (ell i).val := by
            have hle : (j).val ≤ (ell i).val := not_lt.mp hval
            have hne : (j).val ≠ (ell i).val := fun h => heq (Fin.ext h.symm)
            exact Nat.lt_of_le_of_ne hle hne
          exact (tieRankSelected_of_label_gt n a hn k ell hj hlt σ) hi
    · intro h
      rcases h with h | ⟨hS, _⟩
      · exact hbelow i h
      · exact hS
  have hdisjoint : Disjoint
      ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val < (j).val)
      ((tieRankSelected n a hn k ell σ).filter fun i => ell i = j) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    simp only [Finset.mem_filter] at h2
    have heq : (ell i).val = (j).val := congrArg Fin.val h2.2
    omega
  have hunion : ((Finset.univ : Finset (Fin n)).filter (fun i => (ell i).val < (j).val) ∪
        ((tieRankSelected n a hn k ell σ).filter (fun i => ell i = j))).card =
      labelBelowCount ell j + ((tieRankSelected n a hn k ell σ).filter (fun i => ell i = j)).card := by
    rw [Finset.card_union_of_disjoint hdisjoint]
    rfl
  rw [hS_eq] at hcard
  rw [hunion] at hcard
  omega


end Shufflemath
