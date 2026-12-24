module

public import Shufflemath.FiniteDeck.WordDestEquiv
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath.HumanTime

open Finset Nat Shufflemath.FiniteDeck

/-!
# Charged-cuts lower bound, kernel step: helper lemmas

This module begins the Lean formalization of the charged-cuts lower bound
(`docs/planning/proof-strategies/2026-12-23-charged-cuts-and-damped-residual.md`
§1).  A single forward binary GSR pass on a pile of `s` cards is driven by a
word `w : Fin s → Bool` (`w j = false` marks an output position fed from the
left packet, `w j = true` from the right packet).  The map
`wordDestFn s w : Fin s → Fin s` sends output position `i` to the source
position it receives; the production riffle applies it as
`new[i] = old[wordDestFn s w i]` (the planner's `forward_noise`).

The charged-cuts **gap kernel** is

```
A s g g' = Prob[ the pair of cards sitting in old gap (g, g+1) lands, in
                 order, in new gap (g', g'+1) ]
        = (word count of {w : wordDestFn s w g' = g  ∧
                            wordDestFn s w (g'+1) = g+1}) / 2^s .
```

Both index sums of `A` equal the survival constant `2^(s-1) + 1`:

* the **column sum** (fixed output gap `g'`) is a purely **local** four-case
  count on the two word bits `w g'`, `w (g'+1)`;
* the **row sum** (fixed input gap `g`) is the survival probability that cards
  `g` and `g+1` stay adjacent in order — a non-local three-case count.

Hence `A = a · M` with `a = 1/2 + 2^-s` and `M` doubly stochastic, the input
to the Jensen/product step.  No symmetry of the law is used (the word law is
*not* inverse-invariant), and no logarithms: everything is a finite word count.

This increment proves the prefix-count and fixed-coordinate helper lemmas used
by the four-case column count.
-/

variable (s : Nat)

/-- Bool convenience: `b = false` implies `¬ b = true`. -/
lemma not_eq_true_of_eq_false {b : Bool} (h : b = false) : ¬ b = true := by
  cases b <;> simp_all

/-- Counting L-symbols strictly before a position: passing to the next
position adds one iff the current position is itself an L-symbol. -/
lemma lCount_val_succ (w : Fin s → Bool) (i j : Fin s) (h : (j : Nat) = (i : Nat) + 1) :
    lCount s w j = lCount s w i + if w i = true then 0 else 1 := by
  by_cases hw : w i = true
  · have hset : (univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (j : Nat))) =
      univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (i : Nat)) := by
      ext k
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, hj⟩
        have hle : (k : Nat) ≤ (i : Nat) := by omega
        rcases Nat.eq_or_lt_of_le hle with hk | hk
        · exfalso
          have hki : k = i := Fin.ext hk
          have hkw : w k = true := by rw [hki]; exact hw
          exact h1 hkw
        · exact ⟨h1, hk⟩
      · rintro ⟨h1, hk⟩; exact ⟨h1, by omega⟩
    simp only [lCount, hset]
    simp [hw]
  · have hnw : ¬ w i = true := hw
    have hset : (univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (j : Nat))) =
      univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (i : Nat)) ∪ {i} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
      constructor
      · rintro ⟨h1, hj⟩
        have hle : (k : Nat) ≤ (i : Nat) := by omega
        rcases Nat.eq_or_lt_of_le hle with hk | hk
        · exact Or.inr (Fin.ext hk)
        · exact Or.inl ⟨h1, hk⟩
      · rintro (⟨h1, hk⟩ | hk)
        · exact ⟨h1, by omega⟩
        · subst hk; exact ⟨hnw, by omega⟩
    have hdisj : Disjoint
        (univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (i : Nat))) ({i} : Finset (Fin s)) := by
      rw [disjoint_left]; intro k hk hki
      simp only [mem_singleton] at hki; subst hki
      simp only [mem_filter, mem_univ, true_and] at hk
      exact Nat.lt_irrefl _ hk.2
    simp only [lCount, hset, card_union_of_disjoint hdisj, card_singleton]
    simp [hnw]

/-- Counting R-symbols strictly before a position: passing to the next
position adds one iff the current position is itself an R-symbol. -/
lemma rCount_val_succ (w : Fin s → Bool) (i j : Fin s) (h : (j : Nat) = (i : Nat) + 1) :
    rCount s w j = rCount s w i + if w i = true then 1 else 0 := by
  by_cases hw : w i = true
  · have hset : (univ.filter (fun k : Fin s => w k = true ∧ (k : Nat) < (j : Nat))) =
      univ.filter (fun k : Fin s => w k = true ∧ (k : Nat) < (i : Nat)) ∪ {i} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
      constructor
      · rintro ⟨h1, hj⟩
        have hle : (k : Nat) ≤ (i : Nat) := by omega
        rcases Nat.eq_or_lt_of_le hle with hk | hk
        · exact Or.inr (Fin.ext hk)
        · exact Or.inl ⟨h1, hk⟩
      · rintro (⟨h1, hk⟩ | hk)
        · exact ⟨h1, by omega⟩
        · subst hk; exact ⟨hw, by omega⟩
    have hdisj : Disjoint
        (univ.filter (fun k : Fin s => w k = true ∧ (k : Nat) < (i : Nat))) ({i} : Finset (Fin s)) := by
      rw [disjoint_left]; intro k hk hki
      simp only [mem_singleton] at hki; subst hki
      simp only [mem_filter, mem_univ, true_and] at hk
      exact Nat.lt_irrefl _ hk.2
    simp only [rCount, hset, card_union_of_disjoint hdisj, card_singleton]
    simp [hw]
  · have hset : (univ.filter (fun k : Fin s => w k = true ∧ (k : Nat) < (j : Nat))) =
      univ.filter (fun k : Fin s => w k = true ∧ (k : Nat) < (i : Nat)) := by
      ext k
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, hj⟩
        have hle : (k : Nat) ≤ (i : Nat) := by omega
        rcases Nat.eq_or_lt_of_le hle with hk | hk
        · exfalso
          have hki : k = i := Fin.ext hk
          have hwi : w i = true := by rw [← hki]; exact h1
          exact hw hwi
        · exact ⟨h1, hk⟩
      · rintro ⟨h1, hk⟩; exact ⟨h1, by omega⟩
    simp only [rCount, hset]
    simp [hw]

/-- The count of L-symbols strictly before a position is at most the total
number of L-symbols. -/
lemma lCount_le_cutOf (w : Fin s → Bool) (i : Fin s) : lCount s w i ≤ cutOf s w := by
  have hsub : (univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (i : Nat))) ⊆
      univ.filter (fun k : Fin s => ¬ w k = true) := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ k, (mem_filter.mp hk).2.1⟩
  calc lCount s w i
      = (univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (i : Nat))).card := rfl
    _ ≤ (univ.filter (fun k : Fin s => ¬ w k = true)).card := card_le_card hsub
    _ = cutOf s w := rfl

/-- If position `i` is an L-symbol, then the L-symbols strictly before `i`,
together with `i` itself, are all L-symbols, so there are at least
`lCount i + 1` of them. -/
lemma lCount_add_one_le_cutOf (w : Fin s → Bool) {i : Fin s} (hw : w i = false) :
    lCount s w i + 1 ≤ cutOf s w := by
  have hnw : ¬ w i = true := not_eq_true_of_eq_false hw
  have hsub : (univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (i : Nat))) ∪ {i}
      ⊆ univ.filter (fun k : Fin s => ¬ w k = true) := by
    intro k hk
    simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and] at hk ⊢
    rcases hk with (⟨h1, -⟩ | hk)
    · exact h1
    · subst hk; exact hnw
  have hdisj : Disjoint
      (univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (i : Nat))) ({i} : Finset (Fin s)) := by
    rw [disjoint_left]; intro k hk hki
    simp only [mem_singleton] at hki; subst hki
    simp only [mem_filter, mem_univ, true_and] at hk
    exact Nat.lt_irrefl _ hk.2
  calc lCount s w i + 1
      = (univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (i : Nat))).card +
          ({i} : Finset (Fin s)).card := by simp only [lCount, card_singleton]
    _ = (univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (i : Nat)) ∪ {i}).card :=
          (card_union_of_disjoint hdisj).symm
    _ ≤ (univ.filter (fun k : Fin s => ¬ w k = true)).card := card_le_card hsub
    _ = cutOf s w := rfl

/-- If `rCount s w j = 0`, no position strictly before `j` is an R-symbol. -/
lemma rCount_eq_zero_imp (w : Fin s → Bool) {j : Fin s} (hr : rCount s w j = 0) :
    ∀ k : Fin s, (k : Nat) < (j : Nat) → w k = false := by
  intro k hk
  by_contra hwk
  have hwk' : w k = true := by
    cases h : w k <;> simp_all
  have hmem : k ∈ univ.filter (fun m : Fin s => w m = true ∧ (m : Nat) < (j : Nat)) :=
    mem_filter.mpr ⟨mem_univ k, hwk', hk⟩
  have hpos : 0 < (univ.filter (fun m : Fin s => w m = true ∧ (m : Nat) < (j : Nat))).card :=
    Finset.card_pos.mpr ⟨k, hmem⟩
  have hr' : (univ.filter (fun m : Fin s => w m = true ∧ (m : Nat) < (j : Nat))).card = 0 := hr
  omega

/-- If `lCount s w i = cutOf s w - 1` and `i` is an L-symbol, then every
position strictly after `i` is an R-symbol (otherwise we would have
`cutOf + 1` distinct L-symbols). -/
lemma lCount_eq_cut_sub_one_imp (w : Fin s → Bool) {i : Fin s} (hw : w i = false)
    (hl : lCount s w i = cutOf s w - 1) :
    ∀ k : Fin s, (i : Nat) < (k : Nat) → w k = true := by
  intro k hki
  by_contra hwk
  have hwkfalse : w k = false := by
    cases h : w k <;> simp_all
  -- A = L-symbols before i, B = L-symbols at or after i; they partition the L-symbols.
  set A := univ.filter (fun m : Fin s => ¬ w m = true ∧ (m : Nat) < (i : Nat)) with hAdef
  set B := univ.filter (fun m : Fin s => ¬ w m = true ∧ ¬ (m : Nat) < (i : Nat)) with hBdef
  have hlA : A.card = cutOf s w - 1 := hl
  have hcut1 : 1 ≤ cutOf s w := by
    have hpos : 0 < (univ.filter (fun m : Fin s => ¬ w m = true)).card :=
      Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, not_eq_true_of_eq_false hw⟩⟩
    have hcut : cutOf s w = (univ.filter (fun m : Fin s => ¬ w m = true)).card := rfl
    omega
  have hpart : A.card + B.card = cutOf s w := by
    have hunion : A ∪ B = univ.filter (fun m : Fin s => ¬ w m = true) := by
      ext m
      simp only [mem_union, mem_filter, mem_univ, true_and, hAdef, hBdef]
      by_cases h : (m : Nat) < (i : Nat) <;> simp [h]
    have hdisj : Disjoint A B := by
      rw [disjoint_left]; intro m hm hmn
      simp only [mem_filter, mem_univ, true_and, hAdef, hBdef] at hm hmn
      omega
    have hcut : cutOf s w = (univ.filter (fun m : Fin s => ¬ w m = true)).card := rfl
    rw [hcut, ← hunion, card_union_of_disjoint hdisj]
  have hBge2 : 2 ≤ B.card := by
    have hi : i ∈ B :=
      mem_filter.mpr ⟨mem_univ i, not_eq_true_of_eq_false hw, by omega⟩
    have hk : k ∈ B :=
      mem_filter.mpr ⟨mem_univ k, not_eq_true_of_eq_false hwkfalse, by omega⟩
    have hne : i ≠ k := by intro h; rw [h] at hki; exact Nat.lt_irrefl _ hki
    have hdisj' : Disjoint ({i} : Finset (Fin s)) {k} := by
      rw [disjoint_left]; intro m hm hkn
      simp only [mem_singleton] at hm hkn
      exact hne (hm.symm.trans hkn)
    have hsub : ({i} : Finset (Fin s)) ∪ {k} ⊆ B := by
      intro m hm
      simp only [mem_union, mem_singleton] at hm
      rcases hm with (rfl | rfl)
      · exact hi
      · exact hk
    calc (2 : Nat)
        = ({i} : Finset (Fin s)).card + ({k} : Finset (Fin s)).card := by
            simp only [card_singleton]
      _ = (({i} : Finset (Fin s)) ∪ {k}).card := (card_union_of_disjoint hdisj').symm
      _ ≤ B.card := card_le_card hsub
  omega

/-- Every Bool equals `b` or its negation. -/
lemma eq_or_eq_not (a b : Bool) : a = b ∨ a = !b := by
  cases ha : a <;> cases hb : b <;> simp

/-- Negation of a whole word is an involution of `Fin s → Bool`. -/
def boolNotEquiv (s : Nat) : (Fin s → Bool) ≃ (Fin s → Bool) where
  toFun w := fun i => ! w i
  invFun w := fun i => ! w i
  left_inv := by
    intro w
    funext k
    simp
  right_inv := by
    intro w
    funext k
    simp

/-- Flipping one coordinate of a word is an involution; used to move between
the `w i = b ∧ w j = b` and `w i = b ∧ w j = !b` fibers. -/
def flipAt (s : Nat) (j : Fin s) : (Fin s → Bool) ≃ (Fin s → Bool) where
  toFun w := fun k => if k = j then ! w j else w k
  invFun w := fun k => if k = j then ! w j else w k
  left_inv := by
    intro w
    funext k
    by_cases h : k = j
    · subst h
      simp
    · simp [h]
  right_inv := by
    intro w
    funext k
    by_cases h : k = j
    · subst h
      simp
    · simp [h]

@[simp] lemma flipAt_apply (s : Nat) (j : Fin s) (w : Fin s → Bool) (k : Fin s) :
    flipAt s j w k = if k = j then ! w j else w k := rfl

lemma flipAt_same (s : Nat) (j : Fin s) (w : Fin s → Bool) : flipAt s j w j = ! w j := by
  simp [flipAt_apply]

lemma flipAt_noteq (s : Nat) (j : Fin s) (w : Fin s → Bool) {k : Fin s} (h : k ≠ j) :
    flipAt s j w k = w k := by
  simp [flipAt_apply, h]

/-- One fixed coordinate leaves half of all words: `2^(s-1)`. -/
lemma card_bool_one_fixed (i : Fin s) (b : Bool) (hs : 1 ≤ s) :
    (univ.filter (fun w : Fin s → Bool => w i = b)).card = 2 ^ (s - 1) := by
  -- partition by the value of `w i`
  have hunion : (univ.filter (fun w : Fin s → Bool => w i = true)) ∪
      (univ.filter (fun w : Fin s → Bool => w i = false)) = univ := by
    ext w
    simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      rcases eq_or_eq_not (w i) true with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hdisj : Disjoint (univ.filter (fun w : Fin s → Bool => w i = true))
      (univ.filter (fun w : Fin s → Bool => w i = false)) := by
    rw [disjoint_left]; intro w hw hwn
    simp only [mem_filter, mem_univ, true_and] at hw hwn
    simp_all
  have hpart : (univ.filter (fun w : Fin s → Bool => w i = true)).card +
      (univ.filter (fun w : Fin s → Bool => w i = false)).card = 2 ^ s := by
    have h1 := card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h1
    omega
  -- negation swaps the two fibers
  have hne : (univ.filter (fun w : Fin s → Bool => w i = true)).card =
      (univ.filter (fun w : Fin s → Bool => w i = false)).card := by
    have himage : (univ.filter (fun w : Fin s → Bool => w i = true)).image
        (boolNotEquiv s) = univ.filter (fun w : Fin s → Bool => w i = false) := by
      ext v
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, hv⟩
        have hvi : v i = ! w i := by rw [hv.symm]; simp [boolNotEquiv]
        rw [hw] at hvi
        simp at hvi
        exact hvi
      · intro hv
        refine ⟨boolNotEquiv s v, ?_, ?_⟩
        · show (boolNotEquiv s v) i = true
          simp [boolNotEquiv, hv]
        · exact (boolNotEquiv s).left_inv v
    have h1 := (Finset.card_image_of_injective _ (boolNotEquiv s).injective :
      ((univ.filter (fun w : Fin s → Bool => w i = true)).image (boolNotEquiv s)).card =
        (univ.filter (fun w : Fin s → Bool => w i = true)).card)
    rw [himage] at h1
    exact h1.symm
  -- 2 * card(true-fiber) = 2^s = 2 * 2^(s-1)
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
    have h1 : s - 1 + 1 = s := by omega
    calc 2 ^ s = 2 ^ (s - 1 + 1) := by rw [h1]
      _ = 2 * 2 ^ (s - 1) := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
  cases b with
  | true => omega
  | false => omega

/-- Two fixed coordinates (both equal to `b`, positions distinct) leave a
quarter of all words: `2^(s-2)`. -/
lemma card_bool_two_fixed_same (i j : Fin s) (hij : i ≠ j) (b : Bool) (hs : 2 ≤ s) :
    (univ.filter (fun w : Fin s → Bool => w i = b ∧ w j = b)).card = 2 ^ (s - 2) := by
  -- X = card{i=b, j=b}, Y = card{i=b, j=!b}; X = Y via flipAt s j, X + Y = 2^(s-1)
  have hXY : (univ.filter (fun w : Fin s → Bool => w i = b ∧ w j = b)).card =
      (univ.filter (fun w : Fin s → Bool => w i = b ∧ w j = !b)).card := by
    have himage : (univ.filter (fun w : Fin s → Bool => w i = b ∧ w j = !b)).image
        (flipAt s j) = univ.filter (fun w : Fin s → Bool => w i = b ∧ w j = b) := by
      ext v
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, hv⟩
        rcases hw with ⟨hwi, hwj⟩
        have hvi : v i = w i := by rw [← hv]; exact flipAt_noteq s j w hij
        have hvj : v j = ! w j := by rw [← hv]; exact flipAt_same s j w
        constructor
        · rw [hvi, hwi]
        · rw [hvj, hwj]; simp
      · intro hv
        use flipAt s j v
        constructor
        · constructor
          · rw [flipAt_noteq s j v hij, hv.1]
          · rw [flipAt_same s j v, hv.2]
        · exact (flipAt s j).left_inv v
    have h1 := (Finset.card_image_of_injective _ (flipAt s j).injective :
      ((univ.filter (fun w : Fin s → Bool => w i = b ∧ w j = !b)).image (flipAt s j)).card =
        (univ.filter (fun w : Fin s → Bool => w i = b ∧ w j = !b)).card)
    rw [himage] at h1
    exact h1
  have hunion : (univ.filter (fun w : Fin s → Bool => w i = b ∧ w j = b)) ∪
      (univ.filter (fun w : Fin s → Bool => w i = b ∧ w j = !b)) =
      univ.filter (fun w : Fin s → Bool => w i = b) := by
    ext w
    simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      cases h with
      | inl h => exact h.1
      | inr h => exact h.1
    · intro h1
      rcases eq_or_eq_not (w j) b with hj | hj
      · exact Or.inl ⟨h1, hj⟩
      · exact Or.inr ⟨h1, hj⟩
  have hdisj : Disjoint (univ.filter (fun w : Fin s → Bool => w i = b ∧ w j = b))
      (univ.filter (fun w : Fin s → Bool => w i = b ∧ w j = !b)) := by
    rw [disjoint_left]; intro w hw hwn
    simp only [mem_filter, mem_univ, true_and] at hw hwn
    rcases hw with ⟨-, hwb⟩; rcases hwn with ⟨-, hwjb⟩
    have hcon : b = !b := hwb.symm.trans hwjb
    cases b with
    | false => exact absurd hcon (by decide)
    | true => exact absurd hcon (by decide)
  have hpart : (univ.filter (fun w : Fin s → Bool => w i = b ∧ w j = b)).card +
      (univ.filter (fun w : Fin s → Bool => w i = b ∧ w j = !b)).card =
      2 ^ (s - 1) := by
    have h1 := card_union_of_disjoint hdisj
    rw [hunion] at h1
    have h3 : (univ.filter (fun w : Fin s → Bool => w i = b)).card = 2 ^ (s - 1) :=
      card_bool_one_fixed s i b (by omega)
    omega
  -- X = Y and X + Y = 2^(s-1) = 2 * 2^(s-2) forces X = 2^(s-2)
  have hpow : 2 ^ (s - 1) = 2 * 2 ^ (s - 2) := by
    have h1 : s - 2 + 1 = s - 1 := by omega
    calc 2 ^ (s - 1) = 2 ^ (s - 2 + 1) := by rw [h1]
      _ = 2 * 2 ^ (s - 2) := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
  omega

/-! ### The charged-cuts kernel: the local four-case count

The charged-cuts **gap kernel** is

```
A s g g' = (word count of {w : wordDestFn s w g' = g  ∧
                            wordDestFn s w (g'+1) = g+1}) / 2^s ,
```

where `g'` is the **output** (new) gap and `g` the **input** (old) gap.  Its
column sum (fixed output gap `g'`) is the purely **local** four-case count
`colEvent`, proved below to equal `2^(s-1) + 1`; its row sum (fixed input gap
`g`) is the non-local survival count, proved in the next increment.  Together
they give `A = a · M` with `a = 1/2 + 2^-s` and `M` doubly stochastic. -/

/-- The unique word making the `LF` case of the four-case count hold: positions
`≤ i` are L-symbols and positions `> i` are R-symbols. -/
def specWord (i : Fin s) : Fin s → Bool := fun k => decide ((i : Nat) < (k : Nat))

/-- The two output positions of a gap `g' : Fin (s-1)`, as `Fin s` values. -/
def gapI (g' : Fin (s - 1)) : Fin s := ⟨(g' : Nat), by have := g'.isLt; omega⟩

def gapJ (g' : Fin (s - 1)) : Fin s := ⟨(g' : Nat) + 1, by have := g'.isLt; omega⟩

@[simp] lemma gapI_val (g' : Fin (s - 1)) : (gapI s g' : Nat) = (g' : Nat) := rfl
@[simp] lemma gapJ_val (g' : Fin (s - 1)) : (gapJ s g' : Nat) = (g' : Nat) + 1 := rfl

lemma gapI_ne_gapJ (g' : Fin (s - 1)) : gapI s g' ≠ gapJ s g' := by
  intro h
  have hv : (gapI s g' : Nat) = (gapJ s g' : Nat) := congrArg Fin.val h
  rw [gapI_val, gapJ_val] at hv
  omega

/-- The charged-cuts **survival event** for the output gap `g'`: the two output
positions `g'` and `g'+1` receive cards from old positions that are adjacent in
order, i.e. `wordDestFn s w (g'+1) = wordDestFn s w (g') + 1`. -/
def colEvent (w : Fin s → Bool) (g' : Fin (s - 1)) : Prop :=
  (wordDestFn s w (gapJ s g')).val = (wordDestFn s w (gapI s g')).val + 1

instance instDecidableColEvent (w : Fin s → Bool) (g' : Fin (s - 1)) :
    Decidable (colEvent s w g') := by
  show Decidable ((wordDestFn s w (gapJ s g')).val = (wordDestFn s w (gapI s g')).val + 1)
  infer_instance

lemma specWord_lt (i k : Fin s) (h : (k : Nat) < (i : Nat)) : specWord s i k = false :=
  decide_eq_false (by omega)

lemma specWord_ge (i k : Fin s) (h : (i : Nat) < (k : Nat)) : specWord s i k = true :=
  decide_eq_true h

lemma specWord_self (i : Fin s) : specWord s i i = false :=
  decide_eq_false (Nat.lt_irrefl _)

/-- No R-symbol precedes `j = i+1` in `specWord i` (its R-symbols start at `j`). -/
lemma specWord_rCount (i j : Fin s) (h : (j : Nat) = (i : Nat) + 1) :
    rCount s (specWord s i) j = 0 := by
  have hempty : (univ.filter (fun k : Fin s => specWord s i k = true ∧ (k : Nat) < (j : Nat))) = ∅ := by
    rw [filter_eq_empty_iff]
    intro k _ hk2
    rcases hk2 with ⟨hk1, hkj⟩
    have hik : (i : Nat) < (k : Nat) := of_decide_eq_true hk1
    have hj : (j : Nat) = (i : Nat) + 1 := h
    omega
  simp only [rCount, hempty, card_empty]

/-- Every position strictly before `i` is an L-symbol in `specWord i`. -/
lemma specWord_lCount (i : Fin s) : lCount s (specWord s i) i = (i : Nat) := by
  have hset : (univ.filter (fun k : Fin s => ¬ specWord s i k = true ∧ (k : Nat) < (i : Nat))) =
      Finset.Iio i := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def]
    constructor
    · rintro ⟨-, h2⟩; exact h2
    · intro h2
      refine ⟨?_, h2⟩
      show ¬ decide ((i : Nat) < (k : Nat)) = true
      intro hlt
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (of_decide_eq_true hlt) (Nat.le_of_lt h2))
  simp only [lCount, hset, Fin.card_Iio]

/-- The L-symbols of `specWord i` are exactly the positions `≤ i`. -/
lemma specWord_cutOf (i : Fin s) : cutOf s (specWord s i) = (i : Nat) + 1 := by
  have hset : (univ.filter (fun k : Fin s => ¬ specWord s i k = true)) = Finset.Iic i := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]
    constructor
    · intro h1
      by_contra hlt
      have hik : (i : Nat) < (k : Nat) := Nat.lt_of_not_le hlt
      exact h1 (decide_eq_true hik)
    · intro h2
      show ¬ decide ((i : Nat) < (k : Nat)) = true
      intro hlt
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (of_decide_eq_true hlt) h2)
  simp only [cutOf, hset, Fin.card_Iic]

/-- **Local four-case count.**  For every output gap `g'` of a pile of `s ≥ 2`
cards, exactly `2^(s-1) + 1` words keep the two output positions `g'`, `g'+1`
receiving adjacent cards in order.  Proof: split on the two bits
`w (gapI g')`, `w (gapJ g')`.  `LL` and `RR` keep the pair adjacent
automatically (`2^(s-2)` words each, by the fixed-coordinate counts); `LF`
forces the unique `specWord (gapI g')`; `RL` is impossible. -/
theorem card_colEvent (g' : Fin (s - 1)) (hs : 2 ≤ s) :
    (univ.filter (fun w : Fin s → Bool => colEvent s w g')).card = 2 ^ (s - 1) + 1 := by
  -- the event is the disjoint union LL ∪ RR ∪ {specWord}
  have hunion : (univ.filter (fun w : Fin s → Bool => colEvent s w g')) =
      (univ.filter (fun w : Fin s → Bool => w (gapI s g') = false ∧ w (gapJ s g') = false)) ∪
      (univ.filter (fun w : Fin s → Bool => w (gapI s g') = true ∧ w (gapJ s g') = true)) ∪
      ({specWord s (gapI s g')} : Finset (Fin s → Bool)) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
    constructor
    · intro h
      have heq : (wordDestFn s w (gapJ s g')).val = (wordDestFn s w (gapI s g')).val + 1 := h
      rcases eq_or_eq_not (w (gapI s g')) true with h1 | h1 <;>
        rcases eq_or_eq_not (w (gapJ s g')) true with h2 | h2
      · -- w i = true, w j = true (RR)
        exact Or.inl (Or.inr ⟨h1, h2⟩)
      · -- w i = true, w j = false (RL): impossible
        exfalso
        have hvi : (wordDestFn s w (gapI s g')).val = cutOf s w + rCount s w (gapI s g') := by
          rw [wordDestFn_val s w, ite_eq_left h1]
        have hvj : (wordDestFn s w (gapJ s g')).val = lCount s w (gapJ s g') := by
          rw [wordDestFn_val s w, ite_eq_right (not_eq_true_of_eq_false h2)]
        rw [hvi, hvj] at heq
        have hlsucc : lCount s w (gapJ s g') = lCount s w (gapI s g') := by
          rw [lCount_val_succ s w (gapI s g') (gapJ s g') (by rw [gapI_val, gapJ_val])]
          simp [h1]
        rw [hlsucc] at heq
        have hle : lCount s w (gapI s g') ≤ cutOf s w := lCount_le_cutOf s w (gapI s g')
        omega
      · -- w i = false, w j = true (LF): w = specWord
        right
        have hvi : (wordDestFn s w (gapI s g')).val = lCount s w (gapI s g') := by
          rw [wordDestFn_val s w, ite_eq_right (not_eq_true_of_eq_false h1)]
        have hvj : (wordDestFn s w (gapJ s g')).val = cutOf s w + rCount s w (gapJ s g') := by
          rw [wordDestFn_val s w, ite_eq_left h2]
        rw [hvi, hvj] at heq
        have hle : lCount s w (gapI s g') + 1 ≤ cutOf s w := lCount_add_one_le_cutOf s w h1
        have hr0 : rCount s w (gapJ s g') = 0 := by omega
        have hforall : ∀ k : Fin s, (k : Nat) < (gapJ s g' : Nat) → w k = false :=
          rCount_eq_zero_imp s w hr0
        have hl : lCount s w (gapI s g') = cutOf s w - 1 := by omega
        have hgt : ∀ k : Fin s, (gapI s g' : Nat) < (k : Nat) → w k = true :=
          lCount_eq_cut_sub_one_imp s w h1 hl
        apply funext; intro k
        by_cases hki : (gapI s g' : Nat) < (k : Nat)
        · have hwk : w k = true := hgt k hki
          show w k = specWord s (gapI s g') k
          rw [hwk]
          show (true : Bool) = decide ((gapI s g' : Nat) < (k : Nat))
          exact (decide_eq_true hki).symm
        · have hkj : (k : Nat) < (gapJ s g' : Nat) := by
            have h1' : (gapI s g' : Nat) = (g' : Nat) := gapI_val s g'
            have h2' : (gapJ s g' : Nat) = (g' : Nat) + 1 := gapJ_val s g'
            omega
          have hwk : w k = false := hforall k hkj
          show w k = specWord s (gapI s g') k
          rw [hwk]
          show (false : Bool) = decide ((gapI s g' : Nat) < (k : Nat))
          exact (decide_eq_false hki).symm
      · -- w i = false, w j = false (LL)
        exact Or.inl (Or.inl ⟨h1, h2⟩)
    · rintro ((h | h) | h)
      · -- LL: colEvent automatic
        rcases h with ⟨h1, h2⟩
        have hvi : (wordDestFn s w (gapI s g')).val = lCount s w (gapI s g') := by
          rw [wordDestFn_val s w, ite_eq_right (not_eq_true_of_eq_false h1)]
        have hvj : (wordDestFn s w (gapJ s g')).val = lCount s w (gapJ s g') := by
          rw [wordDestFn_val s w, ite_eq_right (not_eq_true_of_eq_false h2)]
        show (wordDestFn s w (gapJ s g')).val = (wordDestFn s w (gapI s g')).val + 1
        rw [hvi, hvj]
        rw [lCount_val_succ s w (gapI s g') (gapJ s g') (by rw [gapI_val, gapJ_val])]
        have hive : (if w (gapI s g') = true then (0:Nat) else 1) = 1 :=
          ite_eq_right (not_eq_true_of_eq_false h1)
        rw [hive]
      · -- RR: colEvent automatic
        rcases h with ⟨h1, h2⟩
        have hvi : (wordDestFn s w (gapI s g')).val = cutOf s w + rCount s w (gapI s g') := by
          rw [wordDestFn_val s w, ite_eq_left h1]
        have hvj : (wordDestFn s w (gapJ s g')).val = cutOf s w + rCount s w (gapJ s g') := by
          rw [wordDestFn_val s w, ite_eq_left h2]
        show (wordDestFn s w (gapJ s g')).val = (wordDestFn s w (gapI s g')).val + 1
        rw [hvi, hvj]
        rw [rCount_val_succ s w (gapI s g') (gapJ s g') (by rw [gapI_val, gapJ_val])]
        have hive : (if w (gapI s g') = true then (1:Nat) else 0) = 1 := ite_eq_left h1
        rw [hive]
        omega
      · -- w = specWord: colEvent via the prefix counts
        subst h
        have hwi : specWord s (gapI s g') (gapI s g') = false := specWord_self s (gapI s g')
        have hwj : specWord s (gapI s g') (gapJ s g') = true :=
          specWord_ge s (gapI s g') (gapJ s g') (by rw [gapI_val, gapJ_val]; omega)
        have hvi : (wordDestFn s (specWord s (gapI s g')) (gapI s g')).val =
            lCount s (specWord s (gapI s g')) (gapI s g') := by
          rw [wordDestFn_val s (specWord s (gapI s g')), ite_eq_right (not_eq_true_of_eq_false hwi)]
        have hvj : (wordDestFn s (specWord s (gapI s g')) (gapJ s g')).val =
            cutOf s (specWord s (gapI s g')) + rCount s (specWord s (gapI s g')) (gapJ s g') := by
          rw [wordDestFn_val s (specWord s (gapI s g')), ite_eq_left hwj]
        show (wordDestFn s (specWord s (gapI s g')) (gapJ s g')).val =
            (wordDestFn s (specWord s (gapI s g')) (gapI s g')).val + 1
        rw [hvi, hvj, specWord_lCount s (gapI s g'), specWord_cutOf s (gapI s g'),
            specWord_rCount s (gapI s g') (gapJ s g') (by rw [gapI_val, gapJ_val])]
  -- cards of the three pieces
  have hLL : (univ.filter (fun w : Fin s → Bool =>
      w (gapI s g') = false ∧ w (gapJ s g') = false)).card = 2 ^ (s - 2) :=
    card_bool_two_fixed_same s (gapI s g') (gapJ s g') (gapI_ne_gapJ s g') false hs
  have hRR : (univ.filter (fun w : Fin s → Bool =>
      w (gapI s g') = true ∧ w (gapJ s g') = true)).card = 2 ^ (s - 2) :=
    card_bool_two_fixed_same s (gapI s g') (gapJ s g') (gapI_ne_gapJ s g') true hs
  have hspec : ({specWord s (gapI s g')} : Finset (Fin s → Bool)).card = 1 :=
    card_singleton _
  -- pairwise disjointness
  have hdisjLLRR : Disjoint
      (univ.filter (fun w : Fin s → Bool => w (gapI s g') = false ∧ w (gapJ s g') = false))
      (univ.filter (fun w : Fin s → Bool => w (gapI s g') = true ∧ w (gapJ s g') = true)) := by
    rw [disjoint_left]; intro w hw hwn
    simp only [mem_filter, mem_univ, true_and] at hw hwn
    rcases hw with ⟨h1, -⟩; rcases hwn with ⟨h2, -⟩
    exact absurd (h1.symm.trans h2) (by decide)
  have hdisjLLspec : Disjoint
      (univ.filter (fun w : Fin s → Bool => w (gapI s g') = false ∧ w (gapJ s g') = false))
      ({specWord s (gapI s g')} : Finset (Fin s → Bool)) := by
    rw [disjoint_left]; intro w hw hwn
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at hw hwn
    rcases hw with ⟨-, hwj⟩
    subst hwn
    have hwj' : specWord s (gapI s g') (gapJ s g') = true :=
      specWord_ge s (gapI s g') (gapJ s g') (by rw [gapI_val, gapJ_val]; omega)
    exact absurd (hwj.symm.trans hwj') (by decide)
  have hdisjRRspec : Disjoint
      (univ.filter (fun w : Fin s → Bool => w (gapI s g') = true ∧ w (gapJ s g') = true))
      ({specWord s (gapI s g')} : Finset (Fin s → Bool)) := by
    rw [disjoint_left]; intro w hw hwn
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at hw hwn
    rcases hw with ⟨hwi, -⟩
    subst hwn
    have hwi' : specWord s (gapI s g') (gapI s g') = false := specWord_self s (gapI s g')
    exact absurd (hwi.symm.trans hwi') (by decide)
  have hdisj12 : Disjoint
      ((univ.filter (fun w : Fin s → Bool => w (gapI s g') = false ∧ w (gapJ s g') = false)) ∪
        (univ.filter (fun w : Fin s → Bool => w (gapI s g') = true ∧ w (gapJ s g') = true)))
      ({specWord s (gapI s g')} : Finset (Fin s → Bool)) :=
    Finset.disjoint_union_left.mpr ⟨hdisjLLspec, hdisjRRspec⟩
  -- assemble
  rw [hunion, card_union_of_disjoint hdisj12, card_union_of_disjoint hdisjLLRR, hspec, hLL, hRR]
  have hpow : 2 ^ (s - 1) = 2 * 2 ^ (s - 2) := by
    have h1 : s - 2 + 1 = s - 1 := by omega
    calc 2 ^ (s - 1) = 2 ^ (s - 2 + 1) := by rw [h1]
      _ = 2 * 2 ^ (s - 2) := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
  omega

/-- **Pivot identity** (a Vandermonde-style convolution; this is the missing
binomial input for the row count of the gap kernel `A`, increment E2): for all
`a`, `b`, `n`,

`∑ j ∈ range (n+1), C(j, a) * C(n - j, b) = C(n + 1, a + b + 1)`.

Combinatorial content: classify the `(a+b+1)`-element subsets of
`{0, …, n}` by the position `j` of their `(a+1)`-st smallest element — `a`
elements below `j` (`C(j, a)` ways) and `b` elements above (`C(n - j, b)`
ways).

Inductive proof, on `n` with the second index generalized: the step splits on
that index.  Index `0` is the hockey-stick identity `Nat.sum_Icc_choose`; for
index `c+1` the `j = n+1` term vanishes, Pascal's rule
`Nat.choose_succ_succ'` splits `C(n+1-j, c+1)`, and the two induction
hypotheses recombine via Pascal once more. -/
lemma choose_pivot_sum (a b n : Nat) :
    (∑ j ∈ range (n + 1), j.choose a * (n - j).choose b)
      = (n + 1).choose (a + b + 1) := by
  have key : ∀ (m c : Nat),
      (∑ j ∈ range (m + 1), j.choose a * (m - j).choose c)
        = (m + 1).choose (a + c + 1) := by
    intro m
    induction m with
    | zero =>
      intro c
      simp
      rcases a with _ | a <;> rcases c with _ | c
      · decide
      · simp
        exact (choose_eq_zero_of_lt (by omega)).symm
      · simp
        exact (choose_eq_zero_of_lt (by omega)).symm
      · simp
        exact (choose_eq_zero_of_lt (by omega)).symm
    | succ m ih =>
      intro c
      rcases c with _ | c
      · -- index `0`: hockey-stick identity
        simp only [choose_zero_right, mul_one]
        have hsub : Icc a (m + 1) ⊆ range (m + 1 + 1) := by
          intro j hj
          simp only [mem_Icc, mem_range] at hj ⊢
          omega
        have hzero : ∀ j ∈ range (m + 1 + 1), j ∉ Icc a (m + 1) → j.choose a = 0 := by
          intro j hj hni
          simp only [mem_range, mem_Icc] at hj hni
          exact choose_eq_zero_of_lt (by omega)
        have h1 : (∑ j ∈ range (m + 1 + 1), j.choose a)
            = ∑ j ∈ Icc a (m + 1), j.choose a :=
          (Finset.sum_subset hsub hzero).symm
        rw [h1, sum_Icc_choose]
      · -- index `c+1`: peel off `j = m+1`, Pascal, two induction hypotheses
        rw [Finset.sum_range_succ]
        have hlast : (m + 1).choose a * (m + 1 - (m + 1)).choose (c + 1) = 0 := by
          rw [show m + 1 - (m + 1) = 0 from by omega,
            choose_eq_zero_of_lt (by omega : 0 < c + 1)]
          exact Nat.mul_zero _
        rw [hlast, add_zero]
        have hpascal : ∀ j ∈ range (m + 1),
            j.choose a * (m + 1 - j).choose (c + 1)
              = j.choose a * (m - j).choose c + j.choose a * (m - j).choose (c + 1) := by
          intro j hj
          simp only [mem_range] at hj
          rw [show m + 1 - j = m - j + 1 from by omega, choose_succ_succ']
          ring
        rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib, ih c, ih (c + 1)]
        rw [show a + (c + 1) + 1 = (a + c + 1) + 1 from by omega]
        exact (choose_succ_succ' (m + 1) (a + c + 1)).symm
  exact key n b

/-! ### Row count: the non-local three-case survival characterization

The **row sum** (fixed input gap `g`) counts the words for which cards `g` and
`g+1` are dealt to consecutive output positions *in order*.  Unlike the column
count, the event is **non-local**: it depends on how the L/R symbols are
arranged around the witnessing output gap pair.  This increment characterizes
it as a three-case trichotomy:

* `FF` — an L-symbol pair at output positions `k`, `k+1` with exactly `g`
  L-symbols strictly before `k`: both cards are dealt from the left pile;
* **boundary** — `w = specWord (gapI g)`, so `cutOf w = g+1`: card `g` is the
  last left-pile card and card `g+1` the first right-pile card;
* `TT` — an R-symbol pair at output positions `k`, `k+1` with
  `cutOf w + rCount w k = g`: both cards are dealt from the right pile.

The `FT` pair is impossible (`lCount ≤ cutOf ≤ g` blocks the required
`lCount = g+1`), and the `TF` pair forces the boundary word: `lCount i = g`
with `w i = false` and `cutOf + rCount i = g+1` pins `i = g`, `cutOf = g+1`,
all positions `≤ g` are L-symbols and all positions `> g` are R-symbols. -/

/-- Charged-cuts **survival event** for input gap `g`: cards `g` and `g+1`
are dealt to consecutive output positions in order. -/
def rowEvent (w : Fin s → Bool) (g : Fin (s - 1)) : Prop :=
  ∃ k : Fin (s - 1),
    (wordDestFn s w (gapI s k)).val = (g : Nat) ∧
    (wordDestFn s w (gapJ s k)).val = (g : Nat) + 1

instance instDecidableRowEvent (w : Fin s → Bool) (g : Fin (s - 1)) :
    Decidable (rowEvent s w g) := by
  show Decidable (∃ k : Fin (s - 1),
    (wordDestFn s w (gapI s k)).val = (g : Nat) ∧
    (wordDestFn s w (gapJ s k)).val = (g : Nat) + 1)
  infer_instance

/-- L-symbols and R-symbols strictly before a position partition the prefix:
their counts sum to the position value. -/
lemma lCount_add_rCount (w : Fin s → Bool) (i : Fin s) :
    lCount s w i + rCount s w i = (i : Nat) := by
  have hunion : (univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (i : Nat))) ∪
      (univ.filter (fun k : Fin s => w k = true ∧ (k : Nat) < (i : Nat))) =
      Finset.Iio i := by
    ext k
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def]
    constructor
    · rintro (⟨-, h2⟩ | ⟨-, h2⟩)
      · exact h2
      · exact h2
    · intro h2
      by_cases hw : w k = true
      · exact Or.inr ⟨hw, h2⟩
      · exact Or.inl ⟨hw, h2⟩
  have hdisj : Disjoint
      (univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (i : Nat)))
      (univ.filter (fun k : Fin s => w k = true ∧ (k : Nat) < (i : Nat))) := by
    rw [disjoint_left]
    intro k hk1 hk2
    simp only [mem_filter, mem_univ, true_and] at hk1 hk2
    exact hk1.1 hk2.1
  calc lCount s w i + rCount s w i
      = (univ.filter (fun k : Fin s => ¬ w k = true ∧ (k : Nat) < (i : Nat))).card +
          (univ.filter (fun k : Fin s => w k = true ∧ (k : Nat) < (i : Nat))).card := rfl
    _ = (Finset.Iio i).card := by rw [← card_union_of_disjoint hdisj, hunion]
    _ = (i : Nat) := Fin.card_Iio i

/-- The count of L-symbols strictly before a position is at most the position
value. -/
lemma lCount_le_val (w : Fin s → Bool) (i : Fin s) : lCount s w i ≤ (i : Nat) := by
  have h := lCount_add_rCount s w i
  have hr : 0 ≤ rCount s w i := Nat.zero_le _
  omega

/-- If `lCount s w i` equals the position value, every position strictly
before `i` is an L-symbol. -/
lemma lCount_eq_val_imp (w : Fin s → Bool) {i : Fin s} (hl : lCount s w i = (i : Nat)) :
    ∀ k : Fin s, (k : Nat) < (i : Nat) → w k = false := by
  intro k hk
  by_contra hwk
  have hwk' : w k = true := by
    cases h : w k <;> simp_all
  have hsub : (univ.filter (fun m : Fin s => ¬ w m = true ∧ (m : Nat) < (i : Nat))) ∪ {k}
      ⊆ Finset.Iio i := by
    intro m hm
    simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def] at hm ⊢
    rcases hm with (⟨-, hm2⟩ | hmk)
    · exact hm2
    · subst hmk
      exact hk
  have hdisj : Disjoint
      (univ.filter (fun m : Fin s => ¬ w m = true ∧ (m : Nat) < (i : Nat))) ({k} : Finset (Fin s)) := by
    rw [disjoint_left]
    intro m hm hmk
    simp only [mem_singleton] at hmk
    subst hmk
    simp only [mem_filter, mem_univ, true_and] at hm
    exact hm.1 hwk'
  have hle : lCount s w i + 1 ≤ (i : Nat) := by
    calc lCount s w i + 1
        = (univ.filter (fun m : Fin s => ¬ w m = true ∧ (m : Nat) < (i : Nat))).card +
            ({k} : Finset (Fin s)).card := by simp only [lCount, card_singleton]
      _ = (univ.filter (fun m : Fin s => ¬ w m = true ∧ (m : Nat) < (i : Nat)) ∪ {k}).card :=
            (card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.Iio i).card := card_le_card hsub
      _ = (i : Nat) := Fin.card_Iio i
  omega

/-- The boundary word `specWord (gapI g)` satisfies the row event for input
gap `g`: card `g` is the last left-pile card and card `g+1` the first
right-pile card, so they stay adjacent in order. -/
lemma specWord_rowEvent (g : Fin (s - 1)) : rowEvent s (specWord s (gapI s g)) g := by
  refine ⟨g, ?_, ?_⟩
  · rw [wordDestFn_val s (specWord s (gapI s g)),
      ite_eq_right (not_eq_true_of_eq_false (specWord_self s (gapI s g)))]
    rw [specWord_lCount, gapI_val]
  · have hwt : specWord s (gapI s g) (gapJ s g) = true :=
      specWord_ge s (gapI s g) (gapJ s g) (by rw [gapI_val, gapJ_val]; omega)
    rw [wordDestFn_val s (specWord s (gapI s g)), ite_eq_left hwt, specWord_cutOf,
      specWord_rCount s (gapI s g) (gapJ s g) (by rw [gapI_val, gapJ_val]), gapI_val]

/-- **Row-event trichotomy.**  The survival event for input gap `g` holds for
word `w` exactly when one of three cases holds: an `FF` L-symbol pair with
`lCount = g` (both cards from the left pile), the boundary word
`specWord (gapI g)` (cut exactly `g+1`), or a `TT` R-symbol pair with
`cutOf + rCount = g` (both cards from the right pile). -/
theorem rowEvent_iff (w : Fin s → Bool) (g : Fin (s - 1)) :
    rowEvent s w g ↔
      (∃ k : Fin (s - 1), w (gapI s k) = false ∧ w (gapJ s k) = false ∧
        lCount s w (gapI s k) = (g : Nat))
    ∨ (w = specWord s (gapI s g))
    ∨ (∃ k : Fin (s - 1), w (gapI s k) = true ∧ w (gapJ s k) = true ∧
      cutOf s w + rCount s w (gapI s k) = (g : Nat)) := by
  constructor
  · -- the row event implies one of the three cases
    rintro ⟨k, hdi, hdj⟩
    have hij : (gapJ s k : Nat) = (gapI s k : Nat) + 1 := by rw [gapI_val, gapJ_val]
    by_cases hwi : w (gapI s k) = true
    · rw [wordDestFn_val s w, ite_eq_left hwi] at hdi
      by_cases hwj : w (gapJ s k) = true
      · exact Or.inr (Or.inr ⟨k, hwi, hwj, hdi⟩)
      · -- FT pair: impossible
        rw [wordDestFn_val s w, ite_eq_right hwj] at hdj
        have hlc : lCount s w (gapJ s k) = lCount s w (gapI s k) := by
          rw [lCount_val_succ s w (gapI s k) (gapJ s k) hij, ite_eq_left hwi, Nat.add_zero]
        have hle : lCount s w (gapI s k) ≤ cutOf s w := lCount_le_cutOf s w (gapI s k)
        exfalso
        omega
    · -- w i = false: dest i = lCount i = g
      have hwif : w (gapI s k) = false := by
        cases h : w (gapI s k) <;> simp_all
      rw [wordDestFn_val s w, ite_eq_right hwi] at hdi
      by_cases hwj : w (gapJ s k) = true
      · -- TF pair: the boundary word
        rw [wordDestFn_val s w, ite_eq_left hwj] at hdj
        have hrc : rCount s w (gapJ s k) = rCount s w (gapI s k) := by
          rw [rCount_val_succ s w (gapI s k) (gapJ s k) hij, ite_eq_right hwi, Nat.add_zero]
        rw [hrc] at hdj
        have hlr : lCount s w (gapI s k) + rCount s w (gapI s k) = (gapI s k : Nat) :=
          lCount_add_rCount s w (gapI s k)
        have hge : lCount s w (gapI s k) + 1 ≤ cutOf s w := lCount_add_one_le_cutOf s w hwif
        have hle : lCount s w (gapI s k) ≤ (gapI s k : Nat) := lCount_le_val s w (gapI s k)
        have hr0 : rCount s w (gapI s k) = 0 := by omega
        have hcut1 : cutOf s w = (g : Nat) + 1 := by omega
        have hvi : (gapI s k : Nat) = (g : Nat) := by omega
        have hspec : w = specWord s (gapI s g) := by
          have hik : gapI s k = gapI s g := by
            have h1 := gapI_val s k
            have h2 := gapI_val s g
            exact Fin.ext (by omega)
          rw [← hik]
          have hl' : lCount s w (gapI s k) = (gapI s k : Nat) := by omega
          have hcut' : lCount s w (gapI s k) = cutOf s w - 1 := by omega
          funext m
          rcases lt_trichotomy (m : Nat) (gapI s k : Nat) with hlt | heq | hgt
          · have hwm : w m = false := lCount_eq_val_imp s w hl' m hlt
            rw [hwm, specWord_lt s (gapI s k) m hlt]
          · have hmk : m = gapI s k := Fin.ext heq
            subst hmk
            rw [hwif, specWord_self]
          · have hwm : w m = true :=
              lCount_eq_cut_sub_one_imp s w hwif hcut' m hgt
            rw [hwm, specWord_ge s (gapI s k) m hgt]
        exact Or.inr (Or.inl hspec)
      · -- FF pair
        exact Or.inl ⟨k, hwif, by
          cases h : w (gapJ s k) <;> simp_all, hdi⟩
  · -- each case implies the row event
    rintro (hFF | hBnd | hTT)
    · rcases hFF with ⟨k, hwfi, hwfj, hl⟩
      refine ⟨k, ?_, ?_⟩
      · rw [wordDestFn_val s w, ite_eq_right (not_eq_true_of_eq_false hwfi)]
        exact hl
      · rw [wordDestFn_val s w, ite_eq_right (not_eq_true_of_eq_false hwfj)]
        rw [lCount_val_succ s w (gapI s k) (gapJ s k) (by rw [gapI_val, gapJ_val])]
        rw [hl, ite_eq_right (not_eq_true_of_eq_false hwfi)]
    · subst hBnd
      exact specWord_rowEvent s g
    · rcases hTT with ⟨k, hwiti, hwitj, hcr⟩
      refine ⟨k, ?_, ?_⟩
      · rw [wordDestFn_val s w, ite_eq_left hwiti]
        exact hcr
      · rw [wordDestFn_val s w, ite_eq_left hwitj]
        rw [rCount_val_succ s w (gapI s k) (gapJ s k) (by rw [gapI_val, gapJ_val])]
        rw [ite_eq_left hwiti]
        omega

/-! ### Row count, part 2: the FF fiber bijection

The per-cut `FF` count splits each fiber by its L-symbol set: a word with an
`FF` witness `i` (L-symbols at `i` and `i+1`, exactly `g` L-symbols before
`i`) and `cutOf = c` is determined by the pair `(S, T)` of its g L-symbols
before `i` and its `c-g-2` L-symbols in the tail `[i+2, s)`.  This increment
builds the reconstruction map `ffWord` and the fiber count
`C(k,g) · C(s-k-2, c-g-2)`. -/

/-- L-symbol decomposition at a fixed L-position pair: if `w i = w j = false`
and `j = i+1`, then the L-symbols are the `lCount i` before `i`, plus `i` and
`j` themselves, plus the tail L-symbols at or after `i+2`. -/
lemma cutOf_eq_lCount_add_two_add_tail (w : Fin s → Bool) {i j : Fin s}
    (hij : (j : Nat) = (i : Nat) + 1) (hwi : w i = false) (hwj : w j = false) :
    cutOf s w = lCount s w i + 2 +
      (univ.filter (fun m : Fin s => ¬ w m = true ∧ (i : Nat) + 2 ≤ (m : Nat))).card := by
  set A := univ.filter (fun m : Fin s => ¬ w m = true ∧ (m : Nat) < (i : Nat)) with hA
  set B := univ.filter (fun m : Fin s => ¬ w m = true ∧ (i : Nat) + 2 ≤ (m : Nat)) with hB
  have hwi' : ¬ w i = true := not_eq_true_of_eq_false hwi
  have hwj' : ¬ w j = true := not_eq_true_of_eq_false hwj
  have hunion : A ∪ {i} ∪ {j} ∪ B = univ.filter (fun m : Fin s => ¬ w m = true) := by
    ext m
    simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and, hA, hB]
    constructor
    · rintro (((h1 | h2) | h3) | h4)
      · exact h1.1
      · rw [h2]; exact hwi'
      · rw [h3]; exact hwj'
      · exact h4.1
    · intro hm
      by_cases hmi : (m : Nat) < (i : Nat)
      · exact Or.inl (Or.inl (Or.inl ⟨hm, hmi⟩))
      · by_cases hmj : (m : Nat) = (i : Nat)
        · exact Or.inl (Or.inl (Or.inr (Fin.ext hmj)))
        · by_cases hmt : (i : Nat) + 2 ≤ (m : Nat)
          · exact Or.inr ⟨hm, hmt⟩
          · have hjm : (m : Nat) = (j : Nat) := by omega
            exact Or.inl (Or.inr (Fin.ext hjm))
  have h1 : Disjoint A ({i} : Finset (Fin s)) := by
    rw [disjoint_left]; intro m hm hmi
    simp only [mem_singleton] at hmi
    have hmi' : (m : Nat) = (i : Nat) := congrArg Fin.val hmi
    simp only [mem_filter, mem_univ, true_and, hA] at hm
    omega
  have h2 : Disjoint A ({j} : Finset (Fin s)) := by
    rw [disjoint_left]; intro m hm hjm
    simp only [mem_singleton] at hjm
    have hjm' : (m : Nat) = (j : Nat) := congrArg Fin.val hjm
    simp only [mem_filter, mem_univ, true_and, hA] at hm
    omega
  have h3 : Disjoint A B := by
    rw [disjoint_left]; intro m hm hb
    simp only [mem_filter, mem_univ, true_and, hA, hB] at hm hb
    omega
  have h4 : Disjoint ({i} : Finset (Fin s)) ({j} : Finset (Fin s)) := by
    rw [disjoint_left]; intro m hmi hjm
    simp only [mem_singleton] at hmi hjm
    have h1' : (m : Nat) = (i : Nat) := congrArg Fin.val hmi
    have h2' : (m : Nat) = (j : Nat) := congrArg Fin.val hjm
    omega
  have h5 : Disjoint ({i} : Finset (Fin s)) B := by
    rw [disjoint_left]; intro m hmi hb
    simp only [mem_singleton] at hmi
    have hmi' : (m : Nat) = (i : Nat) := congrArg Fin.val hmi
    simp only [mem_filter, mem_univ, true_and, hB] at hb
    omega
  have h6 : Disjoint ({j} : Finset (Fin s)) B := by
    rw [disjoint_left]; intro m hjm hb
    simp only [mem_singleton] at hjm
    have hjm' : (m : Nat) = (j : Nat) := congrArg Fin.val hjm
    simp only [mem_filter, mem_univ, true_and, hB] at hb
    omega
  have h12 : Disjoint (A ∪ {i}) ({j} : Finset (Fin s)) := by
    rw [Finset.disjoint_union_left]
    exact ⟨h2, h4⟩
  have h123 : Disjoint (A ∪ {i} ∪ {j}) B := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_union_left.mpr ⟨h3, h5⟩, h6⟩
  have hAl : A.card = lCount s w i := rfl
  have hBl : B.card = (univ.filter (fun m : Fin s => ¬ w m = true ∧ (i : Nat) + 2 ≤ (m : Nat))).card := rfl
  calc cutOf s w
      = (univ.filter (fun m : Fin s => ¬ w m = true)).card := rfl
    _ = (A ∪ {i} ∪ {j} ∪ B).card := by rw [← hunion]
    _ = ((A ∪ {i} ∪ {j}) ∪ B).card := by rw [Finset.union_assoc]
    _ = (A ∪ {i} ∪ {j}).card + B.card := card_union_of_disjoint h123
    _ = (A ∪ {i}).card + ({j} : Finset (Fin s)).card + B.card := by
        rw [card_union_of_disjoint h12]
    _ = A.card + ({i} : Finset (Fin s)).card + ({j} : Finset (Fin s)).card + B.card := by
        rw [card_union_of_disjoint h1]
    _ = lCount s w i + 1 + 1 +
        (univ.filter (fun m : Fin s => ¬ w m = true ∧ (i : Nat) + 2 ≤ (m : Nat))).card := by
        simp only [card_singleton, hAl, hBl]
    _ = lCount s w i + 2 +
        (univ.filter (fun m : Fin s => ¬ w m = true ∧ (i : Nat) + 2 ≤ (m : Nat))).card := by
        omega

/-- Reconstruct a word from its L-symbol data: `ffWord i j S T` has L-symbol
set exactly `S ∪ {i} ∪ {j} ∪ T` (R-symbols everywhere else). -/
def ffWord (i j : Fin s) (S T : Finset (Fin s)) : Fin s → Bool :=
  fun m => decide (¬ (m ∈ S ∨ m = i ∨ m = j ∨ m ∈ T))

lemma ffWord_not_eq_true (i j : Fin s) (S T : Finset (Fin s)) (m : Fin s) :
    (¬ ffWord s i j S T m = true) ↔ (m ∈ S ∨ m = i ∨ m = j ∨ m ∈ T) := by
  constructor
  · intro h
    by_contra hd
    have hf : ffWord s i j S T m = true := decide_eq_true hd
    exact h hf
  · intro hd
    have hf : ffWord s i j S T m = false := decide_eq_false (not_not.mpr hd)
    rw [hf]
    simp

/-- **FF fiber bijection (image = fiber).**  For `j = i+1` and `g+2 ≤ c`, the
reconstruction map `ffWord i j` maps the pairs `(S, T)` — a `g`-subset `S` of
the prefix `[0, i)` and a `(c-g-2)`-subset `T` of the tail `[i+2, s)` — onto
exactly the words with `cutOf = c`, L-symbols at `i` and `j`, and exactly `g`
L-symbols before `i`. -/
lemma ffWord_image_eq_filter (g c : Nat) {i j : Fin s} (hij : (j : Nat) = (i : Nat) + 1)
    (hc : g + 2 ≤ c) :
    Finset.image (fun p : Finset (Fin s) × Finset (Fin s) => ffWord s i j p.1 p.2)
      (Finset.powersetCard g (Finset.Iio i)
        ×ˢ Finset.powersetCard (c - g - 2)
          (univ.filter (fun m : Fin s => (i : Nat) + 2 ≤ (m : Nat))))
    = univ.filter (fun w : Fin s → Bool =>
        cutOf s w = c ∧ w i = false ∧ w j = false ∧ lCount s w i = g) := by
  ext w
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨S, T⟩, hmn, hw⟩
    obtain ⟨hSpm, hTpm⟩ := Finset.mem_product.mp hmn
    rcases Finset.mem_powersetCard.mp hSpm with ⟨hS_sub, hS_card⟩
    rcases Finset.mem_powersetCard.mp hTpm with ⟨hT_sub, hT_card⟩
    have hw' : ffWord s i j S T = w := hw
    have hwi : w i = false := by
      rw [← hw']
      show decide (¬ (i ∈ S ∨ i = i ∨ i = j ∨ i ∈ T)) = false
      exact decide_eq_false (fun h => h (Or.inr (Or.inl rfl)))
    have hwj : w j = false := by
      rw [← hw']
      show decide (¬ (j ∈ S ∨ j = i ∨ j = j ∨ j ∈ T)) = false
      exact decide_eq_false (fun h => h (Or.inr (Or.inr (Or.inl rfl))))
    have hl : lCount s w i = g := by
      have hfilter : univ.filter (fun m : Fin s => ¬ w m = true ∧ (m : Nat) < (i : Nat)) = S := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hnw, hmlt⟩
          rw [← hw'] at hnw
          rcases (ffWord_not_eq_true s i j S T m).mp hnw with (hmS | hmi | hmj | hmT)
          · exact hmS
          · exfalso; have hmi' : (m : Nat) = (i : Nat) := congrArg Fin.val hmi; omega
          · exfalso; have hmj' : (m : Nat) = (j : Nat) := congrArg Fin.val hmj; omega
          · exfalso
            have hmtail : (i : Nat) + 2 ≤ (m : Nat) := (Finset.mem_filter.mp (hT_sub hmT)).2
            omega
        · intro hmS
          refine ⟨?_, Fin.lt_def.mp (Finset.mem_Iio.mp (hS_sub hmS))⟩
          rw [← hw', ffWord_not_eq_true]
          exact Or.inl hmS
      show (univ.filter (fun m : Fin s => ¬ w m = true ∧ (m : Nat) < (i : Nat))).card = g
      rw [hfilter, hS_card]
    refine ⟨?_, hwi, hwj, hl⟩
    · have hB : univ.filter (fun m : Fin s => ¬ w m = true ∧ (i : Nat) + 2 ≤ (m : Nat)) = T := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hnw, hmt⟩
          rw [← hw'] at hnw
          rcases (ffWord_not_eq_true s i j S T m).mp hnw with (hmS | hmi | hmj | hmT)
          · exfalso; have hmlt : (m : Nat) < (i : Nat) :=
              Fin.lt_def.mp (Finset.mem_Iio.mp (hS_sub hmS)); omega
          · exfalso; have hmi' : (m : Nat) = (i : Nat) := congrArg Fin.val hmi; omega
          · exfalso; have hmj' : (m : Nat) = (j : Nat) := congrArg Fin.val hmj; omega
          · exact hmT
        · intro hmT
          refine ⟨?_, (Finset.mem_filter.mp (hT_sub hmT)).2⟩
          rw [← hw', ffWord_not_eq_true]
          exact Or.inr (Or.inr (Or.inr hmT))
      have hdec := cutOf_eq_lCount_add_two_add_tail s w hij hwi hwj
      rw [hdec, hB, hl, hT_card]
      omega
  · intro hw
    rcases hw with ⟨hcut, hwif, hwjf, hlw⟩
    set Sw := univ.filter (fun m : Fin s => ¬ w m = true ∧ (m : Nat) < (i : Nat)) with hSw
    set Tw := univ.filter (fun m : Fin s => ¬ w m = true ∧ (i : Nat) + 2 ≤ (m : Nat)) with hTw
    refine ⟨(Sw, Tw), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
        Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro m hm
        exact Finset.mem_Iio.mpr ((Finset.mem_filter.mp hm).2.2)
      · have : Sw.card = lCount s w i := rfl
        rw [this, hlw]
      · intro m hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, (Finset.mem_filter.mp hm).2.2⟩
      · have hdec := cutOf_eq_lCount_add_two_add_tail s w hij hwif hwjf
        have h := hdec
        rw [hlw, hcut] at h
        show Tw.card = c - g - 2
        rw [hTw]
        omega
    · funext m
      have hkey : (m ∈ Sw ∨ m = i ∨ m = j ∨ m ∈ Tw) ↔ w m = false := by
        constructor
        · rintro (hmS | hmi | hmj | hmT)
          · exact Bool.eq_false_of_not_eq_true ((Finset.mem_filter.mp hmS).2.1)
          · rw [hmi]; exact hwif
          · rw [hmj]; exact hwjf
          · exact Bool.eq_false_of_not_eq_true ((Finset.mem_filter.mp hmT).2.1)
        · intro hwf
          rcases lt_trichotomy (m : Nat) (i : Nat) with hlt | heq | hgt
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ m,
              ⟨not_eq_true_of_eq_false hwf, hlt⟩⟩)
          · exact Or.inr (Or.inl (Fin.ext heq))
          · by_cases hmji : (m : Nat) = (i : Nat) + 1
            · exact Or.inr (Or.inr (Or.inl (Fin.ext (by omega))))
            · have hmt : (i : Nat) + 2 ≤ (m : Nat) := by omega
              exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ m,
                  ⟨not_eq_true_of_eq_false hwf, hmt⟩⟩)))
      have h3 : (ffWord s i j Sw Tw m = false) ↔ (w m = false) := by
        constructor
        · intro hff
          have hnt : ¬ ffWord s i j Sw Tw m = true := by
            intro h
            rw [hff] at h
            exact absurd h (by decide)
          exact hkey.mp ((ffWord_not_eq_true s i j Sw Tw m).mp hnt)
        · intro hwf
          exact Bool.eq_false_of_not_eq_true
            ((ffWord_not_eq_true s i j Sw Tw m).mpr (hkey.mpr hwf))
      by_cases hfc : ffWord s i j Sw Tw m = true
      · have hwmt : w m = true := by
          by_contra hwn
          have hff : ffWord s i j Sw Tw m = false := h3.mpr (Bool.eq_false_of_not_eq_true hwn)
          rw [hff] at hfc
          exact absurd hfc (by decide)
        rw [hwmt]
        exact hfc
      · have hff : ffWord s i j Sw Tw m = false := Bool.eq_false_of_not_eq_true hfc
        rw [hff, h3.mp hff]

/-- **FF fiber bijection (injectivity).**  On the prefix/tail powerset product,
`ffWord i j` is injective: the pair `(S, T)` is recoverable from the word as
its L-symbols before `i` and its L-symbols in the tail. -/
lemma ffWord_injOn (g c : Nat) {i j : Fin s} (hij : (j : Nat) = (i : Nat) + 1) :
    Set.InjOn (fun p : Finset (Fin s) × Finset (Fin s) => ffWord s i j p.1 p.2)
      (↑(Finset.powersetCard g (Finset.Iio i)
        ×ˢ Finset.powersetCard (c - g - 2)
          (univ.filter (fun m : Fin s => (i : Nat) + 2 ≤ (m : Nat)))) :
        Set (Finset (Fin s) × Finset (Fin s))) := by
  rintro ⟨S, T⟩ hmn ⟨S', T'⟩ hmn' hF
  simp only [Finset.mem_coe] at hmn hmn'
  obtain ⟨hSpm, hTpm⟩ := Finset.mem_product.mp hmn
  obtain ⟨hSp'm, hTpm'⟩ := Finset.mem_product.mp hmn'
  rcases Finset.mem_powersetCard.mp hSpm with ⟨hS_sub, hS_card⟩
  rcases Finset.mem_powersetCard.mp hTpm with ⟨hT_sub, hT_card⟩
  rcases Finset.mem_powersetCard.mp hSp'm with ⟨hS'_sub, hS'_card⟩
  rcases Finset.mem_powersetCard.mp hTpm' with ⟨hT'_sub, hT'_card⟩
  have hF' : ffWord s i j S T = ffWord s i j S' T' := hF
  have hSS' : S = S' := by
    ext m
    constructor
    · intro hmS
      have hmlt : (m : Nat) < (i : Nat) := Fin.lt_def.mp (Finset.mem_Iio.mp (hS_sub hmS))
      have h1 : ¬ ffWord s i j S T m = true := by
        rw [ffWord_not_eq_true]; exact Or.inl hmS
      rw [hF'] at h1
      rcases (ffWord_not_eq_true s i j S' T' m).mp h1 with (hmS' | hmi | hmj | hmT')
      · exact hmS'
      · exfalso; have hmi' : (m : Nat) = (i : Nat) := congrArg Fin.val hmi; omega
      · exfalso; have hmj' : (m : Nat) = (j : Nat) := congrArg Fin.val hmj; omega
      · exfalso
        have hmtail : (i : Nat) + 2 ≤ (m : Nat) := (Finset.mem_filter.mp (hT'_sub hmT')).2
        omega
    · intro hmS'
      have hmlt : (m : Nat) < (i : Nat) := Fin.lt_def.mp (Finset.mem_Iio.mp (hS'_sub hmS'))
      have h1 : ¬ ffWord s i j S' T' m = true := by
        rw [ffWord_not_eq_true]; exact Or.inl hmS'
      rw [← hF'] at h1
      rcases (ffWord_not_eq_true s i j S T m).mp h1 with (hmS | hmi | hmj | hmT)
      · exact hmS
      · exfalso; have hmi' : (m : Nat) = (i : Nat) := congrArg Fin.val hmi; omega
      · exfalso; have hmj' : (m : Nat) = (j : Nat) := congrArg Fin.val hmj; omega
      · exfalso
        have hmtail : (i : Nat) + 2 ≤ (m : Nat) := (Finset.mem_filter.mp (hT_sub hmT)).2
        omega
  have hTT' : T = T' := by
    ext m
    constructor
    · intro hmT
      have hmt : (i : Nat) + 2 ≤ (m : Nat) := (Finset.mem_filter.mp (hT_sub hmT)).2
      have h1 : ¬ ffWord s i j S T m = true := by
        rw [ffWord_not_eq_true]; exact Or.inr (Or.inr (Or.inr hmT))
      rw [hF'] at h1
      rcases (ffWord_not_eq_true s i j S' T' m).mp h1 with (hmS' | hmi | hmj | hmT')
      · exfalso
        have hmlt : (m : Nat) < (i : Nat) := Fin.lt_def.mp (Finset.mem_Iio.mp (hS'_sub hmS'))
        omega
      · exfalso; have hmi' : (m : Nat) = (i : Nat) := congrArg Fin.val hmi; omega
      · exfalso; have hmj' : (m : Nat) = (j : Nat) := congrArg Fin.val hmj; omega
      · exact hmT'
    · intro hmT'
      have hmt : (i : Nat) + 2 ≤ (m : Nat) := (Finset.mem_filter.mp (hT'_sub hmT')).2
      have h1 : ¬ ffWord s i j S' T' m = true := by
        rw [ffWord_not_eq_true]; exact Or.inr (Or.inr (Or.inr hmT'))
      rw [← hF'] at h1
      rcases (ffWord_not_eq_true s i j S T m).mp h1 with (hmS | hmi | hmj | hmT)
      · exfalso
        have hmlt : (m : Nat) < (i : Nat) := Fin.lt_def.mp (Finset.mem_Iio.mp (hS_sub hmS))
        omega
      · exfalso; have hmi' : (m : Nat) = (i : Nat) := congrArg Fin.val hmi; omega
      · exfalso; have hmj' : (m : Nat) = (j : Nat) := congrArg Fin.val hmj; omega
      · exact hmT
  rw [hSS', hTT']

/-- **FF fiber count.**  For `i = gapI k`, `j = gapJ k` with `k < s-1` and
`g+2 ≤ c`, the words with `cutOf = c`, L-symbols at `i` and `j`, and exactly
`g` L-symbols before `i` number `C(k,g) · C(s-k-2, c-g-2)`. -/
lemma card_ff_fiber (g c k : Nat) (hk : k < s - 1) (hc : g + 2 ≤ c) :
    (univ.filter (fun w : Fin s → Bool =>
        cutOf s w = c ∧ w (gapI s ⟨k, hk⟩) = false ∧ w (gapJ s ⟨k, hk⟩) = false ∧
        lCount s w (gapI s ⟨k, hk⟩) = g)).card
      = k.choose g * (s - k - 2).choose (c - g - 2) := by
  set i := gapI s ⟨k, hk⟩ with hi
  set j := gapJ s ⟨k, hk⟩ with hj
  have his : (i : Nat) = k := by rw [hi, gapI_val]
  have hjv : (j : Nat) = k + 1 := by rw [hj, gapJ_val]
  have hij : (j : Nat) = (i : Nat) + 1 := by omega
  have htailcard : (univ.filter (fun m : Fin s => (i : Nat) + 2 ≤ (m : Nat))).card = s - k - 2 := by
    have heq : univ.filter (fun m : Fin s => (i : Nat) + 2 ≤ (m : Nat)) = univ \ Finset.Iic j := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_Iic,
        Fin.le_iff_val_le_val]
      omega
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ (Finset.Iic j)), Finset.card_univ,
      Fintype.card_fin, Fin.card_Iic]
    omega
  have himg := ffWord_image_eq_filter s g c (i := i) (j := j) hij hc
  have hinj := ffWord_injOn s g c (i := i) (j := j) hij
  calc (univ.filter (fun w : Fin s → Bool =>
          cutOf s w = c ∧ w i = false ∧ w j = false ∧ lCount s w i = g)).card
      = (Finset.image (fun p : Finset (Fin s) × Finset (Fin s) => ffWord s i j p.1 p.2)
          (Finset.powersetCard g (Finset.Iio i)
            ×ˢ Finset.powersetCard (c - g - 2)
              (univ.filter (fun m : Fin s => (i : Nat) + 2 ≤ (m : Nat))))).card := by
        rw [himg]
    _ = (Finset.powersetCard g (Finset.Iio i)
          ×ˢ Finset.powersetCard (c - g - 2)
            (univ.filter (fun m : Fin s => (i : Nat) + 2 ≤ (m : Nat)))).card :=
        Finset.card_image_of_injOn hinj
    _ = (Finset.powersetCard g (Finset.Iio i)).card
        * (Finset.powersetCard (c - g - 2)
            (univ.filter (fun m : Fin s => (i : Nat) + 2 ≤ (m : Nat)))).card :=
        Finset.card_product _ _
    _ = (Finset.Iio i).card.choose g
        * (univ.filter (fun m : Fin s => (i : Nat) + 2 ≤ (m : Nat))).card.choose (c - g - 2) := by
        rw [Finset.card_powersetCard, Finset.card_powersetCard]
    _ = k.choose g * (s - k - 2).choose (c - g - 2) := by
        rw [Fin.card_Iio, htailcard, his]

/-- The FF witness is unique: two distinct positions cannot both be
L-symbols with `lCount = g` at the position (the L-count would have to
strictly increase between them). -/
lemma rowFF_witness_unique (w : Fin s → Bool) (g : Nat) {k k' : Fin (s-1)}
    (hki : w (gapI s k) = false) (hkl : lCount s w (gapI s k) = g)
    (hki' : w (gapI s k') = false) (hkl' : lCount s w (gapI s k') = g)
    (hken : k ≠ k') : False := by
  rcases lt_trichotomy k k' with (hlt | heq | hgt)
  · exfalso
    have hmono : lCount s w (gapI s k) + 1 ≤ lCount s w (gapI s k') :=
      card_filter_lt_mono s (fun m => ¬ w m = true) (i := gapI s k) (j := gapI s k')
        (by simp only [gapI_val]; exact hlt)
        (not_eq_true_of_eq_false hki)
    omega
  · exfalso
    exact hken heq
  · exfalso
    have hmono : lCount s w (gapI s k') + 1 ≤ lCount s w (gapI s k) :=
      card_filter_lt_mono s (fun m => ¬ w m = true) (i := gapI s k') (j := gapI s k)
        (by simp only [gapI_val]; exact hgt)
        (not_eq_true_of_eq_false hki')
    omega

/-- Per-cut FF count: the words with `cutOf = c` carrying an FF witness at
gap `g` number `C(s-1, c-1)`.  The witness positions partition the filter
(`rowFF_witness_unique`), each fiber contributes `C(k, g) * C(s-k-2, c-g-2)`
(`card_ff_fiber`), and the pivot identity collapses the sum. -/
lemma card_rowFF_cut (g c : Nat) (hc : g + 2 ≤ c) (hs : 2 ≤ s) :
    (univ.filter (fun w : Fin s → Bool =>
        cutOf s w = c ∧ ∃ k : Fin (s - 1),
          w (gapI s k) = false ∧ w (gapJ s k) = false ∧
          lCount s w (gapI s k) = g)).card
      = (s - 1).choose (c - 1) := by
  have hunion : univ.filter (fun w : Fin s → Bool =>
        cutOf s w = c ∧ ∃ k : Fin (s - 1),
          w (gapI s k) = false ∧ w (gapJ s k) = false ∧
          lCount s w (gapI s k) = g)
      = Finset.biUnion (Finset.univ : Finset (Fin (s-1)))
        (fun k : Fin (s-1) => univ.filter (fun w : Fin s → Bool =>
          cutOf s w = c ∧ w (gapI s k) = false ∧ w (gapJ s k) = false ∧
          lCount s w (gapI s k) = g)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hcw, k, hki, hkj, hkl⟩
      exact ⟨k, hcw, hki, hkj, hkl⟩
    · rintro ⟨k, hcw, hki, hkj, hkl⟩
      exact ⟨hcw, k, hki, hkj, hkl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (s-1))))
      (fun k : Fin (s-1) => univ.filter (fun w : Fin s → Bool =>
        cutOf s w = c ∧ w (gapI s k) = false ∧ w (gapJ s k) = false ∧
        lCount s w (gapI s k) = g)) := by
    intro k _ k' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw hw'
    rcases Finset.mem_filter.mp hw with ⟨-, -, hki, -, hkl⟩
    rcases Finset.mem_filter.mp hw' with ⟨-, -, hki', -, hkl'⟩
    exact rowFF_witness_unique s w g hki hkl hki' hkl' hne
  rw [hunion, Finset.card_biUnion hdisj]
  have hfiber : ∀ k : Fin (s-1),
      (univ.filter (fun w : Fin s → Bool =>
        cutOf s w = c ∧ w (gapI s k) = false ∧ w (gapJ s k) = false ∧
        lCount s w (gapI s k) = g)).card
        = k.val.choose g * (s - k.val - 2).choose (c - g - 2) := by
    intro k
    exact card_ff_fiber s g c k.val k.isLt hc
  simp only [hfiber]
  have hsum : ∑ u : Fin (s-1), (u.val.choose g * (s - u.val - 2).choose (c - g - 2))
      = ∑ j ∈ Finset.range (s-1), (j.choose g * (s - j - 2).choose (c - g - 2)) :=
    Fin.sum_univ_eq_sum_range (fun j : Nat => j.choose g * (s - j - 2).choose (c - g - 2)) (s-1)
  have h1 := choose_pivot_sum g (c - g - 2) (s - 2)
  rw [show s - 2 + 1 = s - 1 from by omega,
      show g + (c - g - 2) + 1 = c - 1 from by omega] at h1
  have h2 : ∑ j ∈ Finset.range (s-1), (j.choose g * (s - j - 2).choose (c - g - 2))
      = ∑ j ∈ Finset.range (s-1), (j.choose g * (s - 2 - j).choose (c - g - 2)) :=
    Finset.sum_congr rfl (fun j _ => by rw [Nat.sub_right_comm])
  have hgoal : ∑ u : Fin (s-1), (u.val.choose g * (s - u.val - 2).choose (c-g-2))
      = (s-1).choose (c-1) := by
    rw [hsum, h2, h1]
  exact hgoal

/-- Pointwise: the flipped word is a true-symbol exactly where `w` is not. -/
lemma boolNotEquiv_ne_true (w : Fin s → Bool) (j : Fin s) :
    (¬ boolNotEquiv s w j = true) ↔ (w j = true) := by
  show (¬ ! w j = true) ↔ (w j = true)
  cases h : w j <;> simp

/-- Pointwise: the flipped word is a true-symbol exactly where `w` is not
(the complementary form used by the `rCount` flip). -/
lemma boolNotEquiv_eq_true (w : Fin s → Bool) (j : Fin s) :
    (boolNotEquiv s w j = true) ↔ (¬ w j = true) := by
  show (! w j = true) ↔ (¬ w j = true)
  cases h : w j <;> simp

/-- Flipping a word complements its L-symbol count. -/
lemma cutOf_boolNot (w : Fin s → Bool) : cutOf s (boolNotEquiv s w) = s - cutOf s w := by
  have h2 : univ.filter (fun a : Fin s => w a = true)
      = univ \ univ.filter (fun a : Fin s => ¬ w a = true) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact Iff.symm not_not
  calc cutOf s (boolNotEquiv s w)
      = (univ.filter (fun a : Fin s => ¬ boolNotEquiv s w a = true)).card := rfl
    _ = (univ.filter (fun a : Fin s => w a = true)).card := by
        congr 1
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact boolNotEquiv_ne_true s w a
    _ = (univ \ univ.filter (fun a : Fin s => ¬ w a = true)).card := by rw [h2]
    _ = univ.card - (univ.filter (fun a : Fin s => ¬ w a = true)).card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset _ univ)
    _ = s - cutOf s w := by
        have hcut : cutOf s w = (univ.filter (fun a : Fin s => ¬ w a = true)).card := rfl
        rw [Finset.card_univ, Fintype.card_fin, ← hcut]

/-- Flipping a word swaps its prefix L-count for its prefix R-count. -/
lemma lCount_boolNot (w : Fin s → Bool) (i : Fin s) :
    lCount s (boolNotEquiv s w) i = rCount s w i := by
  have hf : univ.filter (fun j : Fin s => ¬ boolNotEquiv s w j = true ∧ (j : Nat) < (i : Nat))
      = univ.filter (fun j : Fin s => w j = true ∧ (j : Nat) < (i : Nat)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr (boolNotEquiv_ne_true s w j) Iff.rfl
  calc lCount s (boolNotEquiv s w) i
      = (univ.filter (fun j : Fin s => ¬ boolNotEquiv s w j = true ∧ (j : Nat) < (i : Nat))).card := rfl
    _ = (univ.filter (fun j : Fin s => w j = true ∧ (j : Nat) < (i : Nat))).card := by rw [hf]
    _ = rCount s w i := rfl

/-- Flipping a word swaps its prefix R-count for its prefix L-count. -/
lemma rCount_boolNot (w : Fin s → Bool) (i : Fin s) :
    rCount s (boolNotEquiv s w) i = lCount s w i := by
  have hf : univ.filter (fun j : Fin s => boolNotEquiv s w j = true ∧ (j : Nat) < (i : Nat))
      = univ.filter (fun j : Fin s => ¬ w j = true ∧ (j : Nat) < (i : Nat)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr (boolNotEquiv_eq_true s w j) Iff.rfl
  calc rCount s (boolNotEquiv s w) i
      = (univ.filter (fun j : Fin s => boolNotEquiv s w j = true ∧ (j : Nat) < (i : Nat))).card := rfl
    _ = (univ.filter (fun j : Fin s => ¬ w j = true ∧ (j : Nat) < (i : Nat))).card := by rw [hf]
    _ = lCount s w i := rfl

/-- Per-cut TT count: for `c ≤ g`, the words with `cutOf = c` carrying a TT
witness at gap `g` number `C(s-1, s-c-1)`.  The `boolNotEquiv` flip is a
bijection onto the FF filter at gap `g-c`, cut `s-c`, whose count is
`C(s-1, (s-c)-1)` by `card_rowFF_cut`. -/
lemma card_rowTT_cut (g c : Nat) (hc : c ≤ g) (hs : 2 ≤ s) (hg : g + 2 ≤ s) :
    (univ.filter (fun w : Fin s → Bool =>
        cutOf s w = c ∧ ∃ k : Fin (s - 1),
          w (gapI s k) = true ∧ w (gapJ s k) = true ∧
          cutOf s w + rCount s w (gapI s k) = g)).card
      = (s - 1).choose (s - c - 1) := by
  have himage : univ.filter (fun w : Fin s → Bool =>
        cutOf s w = c ∧ ∃ k : Fin (s - 1),
          w (gapI s k) = true ∧ w (gapJ s k) = true ∧
          cutOf s w + rCount s w (gapI s k) = g)
      = (univ.filter (fun w' : Fin s → Bool =>
          cutOf s w' = s - c ∧ ∃ k : Fin (s - 1),
            w' (gapI s k) = false ∧ w' (gapJ s k) = false ∧
            lCount s w' (gapI s k) = g - c)).image (boolNotEquiv s) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hcw, k, hwi, hwj, hsum⟩
      refine ⟨boolNotEquiv s w, ⟨?_, k, ?_, ?_, ?_⟩, ?_⟩
      · rw [cutOf_boolNot, hcw]
      · exact Bool.eq_false_of_not_eq_true
          ((boolNotEquiv_ne_true s w (gapI s k)).mpr hwi)
      · exact Bool.eq_false_of_not_eq_true
          ((boolNotEquiv_ne_true s w (gapJ s k)).mpr hwj)
      · rw [lCount_boolNot]
        omega
      · funext i
        exact Bool.not_not (w i)
    · rintro ⟨w', ⟨⟨hw'cut, ⟨k, ⟨hw'if, ⟨hw'jf, hw'l⟩⟩⟩⟩, hflip⟩⟩
      have hw : w = boolNotEquiv s w' := hflip.symm
      rw [hw]
      refine ⟨?_, k, ?_, ?_, ?_⟩
      · rw [cutOf_boolNot, hw'cut]
        omega
      · exact (boolNotEquiv_eq_true s w' (gapI s k)).mpr (by rw [hw'if]; decide)
      · exact (boolNotEquiv_eq_true s w' (gapJ s k)).mpr (by rw [hw'jf]; decide)
      · rw [cutOf_boolNot, hw'cut, rCount_boolNot, hw'l]
        omega
  have hinj : Set.InjOn (boolNotEquiv s)
      (↑(univ.filter (fun w' : Fin s → Bool =>
        cutOf s w' = s - c ∧ ∃ k : Fin (s - 1),
          w' (gapI s k) = false ∧ w' (gapJ s k) = false ∧
          lCount s w' (gapI s k) = g - c)) : Set (Fin s → Bool)) :=
    fun _ _ _ _ h => (boolNotEquiv s).injective h
  rw [himage, Finset.card_image_of_injOn hinj,
    card_rowFF_cut s (g - c) (s - c) (by omega) hs]

/-! ### Row count, part 3: the FF/TT event counts via the cutOf split

The FF event filter splits by `cutOf`: every FF word has `cutOf ∈ [g+2, s]`
(two L-symbols at the witness plus `g` before it), and the slice at
`cutOf = c` is exactly the filter of `card_rowFF_cut`, so it has
`C(s-1, c-1)` words.  Dually the TT event filter splits by `cutOf ∈ [0, g]`
(`cutOf + rCount = g` forces `cutOf ≤ g`), each slice having `C(s-1, s-c-1)`
words. -/

/-- **FF event count.**  The words with an FF witness at gap `g` number
`∑_{c=g+2}^{s} C(s-1, c-1)`. -/
lemma card_rowFF_event (g : Fin (s - 1)) (hs : 2 ≤ s) :
    (univ.filter (fun w : Fin s → Bool =>
        ∃ k : Fin (s - 1), w (gapI s k) = false ∧ w (gapJ s k) = false ∧
          lCount s w (gapI s k) = (g : Nat))).card
      = ∑ c ∈ Icc ((g : Nat) + 2) s, (s - 1).choose (c - 1) := by
  set pieceFF : ℕ → Finset (Fin s → Bool) := fun c =>
    univ.filter (fun w : Fin s → Bool => cutOf s w = c ∧
      ∃ k : Fin (s - 1), w (gapI s k) = false ∧ w (gapJ s k) = false ∧
        lCount s w (gapI s k) = (g : Nat)) with hpieceFF
  have hbnd : ∀ w : Fin s → Bool,
      (∃ k : Fin (s - 1), w (gapI s k) = false ∧ w (gapJ s k) = false ∧
        lCount s w (gapI s k) = (g : Nat)) →
      (g : Nat) + 2 ≤ cutOf s w ∧ cutOf s w ≤ s := by
    intro w ⟨k, hwi, hwj, hl⟩
    have hij : (gapJ s k : Nat) = (gapI s k : Nat) + 1 := by rw [gapI_val, gapJ_val]
    have hcut := cutOf_eq_lCount_add_two_add_tail s w hij hwi hwj
    have htail : 0 ≤ (univ.filter
      (fun m : Fin s => ¬ w m = true ∧ ((gapI s k : Nat) + 2 ≤ (m : Nat)))).card :=
      Nat.zero_le _
    refine ⟨?_, ?_⟩
    · omega
    · calc cutOf s w = (univ.filter (fun a : Fin s => ¬ w a = true)).card := rfl
      _ ≤ univ.card := Finset.card_filter_le _ _
      _ = s := by rw [Finset.card_univ, Fintype.card_fin]
  have hsplit : univ.filter (fun w : Fin s → Bool =>
        ∃ k : Fin (s - 1), w (gapI s k) = false ∧ w (gapJ s k) = false ∧
          lCount s w (gapI s k) = (g : Nat))
      = (Icc ((g : Nat) + 2) s).biUnion pieceFF := by
    ext w
    simp only [hpieceFF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · rintro ⟨k, hwi, hwj, hl⟩
      have hb := hbnd w ⟨k, hwi, hwj, hl⟩
      refine ⟨cutOf s w, ?_, ?_⟩
      · exact hb
      · exact ⟨rfl, ⟨k, hwi, hwj, hl⟩⟩
    · rintro ⟨c, hc, hw⟩
      exact hw.2
  have hdisj : Set.PairwiseDisjoint (↑(Icc ((g : Nat) + 2) s)) pieceFF := by
    intro c _ c' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [hpieceFF, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
    exact hne (hw.1.symm.trans hw'.1)
  rw [hsplit, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  simp only [hpieceFF]
  exact card_rowFF_cut s (g : Nat) c (by
    simp only [Finset.mem_Icc] at hc; omega) hs

/-- **TT event count.**  The words with a TT witness at gap `g` number
`∑_{c=0}^{g} C(s-1, s-c-1)`. -/
lemma card_rowTT_event (g : Fin (s - 1)) (hs : 2 ≤ s) :
    (univ.filter (fun w : Fin s → Bool =>
        ∃ k : Fin (s - 1), w (gapI s k) = true ∧ w (gapJ s k) = true ∧
          cutOf s w + rCount s w (gapI s k) = (g : Nat))).card
      = ∑ c ∈ Icc 0 (g : Nat), (s - 1).choose (s - c - 1) := by
  set pieceTT : ℕ → Finset (Fin s → Bool) := fun c =>
    univ.filter (fun w : Fin s → Bool => cutOf s w = c ∧
      ∃ k : Fin (s - 1), w (gapI s k) = true ∧ w (gapJ s k) = true ∧
        cutOf s w + rCount s w (gapI s k) = (g : Nat)) with hpieceTT
  have hbnd : ∀ w : Fin s → Bool,
      (∃ k : Fin (s - 1), w (gapI s k) = true ∧ w (gapJ s k) = true ∧
        cutOf s w + rCount s w (gapI s k) = (g : Nat)) →
      0 ≤ cutOf s w ∧ cutOf s w ≤ (g : Nat) := by
    intro w ⟨k, _, _, hcr⟩
    have hr : 0 ≤ rCount s w (gapI s k) := Nat.zero_le _
    exact ⟨Nat.zero_le _, by omega⟩
  have hsplit : univ.filter (fun w : Fin s → Bool =>
        ∃ k : Fin (s - 1), w (gapI s k) = true ∧ w (gapJ s k) = true ∧
          cutOf s w + rCount s w (gapI s k) = (g : Nat))
      = (Icc 0 (g : Nat)).biUnion pieceTT := by
    ext w
    simp only [hpieceTT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · rintro ⟨k, hwi, hwj, hcr⟩
      have hb := hbnd w ⟨k, hwi, hwj, hcr⟩
      refine ⟨cutOf s w, ?_, ?_⟩
      · exact hb
      · exact ⟨rfl, ⟨k, hwi, hwj, hcr⟩⟩
    · rintro ⟨c, hc, hw⟩
      exact hw.2
  have hdisj : Set.PairwiseDisjoint (↑(Icc 0 (g : Nat))) pieceTT := by
    intro c _ c' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [hpieceTT, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
    exact hne (hw.1.symm.trans hw'.1)
  rw [hsplit, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  simp only [hpieceTT]
  exact card_rowTT_cut s (g : Nat) c (by
    simp only [Finset.mem_Icc] at hc; omega) hs (by
    have := g.isLt; omega)

/-- **Row-event count.**  For every input gap `g` of a deck of `s ≥ 2` cards,
exactly `2^(s-1) + 1` words keep the input gap `g` alive.  The FF, boundary and
TT cases of the trichotomy are pairwise disjoint — their `cutOf` values lie in
`[g+2, s]`, `{g+1}` and `[0, g]` respectively — and the per-cut counts
`C(s-1, c-1)` (FF) and `C(s-1, s-c-1) = C(s-1, c)` (TT) recombine via the
binomial theorem to `2^(s-1)`. -/
theorem card_rowEvent (g : Fin (s - 1)) (hs : 2 ≤ s) :
    (univ.filter (fun w : Fin s → Bool => rowEvent s w g)).card = 2 ^ (s - 1) + 1 := by
  set FFset := univ.filter (fun w : Fin s → Bool =>
    ∃ k : Fin (s - 1), w (gapI s k) = false ∧ w (gapJ s k) = false ∧
      lCount s w (gapI s k) = (g : Nat)) with hFFset
  set Bset := univ.filter (fun w : Fin s → Bool => w = specWord s (gapI s g)) with hBset
  set TTset := univ.filter (fun w : Fin s → Bool =>
    ∃ k : Fin (s - 1), w (gapI s k) = true ∧ w (gapJ s k) = true ∧
      cutOf s w + rCount s w (gapI s k) = (g : Nat)) with hTTset
  -- cutOf bounds separating the three cases
  have hFFcut : ∀ w : Fin s → Bool,
      (∃ k : Fin (s - 1), w (gapI s k) = false ∧ w (gapJ s k) = false ∧
        lCount s w (gapI s k) = (g : Nat)) → (g : Nat) + 2 ≤ cutOf s w := by
    intro w ⟨k, hwi, hwj, hl⟩
    have hij : (gapJ s k : Nat) = (gapI s k : Nat) + 1 := by rw [gapI_val, gapJ_val]
    have hcut := cutOf_eq_lCount_add_two_add_tail s w hij hwi hwj
    have htail : 0 ≤ (univ.filter
      (fun m : Fin s => ¬ w m = true ∧ ((gapI s k : Nat) + 2 ≤ (m : Nat)))).card :=
      Nat.zero_le _
    omega
  have hTTcut : ∀ w : Fin s → Bool,
      (∃ k : Fin (s - 1), w (gapI s k) = true ∧ w (gapJ s k) = true ∧
        cutOf s w + rCount s w (gapI s k) = (g : Nat)) → cutOf s w ≤ (g : Nat) := by
    intro w ⟨k, _, _, hcr⟩
    have hr : 0 ≤ rCount s w (gapI s k) := Nat.zero_le _
    omega
  have hBcut : cutOf s (specWord s (gapI s g)) = (g : Nat) + 1 := by
    rw [specWord_cutOf, gapI_val]
  -- trichotomy decomposition
  have htri : univ.filter (fun w : Fin s → Bool => rowEvent s w g)
      = FFset ∪ Bset ∪ TTset := by
    ext w
    simp only [hFFset, hBset, hTTset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    rw [rowEvent_iff]
    exact or_assoc.symm
  -- pairwise disjointness via the cutOf bounds
  have hFFTT : Disjoint FFset TTset := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [hFFset, hTTset, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
    have h1 := hFFcut w hw
    have h2 := hTTcut w hw'
    omega
  have hFFB : Disjoint FFset Bset := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [hFFset, hBset, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
    have h1 := hFFcut w hw
    have h2 : cutOf s w = (g : Nat) + 1 := by rw [hw', hBcut]
    omega
  have hBTT : Disjoint Bset TTset := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [hBset, hTTset, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
    have h2 : cutOf s w = (g : Nat) + 1 := by rw [hw, hBcut]
    have h1 := hTTcut w hw'
    omega
  have hcard : (FFset ∪ Bset ∪ TTset).card = FFset.card + Bset.card + TTset.card := by
    have h2 : Disjoint (FFset ∪ Bset) TTset := by
      rw [Finset.disjoint_union_left]
      exact ⟨hFFTT, hBTT⟩
    rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint hFFB]
  have hBcard : Bset.card = 1 := by
    have hset : Bset = {specWord s (gapI s g)} := by
      ext w
      simp only [hBset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hset, Finset.card_singleton]
  -- TT sum: choose_symm turns C(s-1, s-c-1) into C(s-1, c) over range (g+1)
  have hTTsum : ∑ c ∈ Icc 0 (g : Nat), (s - 1).choose (s - c - 1)
      = ∑ c ∈ range ((g : Nat) + 1), (s - 1).choose c := by
    have h1 : ∑ c ∈ Icc 0 (g : Nat), (s - 1).choose (s - c - 1)
        = ∑ c ∈ Icc 0 (g : Nat), (s - 1).choose c := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      have hcl : c ≤ (g : Nat) := by simp only [Finset.mem_Icc] at hc; omega
      have hcs : s - c - 1 = s - 1 - c := by omega
      rw [hcs]
      exact Nat.choose_symm (by omega)
    have h2 : (Icc 0 (g : Nat) : Finset ℕ) = range ((g : Nat) + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [h1, h2]
  -- FF sum: reindex c ↦ c-1 onto Ico (g+1) s
  have hFFsum : ∑ c ∈ Icc ((g : Nat) + 2) s, (s - 1).choose (c - 1)
      = ∑ j ∈ Ico ((g : Nat) + 1) s, (s - 1).choose j := by
    refine Finset.sum_bij (fun (c : ℕ) (_ : c ∈ Icc ((g : Nat) + 2) s) => c - 1) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hc ⊢
      omega
    · intro c1 hc1 c2 hc2 h
      simp only [Finset.mem_Icc] at hc1 hc2
      omega
    · intro j hj
      refine ⟨j + 1, ?_, ?_⟩
      · simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
        omega
      · omega
    · intro c hc
      rfl
  -- the two sums recombine to 2^(s-1)
  have hsum : (∑ c ∈ Icc ((g : Nat) + 2) s, (s - 1).choose (c - 1))
      + (∑ c ∈ Icc 0 (g : Nat), (s - 1).choose (s - c - 1)) = 2 ^ (s - 1) := by
    rw [hFFsum, hTTsum, add_comm]
    have hle : (g : Nat) + 1 ≤ s := by have := g.isLt; omega
    have h3 : ∑ c ∈ range ((g : Nat) + 1), (s - 1).choose c
        + ∑ c ∈ Ico ((g : Nat) + 1) s, (s - 1).choose c
        = ∑ c ∈ range s, (s - 1).choose c :=
      Finset.sum_range_add_sum_Ico (fun c => (s - 1).choose c) hle
    rw [h3]
    have h5 : ∑ c ∈ range ((s - 1) + 1), (s - 1).choose c = 2 ^ (s - 1) :=
      Nat.sum_range_choose (s - 1)
    have h6 : (s - 1) + 1 = s := by omega
    rw [h6] at h5
    exact h5
  rw [htri, hcard]
  have hFFcard : FFset.card = ∑ c ∈ Icc ((g : Nat) + 2) s, (s - 1).choose (c - 1) :=
    card_rowFF_event s g hs
  have hTTcard : TTset.card = ∑ c ∈ Icc 0 (g : Nat), (s - 1).choose (s - c - 1) :=
    card_rowTT_event s g hs
  rw [hFFcard, hTTcard, hBcard]
  omega

end Shufflemath.HumanTime