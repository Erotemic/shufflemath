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

end Shufflemath.HumanTime