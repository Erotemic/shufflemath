module

public import Shufflemath.FiniteDeck.WordDestEquiv
public import Mathlib.Data.Nat.Choose.Basic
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

end Shufflemath.HumanTime