module

public import Mathlib.Tactic
public import Shufflemath.FiniteDeck.ExactPassTV

@[expose] public section

/-!
# `wordDestFn` is a permutation for every deck size and every word

`wordDestFn s w` (from `ExactPassTV`) sends the `k`-th L-symbol to
destination `k` and the `k`-th R-symbol to destination `cut + k`.  This
module proves the structural fact that makes it a one-pass shuffle law at
**arbitrary** deck size `s`:

* prefix-count monotonicity (`card_filter_lt_mono`, `card_filter_lt_self`):
  for `i < j` with the same label, the count of that label strictly before
  `j` is at least the count strictly before `i` plus one — the `i`-prefix
  together with `i` itself sits inside the `j`-prefix, and strict
  cardinality of the finite-set inclusion does the rest;
* `wordDestFn_val`: the value of `wordDestFn s w i` is `cut + rCount` on R
  and `lCount` on L;
* `wordDestFn_injective`: same-label symbols get distinct ranks (previous
  point), and the two label classes land on opposite sides of the cut
  (`lCount j + 1 ≤ cut` for L-symbols, `cut ≤ cut + rCount` for R-symbols);
* `wordDestFn_bijective` + `wordDestEquiv`: bijectivity from finiteness
  (`Finite.injective_iff_bijective`), packaged with `Equiv.ofBijective`;
* `word_pass_mass_preserved`: the one-pass map `d ↦ d ∘ σ_w` on orderings
  is right multiplication by a permutation, hence a bijection, so **any**
  mass function's total is preserved — structural mass conservation for
  every pass and every deck size, with no enumeration.

No `sorry`, no `native_decide`, no new axioms: everything is proved by
finite-set cardinality arguments over the existing `wordDestFn` definition.
-/

namespace Shufflemath.FiniteDeck

open Finset Equiv

variable (s : Nat)

/-- Number of L-symbols (`¬ w`) in total. -/
def cutOf (w : Fin s → Bool) : Nat :=
  (univ.filter (fun a : Fin s => ¬ w a = true)).card

/-- Number of R-symbols strictly before `i`. -/
def rCount (w : Fin s → Bool) (i : Fin s) : Nat :=
  (univ.filter (fun j : Fin s => w j = true ∧ (j : Nat) < (i : Nat))).card

/-- Number of L-symbols strictly before `i`. -/
def lCount (w : Fin s → Bool) (i : Fin s) : Nat :=
  (univ.filter (fun j : Fin s => ¬ w j = true ∧ (j : Nat) < (i : Nat))).card

/-- Prefix-count monotonicity: if `P i` and `i < j`, then the count of `P`
strictly before `i`, plus one, is at most the count of `P` strictly before `j`
(the `i`-prefix together with `i` itself sits inside the `j`-prefix). -/
lemma card_filter_lt_mono (P : Fin s → Prop) [DecidablePred P] {i j : Fin s}
    (hij : (i : Nat) < (j : Nat)) (hi : P i) :
    (univ.filter (fun k : Fin s => P k ∧ (k : Nat) < (i : Nat))).card + 1
      ≤ (univ.filter (fun k : Fin s => P k ∧ (k : Nat) < (j : Nat))).card := by
  have hsub : (univ.filter (fun k : Fin s => P k ∧ (k : Nat) < (i : Nat))) ∪
      ({i} : Finset (Fin s)) ⊆ univ.filter (fun k : Fin s => P k ∧ (k : Nat) < (j : Nat)) := by
    intro k hk
    rw [mem_union, mem_singleton] at hk
    rcases hk with (hk | hki)
    · have hk' := mem_filter.mp hk
      exact mem_filter.mpr ⟨hk'.1, hk'.2.1, Nat.lt_of_lt_of_le hk'.2.2 (Nat.le_of_lt hij)⟩
    · rw [hki]
      exact mem_filter.mpr ⟨mem_univ i, hi, hij⟩
  have hdisj : Disjoint
      (univ.filter (fun k : Fin s => P k ∧ (k : Nat) < (i : Nat))) ({i} : Finset (Fin s)) := by
    rw [disjoint_left]
    intro k hk hk'
    rw [mem_singleton] at hk'
    subst hk'
    rw [mem_filter] at hk
    exact Nat.lt_irrefl _ hk.2.2
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_singleton] at hle
  exact hle

/-- If `P j`, then the count of `P` strictly before `j`, plus one, is at most the
total count of `P`. -/
lemma card_filter_lt_self (P : Fin s → Prop) [DecidablePred P] {j : Fin s} (hj : P j) :
    (univ.filter (fun k : Fin s => P k ∧ (k : Nat) < (j : Nat))).card + 1
      ≤ (univ.filter P).card := by
  have hsub : (univ.filter (fun k : Fin s => P k ∧ (k : Nat) < (j : Nat))) ∪
      ({j} : Finset (Fin s)) ⊆ univ.filter P := by
    intro k hk
    rw [mem_union, mem_singleton] at hk
    rcases hk with (hk | hkj)
    · exact mem_filter.mpr ⟨(mem_filter.mp hk).1, (mem_filter.mp hk).2.1⟩
    · rw [hkj]
      exact mem_filter.mpr ⟨mem_univ j, hj⟩
  have hdisj : Disjoint
      (univ.filter (fun k : Fin s => P k ∧ (k : Nat) < (j : Nat))) ({j} : Finset (Fin s)) := by
    rw [disjoint_left]
    intro k hk hk'
    rw [mem_singleton] at hk'
    subst hk'
    rw [mem_filter] at hk
    exact Nat.lt_irrefl _ hk.2.2
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_singleton] at hle
  exact hle

/-- Value characterization of the word-destination permutation. -/
lemma wordDestFn_val (w : Fin s → Bool) (i : Fin s) :
    (wordDestFn s w i).val =
      if w i = true then cutOf s w + rCount s w i else lCount s w i := by
  by_cases hw : w i = true
  · rw [ite_eq_left hw]
    simp (config := { zeta := true }) only [wordDestFn, cutOf, rCount]
    split
    · rfl
    · contradiction
  · rw [ite_eq_right hw]
    simp (config := { zeta := true }) only [wordDestFn, lCount]
    split
    · contradiction
    · rfl

/-- **`wordDestFn s w` is injective** (hence bijective, by finiteness): same-label
symbols get distinct ranks, and the two label classes land on opposite sides of
the cut. -/
theorem wordDestFn_injective (w : Fin s → Bool) : Function.Injective (wordDestFn s w) := by
  intro i j hij
  have hv : (wordDestFn s w i).val = (wordDestFn s w j).val := congrArg Fin.val hij
  rcases lt_trichotomy (i : Nat) (j : Nat) with hlt | heq | hgt
  · exfalso
    by_cases wi : w i = true <;> by_cases wj : w j = true
    · -- i < j, both R
      rw [wordDestFn_val s w, wordDestFn_val s w, ite_eq_left wi, ite_eq_left wj] at hv
      have hmono : rCount s w i + 1 ≤ rCount s w j :=
        card_filter_lt_mono s (fun k => w k = true) hlt wi
      omega
    · -- i < j, i R, j L
      rw [wordDestFn_val s w, wordDestFn_val s w, ite_eq_left wi, ite_eq_right wj] at hv
      have h1 : lCount s w j + 1 ≤ cutOf s w :=
        card_filter_lt_self s (fun k => ¬ w k = true) wj
      omega
    · -- i < j, i L, j R
      rw [wordDestFn_val s w, wordDestFn_val s w, ite_eq_right wi, ite_eq_left wj] at hv
      have h1 : lCount s w i + 1 ≤ cutOf s w :=
        card_filter_lt_self s (fun k => ¬ w k = true) wi
      omega
    · -- i < j, both L
      rw [wordDestFn_val s w, wordDestFn_val s w, ite_eq_right wi, ite_eq_right wj] at hv
      have hmono : lCount s w i + 1 ≤ lCount s w j :=
        card_filter_lt_mono s (fun k => ¬ w k = true) hlt wi
      omega
  · exact Fin.eq_of_val_eq heq
  · exfalso
    by_cases wi : w i = true <;> by_cases wj : w j = true
    · -- j < i, both R
      rw [wordDestFn_val s w, wordDestFn_val s w, ite_eq_left wi, ite_eq_left wj] at hv
      have hmono : rCount s w j + 1 ≤ rCount s w i :=
        card_filter_lt_mono s (fun k => w k = true) hgt wj
      omega
    · -- j < i, i R, j L
      rw [wordDestFn_val s w, wordDestFn_val s w, ite_eq_left wi, ite_eq_right wj] at hv
      have h1 : lCount s w j + 1 ≤ cutOf s w :=
        card_filter_lt_self s (fun k => ¬ w k = true) wj
      omega
    · -- j < i, i L, j R
      rw [wordDestFn_val s w, wordDestFn_val s w, ite_eq_right wi, ite_eq_left wj] at hv
      have h1 : lCount s w i + 1 ≤ cutOf s w :=
        card_filter_lt_self s (fun k => ¬ w k = true) wi
      omega
    · -- j < i, both L
      rw [wordDestFn_val s w, wordDestFn_val s w, ite_eq_right wi, ite_eq_right wj] at hv
      have hmono : lCount s w j + 1 ≤ lCount s w i :=
        card_filter_lt_mono s (fun k => ¬ w k = true) hgt wj
      omega

/-- **Bijectivity for every deck size and every cut/mash word.** -/
theorem wordDestFn_bijective (w : Fin s → Bool) : Function.Bijective (wordDestFn s w) :=
  Finite.injective_iff_bijective.mp (wordDestFn_injective s w)

/-- The destination permutation of a one-pass cut/mash word, as an `Equiv`. -/
noncomputable def wordDestEquiv (w : Fin s → Bool) : Fin s ≃ Fin s :=
  Equiv.ofBijective (wordDestFn s w) (wordDestFn_bijective s w)

@[simp] theorem wordDestEquiv_coe (w : Fin s → Bool) :
    ⇑(wordDestEquiv s w) = wordDestFn s w := rfl

/-- **Structural mass preservation for every pass and every deck size.**
The one-pass map `d ↦ d ∘ σ_w` on orderings is right multiplication by a
permutation, hence a bijection, so any mass function's total is preserved. -/
theorem word_pass_mass_preserved {M : Type*} [AddCommMonoid M] (w : Fin s → Bool)
    (m : Equiv.Perm (Fin s) → M) :
    ∑ d : Equiv.Perm (Fin s), m (d * (wordDestEquiv s w : Equiv.Perm (Fin s)))
      = ∑ d : Equiv.Perm (Fin s), m d :=
  Equiv.sum_comp (Equiv.mulRight (wordDestEquiv s w : Equiv.Perm (Fin s))) m

end Shufflemath.FiniteDeck