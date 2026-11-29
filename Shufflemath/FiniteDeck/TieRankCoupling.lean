module

public import Mathlib.Tactic
public import Shufflemath.GSRF42
public import Shufflemath.FiniteDeck.StablePrefix
public import Shufflemath.TotalVariation

@[expose] public section

namespace Shufflemath

open Shufflemath.FiniteDeck

/-!
## Tie-rank coupling — deterministic boundary-localized disagreement

This module lands the coupling content of the L5 quantitative projection's §4.3b
deterministic prefix facts (landed in `StablePrefix.lean`): the plain-order prefix
`selectedPrefix` and the tie-broken prefix `tieRankSelected σ` are two `k`-subsets
that **agree outside the boundary block** and whose **symmetric difference is
contained in it**.

Facts:

* `selectedPrefix_tieRankSelected_agree_outside_boundary` — for any boundary label
  `j` satisfying the boundary predicate, the two sets agree on every position whose
  label is not `j` (both contain all below-boundary positions and both exclude all
  above-boundary positions);
* `tieRankSelected_eq_below_union_boundary` — the tie-broken prefix is exactly the
  below-boundary positions joined with its boundary-label positions (same union
  decomposition as the plain prefix);
* `tieRankSelected_sdiff_subset_boundary` — every position in one selected set but
  not the other has the boundary label (the symmetric difference is contained in the
  boundary block);
* `tieRankSelected_symdiff_card` — the exact cardinality identity
  `|P △ Q| = 2 · (k − |P ∩ Q|)`;
* `tieRankSelected_symdiff_card_le` — the deterministic coupling bound
  `|P △ Q| ≤ 2 · t` where `t = k − L(j)`;
* `tieRank_tv_coupling` — the same-source coupling inequality: the TV between the
  plain-prefix law and the tie-broken-prefix law (pushforwards of a common
  tie-breaker source) is at most the source mass of the disagreement event.

The conditional disagreement expectation is deliberately left to the next slice: the
uniform-`σ` expectation of the disagreement cardinality is `2t(b−t)/b` (`b = E(j)`),
verified by independent brute-force enumeration (small `n`), not yet formalized.
-/

variable {n a : Nat}

/-- **Agree outside the boundary block.** The tie-broken selected set and the plain
    selected set agree on every position whose label is not the boundary label. -/
theorem selectedPrefix_tieRankSelected_agree_outside_boundary
    (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (σ : Equiv.Perm (Fin n)) {i : Fin n} (h : ell i ≠ j) :
    (i ∈ selectedPrefix n a hn k ell ↔ i ∈ tieRankSelected n a hn k ell σ) := by
  have hbv : (ell i).val < (j).val ∨ (j).val < (ell i).val := by
    by_cases h1 : (ell i).val < (j).val
    · exact Or.inl h1
    · have hle : (j).val ≤ (ell i).val := not_lt.mp h1
      have hne : (j).val ≠ (ell i).val := fun heq2 =>
        h (Fin.ext heq2.symm)
      exact Or.inr (Nat.lt_of_le_of_ne hle hne)
  rcases hbv with hlt | hlt
  · exact ⟨fun _ => tieRankSelected_of_label_lt n a hn k ell hj hlt σ,
           fun _ => selectedPrefix_of_label_lt n a hn k ell hj hlt⟩
  · exact ⟨fun h1 => absurd h1 (selectedPrefix_of_label_gt n a hn k ell hj hlt),
           fun h2 => absurd h2 (tieRankSelected_of_label_gt n a hn k ell hj hlt σ)⟩

/-- The tie-broken selected set is exactly the below-boundary positions joined with
    its boundary-label positions (same union decomposition as the plain prefix). -/
theorem tieRankSelected_eq_below_union_boundary (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (σ : Equiv.Perm (Fin n)) :
    tieRankSelected n a hn k ell σ =
      ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val < (j).val) ∪
        ((tieRankSelected n a hn k ell σ).filter fun i => ell i = j) := by
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hval : (ell i).val < (j).val
  · have hbelow : i ∈ tieRankSelected n a hn k ell σ :=
      tieRankSelected_of_label_lt n a hn k ell hj hval σ
    constructor
    · intro _
      exact Or.inl hval
    · rintro (h | ⟨_, _⟩)
      · exact hbelow
      · exact hbelow
  · by_cases heq : ell i = j
    · constructor
      · intro hi
        exact Or.inr ⟨hi, heq⟩
      · rintro (h | ⟨hi, _⟩)
        · exfalso
          have hjval : (ell i).val = (j).val := congrArg Fin.val heq
          omega
        · exact hi
    · have hnot : ¬(ell i = j) := heq
      have hlt : (j).val < (ell i).val := by
        have hle : (j).val ≤ (ell i).val := not_lt.mp hval
        have hne : (j).val ≠ (ell i).val := fun h => hnot (Fin.ext h.symm)
        exact Nat.lt_of_le_of_ne hle hne
      constructor
      · intro hi
        exact absurd hi (tieRankSelected_of_label_gt n a hn k ell hj hlt σ)
      · rintro (h | ⟨_, heq⟩)
        · exact absurd h hval
        · exact absurd heq hnot

/-- The plain prefix minus the tie-broken prefix is contained in the boundary
    block: every disagreement position has the boundary label. -/
theorem tieRankSelected_sdiff_subset_boundary (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (σ : Equiv.Perm (Fin n)) :
    (selectedPrefix n a hn k ell) \ (tieRankSelected n a hn k ell σ) ⊆
      ((Finset.univ : Finset (Fin n)).filter fun i => ell i = j) := by
  intro i hi
  simp only [Finset.mem_sdiff] at hi
  by_cases hval : (ell i).val < (j).val
  · exfalso
    exact hi.2 (tieRankSelected_of_label_lt n a hn k ell hj hval σ)
  · by_cases heq : ell i = j
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact heq
    · have hlt : (j).val < (ell i).val := by
        have hle : (j).val ≤ (ell i).val := not_lt.mp hval
        have hne : (j).val ≠ (ell i).val := fun h => heq (Fin.ext h.symm)
        exact Nat.lt_of_le_of_ne hle hne
      exact absurd hi.1 (selectedPrefix_of_label_gt n a hn k ell hj hlt)

/-- The exact symmetric-difference cardinality identity: both selected sets have
    cardinality `k`, and their symmetric difference has exactly
    `2 · (k − |P ∩ Q|)` elements. -/
theorem tieRankSelected_symdiff_card (n a : Nat) (hn : 0 < n) (k : Nat)
    (hk : k ≤ n) (ell : Fin n → Fin a) (σ : Equiv.Perm (Fin n)) :
    ((selectedPrefix n a hn k ell) \ (tieRankSelected n a hn k ell σ) ∪
      (tieRankSelected n a hn k ell σ) \ (selectedPrefix n a hn k ell)).card =
    2 * (k - ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card) := by
  have hcardP : (selectedPrefix n a hn k ell).card = k := by
    rw [selectedPrefix_card n a hn k ell, min_eq_left hk]
  have hcardQ : (tieRankSelected n a hn k ell σ).card = k := by
    rw [tieRankSelected_card n a hn k ell σ, min_eq_left hk]
  have hdisjoint : Disjoint ((selectedPrefix n a hn k ell) \ (tieRankSelected n a hn k ell σ))
      ((tieRankSelected n a hn k ell σ) \ (selectedPrefix n a hn k ell)) := by
    rw [Finset.disjoint_left]
    intro i hi hiQ
    simp only [Finset.mem_sdiff] at hi hiQ
    exact absurd hiQ.1 hi.2
  have hPdiff : ((selectedPrefix n a hn k ell) \ (tieRankSelected n a hn k ell σ)).card =
      k - ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card := by
    rw [Finset.card_sdiff, hcardP, Finset.inter_comm]
  have hQdiff : ((tieRankSelected n a hn k ell σ) \ (selectedPrefix n a hn k ell)).card =
      k - ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card := by
    rw [Finset.card_sdiff, hcardQ]
  rw [Finset.card_union_of_disjoint hdisjoint, hPdiff, hQdiff]
  ring

/-- The deterministic coupling bound: the symmetric difference has at most `2t`
    elements, where `t = k − L(j)`. -/
theorem tieRankSelected_symdiff_card_le (n a : Nat) (hn : 0 < n) (k : Nat)
    (hk : k ≤ n) (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (σ : Equiv.Perm (Fin n)) :
    ((selectedPrefix n a hn k ell) \ (tieRankSelected n a hn k ell σ) ∪
      (tieRankSelected n a hn k ell σ) \ (selectedPrefix n a hn k ell)).card ≤
    2 * (k - labelBelowCount ell j) := by
  have hcard := tieRankSelected_symdiff_card n a hn k hk ell σ
  have hbelow : ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val < (j).val) ⊆
      (selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_inter]
    exact ⟨selectedPrefix_of_label_lt n a hn k ell hj hi,
           tieRankSelected_of_label_lt n a hn k ell hj hi σ⟩
  have hlb : (labelBelowCount ell j) ≤
      ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card := by
    have h1 := Finset.card_le_card hbelow
    exact h1
  have hle : k - ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card ≤
      k - labelBelowCount ell j := by
    omega
  rw [hcard]
  omega

/-- The coupling inequality: the total variation between the plain-prefix law and
    the tie-broken-prefix law (pushforwards of a common tie-breaker source) is at
    most the source mass of the disagreement event. The plain-prefix law is constant
    in `σ`, so the disagreement event is exactly `{σ | symdiff ≠ ∅}`. -/
theorem tieRank_tv_coupling (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) (ρ : Dist (Equiv.Perm (Fin n))) :
    Dist.tv (ρ.map (fun σ => tieRankSelected n a hn k ell σ))
        (ρ.map (fun _σ => selectedPrefix n a hn k ell)) ≤
      (Finset.univ : Finset (Equiv.Perm (Fin n))).sum
        (fun σ => if tieRankSelected n a hn k ell σ = selectedPrefix n a hn k ell
          then (0 : Rat) else Dist.mass ρ σ) := by
  exact Dist.tv_maps_le_mismatch ρ
    (fun σ => tieRankSelected n a hn k ell σ)
    (fun _σ => selectedPrefix n a hn k ell)

end Shufflemath
