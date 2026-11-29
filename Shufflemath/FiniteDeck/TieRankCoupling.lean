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

The uniform-source expectation layer promotions (the same file):

* `symdiffCard` / `symdiffExpectation` / `disagreementProbability` — the disagreement
  cardinality, the uniform expectation of it, and the disagreement probability
  (source mass of the disagreement event);
* `symdiffCard_pos_of_ne` — `Q ≠ P` implies `symdiffCard > 0`;
* `disagreementProbability_le_symdiffExpectation` — `P(disagree) ≤ E[D]`;
* `symdiffExpectation_le_two_t` — `E[D] ≤ 2t` (from the pointwise bound);
* `mismatchSum_uniform` — the coupling RHS (mismatch mass under the uniform source)
  equals the disagreement probability;
* `tv_le_disagreementProbability_uniform` — `tv ≤ P(disagree)`;
* `tv_le_expectation_le_two_t` — the honest chain `tv ≤ P(disagree) ≤ E[D] ≤ 2t`.

The *exact* expectation `E_σ[D] = 2t(b−t)/b` (`b = labelEqCount ℓ j`) is still not
formalized: it is verified by independent brute-force enumeration (small `n`), not
yet a Lean theorem — see the expectation-layer docstring.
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


/-! ## Tie-rank coupling — uniform-source expectation layer

The deterministic coupling facts above are promoted to the *uniform-source*
probability layer. The disagreement cardinality `symdiffCard` is the size of the
symmetric difference between the plain and tie-broken prefixes, so it is nonzero
exactly when the two prefixes differ under `σ`. Writing `c = Fintype.card (Equiv.Perm (Fin n))`:

* `symdiffExpectation` is `Σ_σ symdiffCard σ / c` — the uniform expectation of the
  disagreement cardinality;
* `disagreementProbability` is `(# {σ | Q σ ≠ P}) / c` — the source mass of the
  disagreement event, which is what the coupling inequality bounds;
* `disagreementProbability_le_symdiffExpectation` — the disagreement indicator is
  at most the cardinality pointwise, so the disagreement probability is at most the
  expected disagreement cardinality (`tv ≤ P(disagree) ≤ E[D]`);
* `symdiffExpectation_le_two_t` — the pointwise bound `symdiffCard σ ≤ 2t`
  (`tieRankSelected_symdiff_card_le`) holds for every `σ`, so the expectation is at
  most `2t`;
* `tv_le_disagreementProbability_uniform` — the TV between the plain and tie-broken
  prefix laws (pushforwards of a common uniform tie-breaker source) is at most the
  disagreement probability (`tv_maps_le_mismatch` + uniform-mass equality);
* `tv_le_expectation_le_two_t` — the full honest chain `tv ≤ P(disagree) ≤ E[D] ≤ 2t`.

The *exact* expectation `E_σ[D] = 2t(b−t)/b` (`b = labelEqCount ell j`) is **not**
yet formalized: it is verified by independent brute-force enumeration (small `n`).
Formalizing it requires the joint `(R, J)` counting over `Equiv.Perm (Fin n)`
(`R = σ(B)` uniform over `b`-subsets, `J = σ(P_B)` uniform over `t`-subsets of `R`),
a bounded-slice follow-up.
-/

/-- The disagreement cardinality of a tie-breaker `σ`: the size of the symmetric
    difference between the plain and tie-broken prefixes. -/
noncomputable def symdiffCard (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    (σ : Equiv.Perm (Fin n)) : Nat :=
  ((selectedPrefix n a hn k ell) \ (tieRankSelected n a hn k ell σ) ∪
    (tieRankSelected n a hn k ell σ) \ (selectedPrefix n a hn k ell)).card

/-- The deterministic coupling bound, restated for `symdiffCard`: the disagreement
    cardinality is at most `2t`. -/
theorem symdiffCard_le_two_t (n a : Nat) (hn : 0 < n) (k : Nat) (hk : k ≤ n)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (σ : Equiv.Perm (Fin n)) :
    (symdiffCard n a hn k ell σ : Rat) ≤ 2 * ((k : Rat) - (labelBelowCount ell j : Rat)) := by
  have hbdNat := tieRankSelected_symdiff_card_le n a hn k hk ell hj σ
  have hCast : (symdiffCard n a hn k ell σ : Rat) ≤ Nat.cast (2 * (k - labelBelowCount ell j)) := by
    apply Nat.cast_le.mpr
    exact hbdNat
  rw [Nat.cast_mul, Nat.cast_sub hj.1.le] at hCast
  simp only [Nat.cast_ofNat] at hCast
  exact hCast

/-- The uniform expectation of the disagreement cardinality over the tie-breaker
    permutation, as a card-fraction ratio (`c = Fintype.card (Equiv.Perm (Fin n))`). -/
noncomputable def symdiffExpectation (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a) : Rat :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ => (symdiffCard n a hn k ell σ : Rat))) /
    (Fintype.card (Equiv.Perm (Fin n)) : Rat)

/-- The source mass of the disagreement event: the fraction of tie-breakers `σ`
    for which the plain and tie-broken prefixes differ. -/
noncomputable def disagreementProbability (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) : Rat :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ => if tieRankSelected n a hn k ell σ = selectedPrefix n a hn k ell
    then (0 : Rat) else 1)) /
    (Fintype.card (Equiv.Perm (Fin n)) : Rat)

/-- The permutation-type cardinality is positive (the type is inhabited). -/
theorem perm_card_pos (n : Nat) : 0 < Fintype.card (Equiv.Perm (Fin n)) :=
  Fintype.card_pos (h := ⟨Equiv.refl _⟩)

/-- If the two prefixes differ under `σ`, then the disagreement cardinality is
    positive: the symmetric difference of two unequal finite sets is nonempty. -/
theorem symdiffCard_pos_of_ne (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    (σ : Equiv.Perm (Fin n))
    (hne : tieRankSelected n a hn k ell σ ≠ selectedPrefix n a hn k ell) :
    symdiffCard n a hn k ell σ ≠ 0 := by
  by_contra h0
  have h_empty : ((selectedPrefix n a hn k ell) \ (tieRankSelected n a hn k ell σ) ∪
      (tieRankSelected n a hn k ell σ) \ (selectedPrefix n a hn k ell)) = ∅ := by
    unfold symdiffCard at h0
    rw [Finset.card_eq_zero] at h0
    exact h0
  have hPsub : (selectedPrefix n a hn k ell) ⊆ (tieRankSelected n a hn k ell σ) := by
    intro i hi
    by_contra hiQ
    have hi' : i ∈ ((selectedPrefix n a hn k ell) \ (tieRankSelected n a hn k ell σ) ∪
        (tieRankSelected n a hn k ell σ) \ (selectedPrefix n a hn k ell)) := by
      simp only [Finset.mem_union, Finset.mem_sdiff]
      exact Or.inl ⟨hi, hiQ⟩
    rw [h_empty] at hi'
    simp at hi'
  have hQsub : (tieRankSelected n a hn k ell σ) ⊆ (selectedPrefix n a hn k ell) := by
    intro i hi
    by_contra hiP
    have hi' : i ∈ ((selectedPrefix n a hn k ell) \ (tieRankSelected n a hn k ell σ) ∪
        (tieRankSelected n a hn k ell σ) \ (selectedPrefix n a hn k ell)) := by
      simp only [Finset.mem_union, Finset.mem_sdiff]
      exact Or.inr ⟨hi, hiP⟩
    rw [h_empty] at hi'
    simp at hi'
  apply hne
  apply Finset.ext
  intro i
  constructor
  · intro hi
    exact hQsub hi
  · intro hi
    exact hPsub hi

/-- The disagreement probability is at most the expected disagreement cardinality:
    the indicator of ``Q ≠ P`` is at most the cardinality pointwise, so its summed
    mean is at most the mean of the cardinality. -/
theorem disagreementProbability_le_symdiffExpectation (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) :
    disagreementProbability n a hn k ell ≤ symdiffExpectation n a hn k ell := by
  have hpos : (0 : Rat) < (Fintype.card (Equiv.Perm (Fin n)) : Rat) := by
    have h := perm_card_pos n
    exact_mod_cast h
  have hle : (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ => if tieRankSelected n a hn k ell σ = selectedPrefix n a hn k ell
        then (0 : Rat) else 1) ≤
      (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ => (symdiffCard n a hn k ell σ : Rat)) := by
    apply Finset.sum_le_sum
    intro σ _
    by_cases h : tieRankSelected n a hn k ell σ = selectedPrefix n a hn k ell
    · rw [h]; simp
    · simp only [h, ite_false]
      have hpos2 := symdiffCard_pos_of_ne n a hn k ell σ h
      have h1 : 1 ≤ symdiffCard n a hn k ell σ := by omega
      exact_mod_cast h1
  unfold disagreementProbability symdiffExpectation
  exact div_le_div_of_nonneg_right hle (by exact_mod_cast (perm_card_pos n).le)

/-- The expected disagreement cardinality is at most `2t`: the pointwise bound
    `symdiffCard σ ≤ 2t` (`tieRankSelected_symdiff_card_le`) holds for every `σ`,
    and the total uniform mass is 1. -/
theorem symdiffExpectation_le_two_t (n a : Nat) (hn : 0 < n) (k : Nat)
    (hk : k ≤ n) (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j) :
    symdiffExpectation n a hn k ell ≤ 2 * ((k : Rat) - (labelBelowCount ell j : Rat)) := by
  have hpos : (0 : Rat) < (Fintype.card (Equiv.Perm (Fin n)) : Rat) := by
    have h := perm_card_pos n
    exact_mod_cast h
  have hsum_le : (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ => (symdiffCard n a hn k ell σ : Rat)) ≤
      2 * ((k : Rat) - (labelBelowCount ell j : Rat)) * (Fintype.card (Equiv.Perm (Fin n)) : Rat) := by
    have h1 : (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ => (symdiffCard n a hn k ell σ : Rat)) ≤
        (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun _σ =>
          2 * ((k : Rat) - (labelBelowCount ell j : Rat))) := by
      apply Finset.sum_le_sum
      intro σ _
      exact symdiffCard_le_two_t n a hn k hk ell hj σ
    have hconst : (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun _σ =>
        2 * ((k : Rat) - (labelBelowCount ell j : Rat))) =
        2 * ((k : Rat) - (labelBelowCount ell j : Rat)) * (Fintype.card (Equiv.Perm (Fin n)) : Rat) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hconst] at h1
    exact h1
  unfold symdiffExpectation
  rw [div_le_iff₀ hpos]
  exact hsum_le

/-- The mismatch sum over the uniform source equals the disagreement probability:
    each permutation carries mass `1/c`, so the weighted indicator sum is the
    raw count divided by `c`. -/
theorem mismatchSum_uniform (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ =>
      if tieRankSelected n a hn k ell σ = selectedPrefix n a hn k ell
        then (0 : Rat) else Dist.mass (GSR.uniformDist (Equiv.Perm (Fin n))) σ)) =
      disagreementProbability n a hn k ell := by
  have hmass : ∀ σ : Equiv.Perm (Fin n), Dist.mass (GSR.uniformDist (Equiv.Perm (Fin n))) σ =
      (Fintype.card (Equiv.Perm (Fin n)) : Rat)⁻¹ := fun σ => GSR.mass_uniformDist σ
  have hind : ∀ σ : Equiv.Perm (Fin n),
      (if tieRankSelected n a hn k ell σ = selectedPrefix n a hn k ell
        then (0 : Rat) else (Fintype.card (Equiv.Perm (Fin n)) : Rat)⁻¹) =
        (Fintype.card (Equiv.Perm (Fin n)) : Rat)⁻¹ *
          (if tieRankSelected n a hn k ell σ = selectedPrefix n a hn k ell then (0 : Rat) else 1) := by
    intro σ
    by_cases h : tieRankSelected n a hn k ell σ = selectedPrefix n a hn k ell
    · simp [h]
    · simp [h]
  unfold disagreementProbability
  simp_rw [hmass, hind]
  rw [← Finset.mul_sum, div_eq_mul_inv]
  ring

/-- The TV between the plain-prefix and tie-broken-prefix laws (pushforwards of the
    uniform tie-breaker source) is bounded by the disagreement probability: the
    coupling inequality (`tv_maps_le_mismatch`) plus the uniform-mass equality. -/
theorem tv_le_disagreementProbability_uniform (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) :
    Dist.tv ((GSR.uniformDist (Equiv.Perm (Fin n))).map (fun σ => tieRankSelected n a hn k ell σ))
        ((GSR.uniformDist (Equiv.Perm (Fin n))).map (fun _σ => selectedPrefix n a hn k ell)) ≤
      disagreementProbability n a hn k ell := by
  have hcoupling := tieRank_tv_coupling n a hn k ell (GSR.uniformDist (Equiv.Perm (Fin n)))
  have hsum := mismatchSum_uniform n a hn k ell
  exact hcoupling.trans (le_of_eq hsum)

/-- The full honest chain: the TV between the plain and tie-broken prefix laws is
    bounded by the disagreement probability, which is bounded by the expected
    disagreement cardinality, which is at most `2t`. -/
theorem tv_le_expectation_le_two_t (n a : Nat) (hn : 0 < n) (k : Nat)
    (hk : k ≤ n) (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j) :
    Dist.tv ((GSR.uniformDist (Equiv.Perm (Fin n))).map (fun σ => tieRankSelected n a hn k ell σ))
        ((GSR.uniformDist (Equiv.Perm (Fin n))).map (fun _σ => selectedPrefix n a hn k ell)) ≤
      2 * ((k : Rat) - (labelBelowCount ell j : Rat)) := by
  have h1 := tv_le_disagreementProbability_uniform n a hn k ell
  have h2 := disagreementProbability_le_symdiffExpectation n a hn k ell
  have h3 := symdiffExpectation_le_two_t n a hn k hk ell hj
  exact le_trans (le_trans h1 h2) h3

end Shufflemath