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

  The exact layer added on top:

* `labelBelowCount_reindex` / `sameLabelBelowCount_reindex` — invariance of the
  below-boundary and same-label-below counts under precomposition with `σ.symm`;
* `tieRank_boundary_rank_eq` / `tieRankSelected_mem_boundary_iff` /
  `tieRankSelected_trans_boundary` — the tie-broken rank of a boundary-label position
  is `L(j)` plus the relative-rank-within-`B` count, so membership in `Q σ` is the
  boundary-only relative-rank condition (equivariant under boundary-block permutations);
* `marginal_eq` / `marginal_total` / `marginal_const_card` / `marginal_probability` —
  the per-position marginal count `M(i)` is constant across the boundary block and
  satisfies `b · M(i) = c · t` (uniform marginal probability `t / b`);
* `symdiffCard_eq` — the exact disagreement cardinality `2k − 2|P ∩ Q σ|`;
* `exactExpectation` — the exact expectation `E_σ[D] = 2t(b − t)/b`;
* `tv_le_exactExpectation` — the honest chain with the exact value, `tv ≤ 2t(b−t)/b`.

The *exact* expectation `E_σ[D] = 2t(b−t)/b` (`b = labelEqCount ℓ j`) is formalized
(`exactExpectation`), derived from the per-position marginal count (`marginal_const_card`)
and the below-boundary selectedness; see the expectation-layer docstring.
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

/-- Reindexing invariance of the below-count: the number of positions with label
strictly below `j` is preserved under precomposition with `σ.symm`. -/
theorem labelBelowCount_reindex (n a : Nat) (ell : Fin n → Fin a)
    (σ : Equiv.Perm (Fin n)) (j : Fin a) :
    ((Finset.univ : Finset (Fin n)).filter fun x => (ell (σ.symm x)).val < (j).val).card =
      labelBelowCount ell j := by
  have himg : (Finset.univ : Finset (Fin n)).filter (fun x => (ell (σ.symm x)).val < (j).val) =
      ((Finset.univ : Finset (Fin n)).filter (fun k => (ell k).val < (j).val)).image σ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨σ.symm x, by simpa [Finset.mem_filter, Finset.mem_univ, true_and] using h,
        Equiv.apply_symm_apply σ x⟩
    · rintro ⟨k, hk, hkj⟩
      have hk' : (ell k).val < (j).val := by
        simpa [Finset.mem_filter, Finset.mem_univ, true_and] using hk
      rw [← hkj]
      simpa [Equiv.symm_apply_apply] using hk'
  rw [himg, Finset.card_image_of_injective _ (Equiv.injective σ)]
  rfl

/-- Reindexing invariance of the same-label below count: the number of
same-label positions ordered before `i` under the tie-breaker `σ` is the same as
the number of original same-label positions ordered before `σ i`. -/
theorem sameLabelBelowCount_reindex (n a : Nat) (ell : Fin n → Fin a)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter fun y =>
        (fun j' => ell (σ.symm j')) y = (fun j' => ell (σ.symm j')) (σ i) ∧
          y.val < (σ i).val).card =
      ((Finset.univ : Finset (Fin n)).filter fun z =>
        ell z = ell i ∧ (σ z).val < (σ i).val).card := by
  have himg : (Finset.univ : Finset (Fin n)).filter (fun y =>
        (fun j' => ell (σ.symm j')) y = (fun j' => ell (σ.symm j')) (σ i) ∧
          y.val < (σ i).val) =
      ((Finset.univ : Finset (Fin n)).filter fun z =>
        ell z = ell i ∧ (σ z).val < (σ i).val).image σ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      -- h.1 : ell (σ.symm y) = ell (σ.symm (σ i)) ; using σ.symm (σ i) = i
      have heq : ell (σ.symm (σ i)) = ell i := by simp
      have h1 : ell (σ.symm y) = ell i := by
        have h2 := h.1
        rw [heq] at h2
        exact h2
      have h2 : y.val < (σ i).val := h.2
      refine ⟨σ.symm y, ?_, Equiv.apply_symm_apply σ y⟩
      have h3 : (σ (σ.symm y)).val = y.val := by rw [Equiv.apply_symm_apply]
      exact ⟨h1, by rw [h3]; exact h2⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : ell z = ell i ∧ (σ z).val < (σ i).val := by exact hz
      have heq : (fun j' => ell (σ.symm j')) (σ z) = (fun j' => ell (σ.symm j')) (σ i) := by
        simp only []
        simp only [Equiv.symm_apply_apply]
        exact hz'.1
      exact ⟨heq, hz'.2⟩
  rw [himg, Finset.card_image_of_injective _ (Equiv.injective σ)]

/-- The tie-broken rank value of a boundary-label position decomposes as
`L(j)` (deterministic below-boundary count) plus the number of boundary-label
positions `w` ordered before it by `σ` (the relative-rank-within-B count). -/
theorem tieRank_boundary_rank_eq (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a} (σ : Equiv.Perm (Fin n)) {x : Fin n} (hx : ell x = j) :
    (tieRank n a hn ell σ x).val =
      labelBelowCount ell j +
        ((Finset.univ : Finset (Fin n)).filter fun w =>
          ell w = j ∧ (σ w).val < (σ x).val).card := by
  rw [tieRank_apply_eq_reindex_rankVal]
  rw [rankVal_eq_labelBelow_add_sameBelow]
  have heq1 : ell (σ.symm (σ x)) = ell x := by simp
  rw [heq1]
  have hbelow : labelBelowCount (fun j' => ell (σ.symm j')) (ell x) = labelBelowCount ell (ell x) := by
    unfold labelBelowCount
    rw [labelBelowCount_reindex]
    rfl
  have hSB : sameLabelBelowCount (fun j' => ell (σ.symm j')) (σ x) =
      ((Finset.univ : Finset (Fin n)).filter fun z => ell z = ell x ∧ (σ z).val < (σ x).val).card := by
    unfold sameLabelBelowCount
    exact sameLabelBelowCount_reindex n a ell σ x
  rw [hbelow, hSB, hx]

/-- Membership characterization for a boundary-label position: `x ∈ Q σ` iff its
relative-rank-within-B count is below `t = k − L(j)`. -/
theorem tieRankSelected_mem_boundary_iff (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (σ : Equiv.Perm (Fin n)) {x : Fin n} (hx : ell x = j) :
    x ∈ tieRankSelected n a hn k ell σ ↔
      ((Finset.univ : Finset (Fin n)).filter fun w =>
        ell w = j ∧ (σ w).val < (σ x).val).card < k - labelBelowCount ell j := by
  simp only [tieRankSelected, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [tieRank_boundary_rank_eq n a hn k ell σ hx]
  have hL : labelBelowCount ell j < k := hj.1
  omega

/-- **Equivariance under permutation of the boundary block.** Precomposing the
tie-breaker with a permutation `τ` of the boundary block (`w ∈ B ↔ τ w ∈ B`) moves
the boundary-selected set: `x ∈ Q (τ.trans ρ) ∩ B` iff `τ x ∈ Q ρ ∩ B`. -/
theorem tieRankSelected_trans_boundary (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    {τ : Equiv.Perm (Fin n)} (hB : ∀ w, ell w = j ↔ ell (τ w) = j)
    {ρ : Equiv.Perm (Fin n)} {x : Fin n} (hx : ell x = j) :
    (x ∈ tieRankSelected n a hn k ell (τ.trans ρ)) ↔
      (τ x ∈ tieRankSelected n a hn k ell ρ) := by
  have hxτ : ell (τ x) = j := (hB x).mp hx
  have hcard : ((Finset.univ : Finset (Fin n)).filter fun w =>
        ell w = j ∧ ((τ.trans ρ) w).val < ((τ.trans ρ) x).val).card =
      ((Finset.univ : Finset (Fin n)).filter fun z =>
        ell z = j ∧ (ρ z).val < (ρ (τ x)).val).card := by
    have himg : ((Finset.univ : Finset (Fin n)).filter fun w =>
          ell w = j ∧ ((τ.trans ρ) w).val < ((τ.trans ρ) x).val).image τ =
        (Finset.univ : Finset (Fin n)).filter fun z =>
          ell z = j ∧ (ρ z).val < (ρ (τ x)).val := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw' : ell w = j ∧ (ρ (τ w)).val < (ρ (τ x)).val := by
          simp only [Equiv.trans_apply] at hw
          exact hw
        exact ⟨(hB w).mp hw'.1, hw'.2⟩
      · intro hz
        refine ⟨τ.symm z, ?_, Equiv.apply_symm_apply τ z⟩
        have h1 : ell (τ.symm z) = j := by
          have h2 : ell (τ (τ.symm z)) = j := by
            rw [Equiv.apply_symm_apply]
            exact hz.1
          exact (hB (τ.symm z)).mpr h2
        have h2 : (τ.trans ρ) (τ.symm z) = ρ z := by
          rw [Equiv.trans_apply, Equiv.apply_symm_apply]
        rw [h2]
        exact ⟨h1, hz.2⟩
    rw [← himg, Finset.card_image_of_injective _ (Equiv.injective τ)]
  rw [tieRankSelected_mem_boundary_iff n a hn k ell hj (τ.trans ρ) hx,
    tieRankSelected_mem_boundary_iff n a hn k ell hj ρ hxτ, hcard]

/-- **Equal marginals**: for any two boundary-label positions `i` and `i'`, the
number of tie-breakers `σ` that select `i` equals the number that select `i'`.
This is the equivariance of the map `σ ↦ Q σ ∩ B` under post-composition. -/
theorem marginal_eq (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a} (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    {i i' : Fin n} (hi : ell i = j) (hi' : ell i' = j) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i ∈ tieRankSelected n a hn k ell σ).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i' ∈ tieRankSelected n a hn k ell σ).card := by
  by_cases heq : i = i'
  · subst heq; rfl
  · have hswapB : ∀ w, ell w = j ↔ ell ((Equiv.swap i i') w) = j := by
      intro w
      by_cases hw : w = i
      · subst hw
        rw [Equiv.swap_apply_left]
        exact ⟨fun _ => hi', fun _ => hi⟩
      · by_cases hw2 : w = i'
        · subst hw2
          rw [Equiv.swap_apply_right]
          exact ⟨fun _ => hi, fun _ => hi'⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hw hw2]
    have hinj : Function.Injective (fun (σ : Equiv.Perm (Fin n)) => (Equiv.swap i i').trans σ) := by
      intro σ σ' h
      ext y
      have h' := congrArg (fun f => f ((Equiv.swap i i').symm y)) h
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h'
      exact congrArg Fin.val h'
    have himg : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i ∈ tieRankSelected n a hn k ell σ).image
        (fun σ => (Equiv.swap i i').trans σ) =
        (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i' ∈ tieRankSelected n a hn k ell σ := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        have h := tieRankSelected_trans_boundary n a hn k ell hj hswapB (ρ := σ) hi'
        rw [Equiv.swap_apply_right] at h
        exact h.mpr hσ
      · intro hz
        have h := tieRankSelected_trans_boundary n a hn k ell hj hswapB (ρ := ρ) hi
        rw [Equiv.swap_apply_left] at h
        exact ⟨(Equiv.swap i i').trans ρ, h.mpr hz, by
          rw [← Equiv.trans_assoc, Equiv.swap_swap, Equiv.refl_trans]⟩
    rw [← himg, Finset.card_image_of_injective _ hinj]

/-- **Marginal total**: the sum of the per-position marginals over the boundary
block equals the number of tie-breakers times `t = k − L(j)`. -/
theorem marginal_total (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a} (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (hk : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun w => ell w = j).sum
        (fun i => ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i ∈ tieRankSelected n a hn k ell σ).card) =
      (Fintype.card (Equiv.Perm (Fin n))) * (k - labelBelowCount ell j) := by
  classical
  have hM : ∀ i, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i ∈ tieRankSelected n a hn k ell σ).card =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).sum fun σ => if i ∈ tieRankSelected n a hn k ell σ then 1 else 0 := by
    intro i
    rw [Finset.card_eq_sum_ones]
    simp [Finset.sum_filter]
  simp_rw [hM]
  rw [Finset.sum_comm]
  rw [show (Fintype.card (Equiv.Perm (Fin n)) : ℕ) = Finset.univ.card from rfl,
    ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro σ _
  -- inner: Σ_{i ∈ B} (if i ∈ Q σ then 1 else 0) = card (Q σ filter ell · = j)
  have hinner : ((Finset.univ : Finset (Fin n)).filter fun w => ell w = j).sum
        (fun i => if i ∈ tieRankSelected n a hn k ell σ then 1 else 0) =
      ((tieRankSelected n a hn k ell σ).filter fun i => ell i = j).card := by
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  rw [hinner, tieRankSelected_boundary_card n a hn k ell hj hk σ]

/-- **Uniform marginal**: the per-position marginal count over the boundary block
is constant and satisfies the exact total identity
`labelEqCount · M(i) = card · t`. -/
theorem marginal_const_card (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a} (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (hk : k ≤ n) (i0 : Fin n) (hi0 : ell i0 = j) :
    labelEqCount ell j *
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i0 ∈ tieRankSelected n a hn k ell σ).card =
      (Fintype.card (Equiv.Perm (Fin n))) * (k - labelBelowCount ell j) := by
  have htotal := marginal_total n a hn k ell hj hk
  have hconst : ∀ i ∈ (Finset.univ.filter fun w => ell w = j),
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i ∈ tieRankSelected n a hn k ell σ).card =
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i0 ∈ tieRankSelected n a hn k ell σ).card := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact marginal_eq n a hn k ell hj hi.2 hi0
  rw [Finset.sum_congr rfl (fun i hi => hconst i hi), Finset.sum_const] at htotal
  rw [show ((Finset.univ : Finset (Fin n)).filter fun w => ell w = j).card = labelEqCount ell j from rfl] at htotal
  exact htotal

/-- **Exact marginal probability**: over the uniform distribution on tie-breakers,
the probability that a boundary position `i` is selected equals `t / |B|`. -/
theorem marginal_probability (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a} (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (hk : k ≤ n) (i : Fin n) (hi : ell i = j) :
    (Nat.cast
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i ∈ tieRankSelected n a hn k ell σ).card : ℚ) /
      (Nat.cast (Fintype.card (Equiv.Perm (Fin n))) : ℚ) =
      (Nat.cast (k - labelBelowCount ell j) : ℚ) / (Nat.cast (labelEqCount ell j) : ℚ) := by
  have h := marginal_const_card n a hn k ell hj hk i hi
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≠ 0 := by
    have : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    exact_mod_cast ne_of_gt this
  have hB : (labelEqCount ell j : ℚ) ≠ 0 := by
    have h1 : 0 < ((Finset.univ : Finset (Fin n)).filter fun x => ell x = j).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    unfold labelEqCount at h1
    exact_mod_cast ne_of_gt h1
  have h2 := congrArg (fun x : ℕ => (x : ℚ)) h
  simp only [Nat.cast_mul, Nat.cast_sub, Nat.cast_id] at h2
  field_simp [hcard, hB]
  rw [mul_comm (labelEqCount ell j : ℚ)] at h2
  exact h2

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
* `exactExpectation` — the exact expectation `E_σ[D] = 2t(b − t)/b`, from the
  per-position marginal (`marginal_const_card`) and the boundary-localized identity.
* `tv_le_exactExpectation` — the honest chain with the exact value:
  `tv ≤ P(disagree) ≤ E[D] = 2t(b − t)/b`.

The *exact* expectation `E_σ[D] = 2t(b−t)/b` (`b = labelEqCount ell j`) is now
formalized (`exactExpectation`), together with the per-position marginal count
(`marginal_const_card`) and the disagreement-identity `symdiffCard_eq`. The remaining
bounded-slice follow-up is the joint `(R, J)` counting over `Equiv.Perm (Fin n)`
(`R = σ(B)` uniform over `b`-subsets, `J = σ(P_B)` uniform over `t`-subsets of `R`),
which would strengthen the per-position marginal to a joint-law statement.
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

/-- **Deterministic disagreement identity**: the symmetric-difference cardinality
between the plain and tie-broken prefixes equals `2k − 2|P ∩ Q σ|`. -/
theorem symdiffCard_eq (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    symdiffCard n a hn k ell σ =
      2 * k - 2 * ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card := by
  unfold symdiffCard
  rw [tieRankSelected_symdiff_card n a hn k hk ell σ]
  have hle : ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card ≤ k := by
    have h3 : ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card ≤
        (selectedPrefix n a hn k ell).card :=
      Finset.card_le_card (Finset.inter_subset_left)
    rw [selectedPrefix_card n a hn k ell, min_eq_left hk] at h3
    exact h3
  omega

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

/-- **Exact uniform-source expectation**: `E_σ[symdiffCard] = 2t(b − t)/b`, where
`t = k − L(j)` and `b = labelEqCount ell j`. Derived from the deterministic identity
plus the per-position marginal (`marginal_const_card`) and the below-boundary
selectedness. -/
theorem exactExpectation (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a} (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (hk : k ≤ n) :
    symdiffExpectation n a hn k ell =
      2 * ((k : Rat) - (labelBelowCount ell j : Rat)) *
        ((labelEqCount ell j : Rat) - ((k : Rat) - (labelBelowCount ell j : Rat))) /
        (labelEqCount ell j : Rat) := by
  classical
  have hjlt : labelBelowCount ell j < k := hj.1
  have hK : k < labelBelowCount ell j + labelEqCount ell j := hj.2
  have hb_pos : 0 < labelEqCount ell j := by omega
  have hB_mem : ∃ i : Fin n, ell i = j := by
    have h1 : (0 : Nat) < ((Finset.univ : Finset (Fin n)).filter fun x => ell x = j).card := hb_pos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h1
    exact ⟨i, by
      simp only [Finset.mem_filter] at hi
      exact hi.2⟩
  have hcardP : (selectedPrefix n a hn k ell).card = k := by
    rw [selectedPrefix_card n a hn k ell, min_eq_left hk]
  have hP_B_card : ((selectedPrefix n a hn k ell).filter fun i => ell i = j).card =
      k - labelBelowCount ell j :=
    selectedPrefix_boundary_card n a hn k ell hj hk
  have hP_below_card : ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val < (j).val).card =
      labelBelowCount ell j := rfl
  have hbelow : ∀ i : Fin n, (ell i).val < (j).val → i ∈ selectedPrefix n a hn k ell :=
    fun i hi => selectedPrefix_of_label_lt n a hn k ell hj hi
  -- the number of tie-breakers
  have hc_pos : (0 : Rat) < (Fintype.card (Equiv.Perm (Fin n)) : Rat) := by
    have h := perm_card_pos n
    exact_mod_cast h
  have hb_pos_rat : (0 : Rat) < (labelEqCount ell j : Rat) := by
    exact_mod_cast hb_pos
  have h_diff_nat : ∀ σ : Equiv.Perm (Fin n), symdiffCard n a hn k ell σ =
      2 * k - 2 * ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card :=
    fun σ => symdiffCard_eq n a hn k ell hk σ
  -- the per-element marginal count
  have hmarg : ∀ i : Fin n, ell i = j →
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i ∈ tieRankSelected n a hn k ell σ).card : Rat) =
        (Fintype.card (Equiv.Perm (Fin n)) : Rat) * ((k : Rat) - (labelBelowCount ell j : Rat)) / (labelEqCount ell j : Rat) := by
    intro i hi
    have h := marginal_const_card n a hn k ell hj hk i hi
    have hL : labelBelowCount ell j ≤ k := hjlt.le
    have h2 := congrArg (fun x : ℕ => (x : Rat)) h
    push_cast [Nat.cast_sub hL] at h2
    have hb_ne : (labelEqCount ell j : Rat) ≠ 0 := by exact_mod_cast ne_of_gt hb_pos
    field_simp [hb_ne]
    rw [mul_comm (labelEqCount ell j : Rat)] at h2
    exact h2
  -- the witness boundary position and its marginal
  obtain ⟨i0, hi0⟩ := hB_mem
  have hmarg_i0 : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i0 ∈ tieRankSelected n a hn k ell σ).card : Rat) =
      (Fintype.card (Equiv.Perm (Fin n)) : Rat) * ((k : Rat) - (labelBelowCount ell j : Rat)) / (labelEqCount ell j : Rat) :=
    hmarg i0 hi0
  -- the per-element filter sum over the boundary part of P
  have h_sum_boundary : ((selectedPrefix n a hn k ell).filter fun i => ell i = j).sum
      (fun i => ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i ∈ tieRankSelected n a hn k ell σ).card) =
    (k - labelBelowCount ell j) *
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i0 ∈ tieRankSelected n a hn k ell σ).card := by
    have hconst : ∀ i ∈ ((selectedPrefix n a hn k ell).filter fun i => ell i = j),
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i ∈ tieRankSelected n a hn k ell σ).card =
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i0 ∈ tieRankSelected n a hn k ell σ).card := by
      intro i hi
      rw [Finset.mem_filter] at hi
      exact marginal_eq n a hn k ell hj hi.2 hi0
    rw [Finset.sum_congr rfl (fun i hi => hconst i hi), Finset.sum_const, nsmul_eq_mul, hP_B_card]
    simp
  -- the total intersection sum over σ
  have h_total_int : (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ =>
        ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card) =
      labelBelowCount ell j * Fintype.card (Equiv.Perm (Fin n)) +
        (k - labelBelowCount ell j) *
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i0 ∈ tieRankSelected n a hn k ell σ).card := by
    -- helper: the below filter over P = the below filter over univ
    have h_below_card : ((selectedPrefix n a hn k ell).filter fun i => (ell i).val < (j).val).card =
        labelBelowCount ell j := by
      have h_eq : ((selectedPrefix n a hn k ell).filter fun i => (ell i).val < (j).val) =
          ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val < (j).val) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi
          exact hi.2
        · intro hi
          exact ⟨hbelow i hi, hi⟩
      rw [h_eq, hP_below_card]
    have h_per : ∀ σ : Equiv.Perm (Fin n),
        ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card =
          labelBelowCount ell j +
            ((selectedPrefix n a hn k ell).filter fun i => ell i = j).sum (fun i =>
              if i ∈ tieRankSelected n a hn k ell σ then 1 else 0) := by
      intro σ
      rw [show ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card =
          (selectedPrefix n a hn k ell).sum (fun i => if i ∈ tieRankSelected n a hn k ell σ then 1 else 0) from by
        rw [show ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)) =
            ((selectedPrefix n a hn k ell).filter fun i => i ∈ tieRankSelected n a hn k ell σ) from rfl,
          Finset.card_filter]]
      -- split the sum over P into below + not-below
      rw [← Finset.sum_filter_add_sum_filter_not (selectedPrefix n a hn k ell)
        (fun i => (ell i).val < (j).val)
        (fun i => if i ∈ tieRankSelected n a hn k ell σ then 1 else 0)]
      -- the below part: all indicators are 1
      have h_below_sum : ((selectedPrefix n a hn k ell).filter fun i => (ell i).val < (j).val).sum
          (fun i => if i ∈ tieRankSelected n a hn k ell σ then 1 else 0) = labelBelowCount ell j := by
        have key : ∀ i ∈ ((selectedPrefix n a hn k ell).filter fun i => (ell i).val < (j).val),
            (if i ∈ tieRankSelected n a hn k ell σ then 1 else 0) = 1 := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have h := tieRankSelected_of_label_lt n a hn k ell hj hi.2 σ
          simp only [h, ite_true]
        rw [show ((selectedPrefix n a hn k ell).filter fun i => (ell i).val < (j).val).sum
            (fun i => if i ∈ tieRankSelected n a hn k ell σ then 1 else 0) =
            ((selectedPrefix n a hn k ell).filter fun i => (ell i).val < (j).val).sum (fun _ => 1) from by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_filter] at hi
          have h := tieRankSelected_of_label_lt n a hn k ell hj hi.2 σ
          simp [h]]
        rw [Finset.sum_const, nsmul_eq_mul, h_below_card]
        simp only [mul_one, Nat.cast_id]
      rw [h_below_sum]
      -- the not-below part = the boundary part
      have h_not_below : ((selectedPrefix n a hn k ell).filter fun i => ¬((ell i).val < (j).val)) =
          ((selectedPrefix n a hn k ell).filter fun i => ell i = j) := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · intro hi
          by_cases heq : ell i = j
          · exact ⟨hi.1, heq⟩
          · exfalso
            have hle : (j).val ≤ (ell i).val := not_lt.mp hi.2
            have hne : (j).val ≠ (ell i).val := fun h => heq (Fin.ext h.symm)
            have hlt : (j).val < (ell i).val := Nat.lt_of_le_of_ne hle hne
            exact (selectedPrefix_of_label_gt n a hn k ell hj hlt) hi.1
        · intro hi
          refine ⟨hi.1, fun h => by
            have heq : (ell i).val = (j).val := congrArg Fin.val hi.2
            omega ⟩
      rw [h_not_below]
    -- sum over σ
    rw [Finset.sum_congr rfl (fun σ _ => h_per σ)]
    -- LHS: Σ_σ (L(j) + Σ_{i ∈ P∩B} indicator) = L(j)·c + Σ_{i ∈ P∩B} M(i)
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    -- the inner sum — rewrite as the boundary filter sum
    have h_inner : ∀ i ∈ ((selectedPrefix n a hn k ell).filter fun i => ell i = j),
        (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ =>
          if i ∈ tieRankSelected n a hn k ell σ then 1 else 0) =
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i ∈ tieRankSelected n a hn k ell σ).card := by
      intro i hi
      rw [Finset.sum_boole, Finset.card_filter]
      rfl
    have h_comm : (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ =>
        ((selectedPrefix n a hn k ell).filter fun i => ell i = j).sum (fun i =>
          if i ∈ tieRankSelected n a hn k ell σ then 1 else 0)) =
      ((selectedPrefix n a hn k ell).filter fun i => ell i = j).sum (fun i =>
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i ∈ tieRankSelected n a hn k ell σ).card) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl h_inner]
    rw [h_comm, h_sum_boundary]
    simp only [Nat.cast_id, mul_comm]
  -- the expectation
  unfold symdiffExpectation
  have h_sum_rat : (Finset.univ : Finset (Equiv.Perm (Fin n))).sum
      (fun σ => (symdiffCard n a hn k ell σ : Rat)) =
    2 * (k : Rat) * (Fintype.card (Equiv.Perm (Fin n)) : Rat) -
      2 * ((Finset.univ : Finset (Equiv.Perm (Fin n))).sum fun σ =>
        (((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card : Rat)) := by
    have key : ∀ σ : Equiv.Perm (Fin n),
        (symdiffCard n a hn k ell σ : Rat) =
          (2 * k : Rat) - 2 * (((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card : Rat) := by
      intro σ
      have hle : 2 * ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card ≤ 2 * k := by
        have h3 : ((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card ≤ (selectedPrefix n a hn k ell).card :=
          Finset.card_le_card (Finset.inter_subset_left)
        rw [hcardP] at h3
        omega
      rw [h_diff_nat σ]
      push_cast [Nat.cast_sub hle]
      rfl
    rw [Finset.sum_congr rfl (fun σ _ => key σ)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  -- the intersection sum in Rat
  have h_int_rat : (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ =>
        (((selectedPrefix n a hn k ell) ∩ (tieRankSelected n a hn k ell σ)).card : Rat)) =
      (labelBelowCount ell j : Rat) * (Fintype.card (Equiv.Perm (Fin n)) : Rat) +
        ((k : Rat) - (labelBelowCount ell j : Rat)) *
          (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i0 ∈ tieRankSelected n a hn k ell σ).card : Rat) := by
    have h2 := congrArg (fun x : ℕ => (x : Rat)) h_total_int
    push_cast [Nat.cast_sub hjlt.le] at h2
    exact h2
  rw [h_sum_rat, h_int_rat]
  -- the expectation = 2t(b−t)/b
  have hM_rat : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => i0 ∈ tieRankSelected n a hn k ell σ).card : Rat) =
      (Fintype.card (Equiv.Perm (Fin n)) : Rat) * ((k : Rat) - (labelBelowCount ell j : Rat)) / (labelEqCount ell j : Rat) := hmarg_i0
  rw [hM_rat]
  have hb_ne : (labelEqCount ell j : Rat) ≠ 0 := hb_pos_rat.ne'
  have hc_ne : (Fintype.card (Equiv.Perm (Fin n)) : Rat) ≠ 0 := hc_pos.ne'
  -- the arithmetic
  have h2 : (2 * (k : Rat) * (Fintype.card (Equiv.Perm (Fin n)) : Rat) -
      2 * ((labelBelowCount ell j : Rat) * (Fintype.card (Equiv.Perm (Fin n)) : Rat) +
        ((k : Rat) - (labelBelowCount ell j : Rat)) *
          ((Fintype.card (Equiv.Perm (Fin n)) : Rat) * ((k : Rat) - (labelBelowCount ell j : Rat)) / (labelEqCount ell j : Rat)))) /
      (Fintype.card (Equiv.Perm (Fin n)) : Rat) =
    2 * ((k : Rat) - (labelBelowCount ell j : Rat)) * ((labelEqCount ell j : Rat) - ((k : Rat) - (labelBelowCount ell j : Rat))) /
      (labelEqCount ell j : Rat) := by
    field_simp [hc_ne, hb_ne]
    ring
  exact h2

/-- The honest chain with the exact value: the TV between the plain and tie-broken
prefix laws is bounded by the disagreement probability, which is bounded by the exact
expected disagreement cardinality `2t(b − t)/b`. -/
theorem tv_le_exactExpectation (n a : Nat) (hn : 0 < n) (k : Nat)
    (hk : k ≤ n) (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j) :
    Dist.tv ((GSR.uniformDist (Equiv.Perm (Fin n))).map (fun σ => tieRankSelected n a hn k ell σ))
        ((GSR.uniformDist (Equiv.Perm (Fin n))).map (fun _σ => selectedPrefix n a hn k ell)) ≤
      2 * ((k : Rat) - (labelBelowCount ell j : Rat)) *
        ((labelEqCount ell j : Rat) - ((k : Rat) - (labelBelowCount ell j : Rat))) /
        (labelEqCount ell j : Rat) := by
  have h1 := tv_le_disagreementProbability_uniform n a hn k ell
  have h2 := disagreementProbability_le_symdiffExpectation n a hn k ell
  have h3 := exactExpectation n a hn k ell hj hk
  rw [h3] at h2
  exact le_trans h1 h2

end Shufflemath