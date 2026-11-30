module

public import Shufflemath.FiniteDeck.BoundaryFiber

@[expose] public section

namespace Shufflemath

open Shufflemath.FiniteDeck

/-!
## Conditional TV for the tie-broken prefix — the boundary-block conditional layer

This module lands the conditional disagreement / TV layer of the §4.3 exact
uniform-source expectation machinery (`TieRankCoupling.lean`): the plain prefix
`selectedPrefix` and the tie-broken prefix `tieRankSelected` agree outside the
boundary block, so their disagreement probability is governed entirely by the
`t`-subset event over the boundary block (`t = k − L(j)`, `b = labelEqCount ell j`).

Facts:

* `plainBoundarySel` — the plain prefix restricted to the boundary block
  (the `t`-subset `X₀` of `boundarySet ell j`);
* `boundarySel_fiber_prob` — every `t`-subset `X` of the boundary block occurs
  as the boundary-restricted selected set for exactly
  `|Perm (Fin n)| / choose b t` tie-breakers, so its conditional probability is
  `1 / choose b t`;
* `plainBoundary_fiber_prob` — the plain prefix's boundary-restricted subset
  occurs with probability `1 / choose b t`;
* `prefix_ne_iff_boundary_ne` / `prefix_eq_iff_boundary_eq` — the disagreement
  bridge: the two prefixes differ iff their boundary-restricted subsets differ;
* `disagreementProbability_eq_one_sub` — **the exact disagreement probability**:
  `disagreementProbability = 1 − 1 / choose b t`;
* `tv_le_conditionalDisagreement` — the sharp conditional TV bound:
  `TV(plain, tie-broken) ≤ 1 − 1 / choose b t`;
* `conditionalDisagreement_le_quarter_b` — the small-case bound
  `disagreementProbability ≤ b / 4` (the `m/(4·2^r)`-style form; exact for
  `b = 2, 3` and trivial for `b ≥ 4`).

Standard axioms only.
-/

/-- **The plain prefix restricted to the boundary block.** The `t` boundary-label
positions selected by the (deterministic, tie-breaker-free) plain prefix. -/
noncomputable def plainBoundarySel (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) (j : Fin a) : Finset (Fin n) :=
  (selectedPrefix n a hn k ell).filter fun x => ell x = j

/-- The boundary-restricted fiber probability is constant over `t`-subsets:
each `t`-subset of the boundary block is the boundary-restricted selected set for
exactly `|Perm (Fin n)| / choose b t` tie-breakers. -/
theorem boundarySel_fiber_prob (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a)
    {j : Fin a} (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (hk : k ≤ n)
    (X : Finset (Fin n)) (hX : X ⊆ boundarySet ell j)
    (hcard : Finset.card X = k - labelBelowCount ell j) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = X).card /
        (Fintype.card (Equiv.Perm (Fin n)) : Rat) =
      1 / (Nat.choose (labelEqCount ell j) (k - labelBelowCount ell j) : Rat) := by
  classical
  have hbpos : 0 < labelEqCount ell j := by omega
  have htpos : 0 < k - labelBelowCount ell j := by omega
  have htle : k - labelBelowCount ell j ≤ labelEqCount ell j := by
    have hcardX : Finset.card X ≤ (boundarySet ell j).card := Finset.card_le_card hX
    have hcardB : (boundarySet ell j).card = labelEqCount ell j := rfl
    rw [hcardB] at hcardX
    rwa [hcard] at hcardX
  -- every σ has boundarySel a t-subset of the boundary block
  have hsel : ∀ σ : Equiv.Perm (Fin n), boundarySel n a hn k ell j σ ∈
      Finset.powersetCard (k - labelBelowCount ell j) (boundarySet ell j) := by
    intro σ
    apply Finset.mem_powersetCard.mpr
    have hle : boundarySel n a hn k ell j σ ⊆ boundarySet ell j := by
      intro x hx
      simp only [boundarySel, Finset.mem_filter] at hx
      exact boundarySet_mem_iff.mpr hx.2
    have hcardSel : (boundarySel n a hn k ell j σ).card = k - labelBelowCount ell j :=
      tieRankSelected_boundary_card n a hn k ell hj hk σ
    exact ⟨hle, hcardSel⟩
  -- the fiber cards sum to |Perm|
  have hsum : ∑ Y ∈ Finset.powersetCard (k - labelBelowCount ell j) (boundarySet ell j),
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = Y).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := Finset.powersetCard (k - labelBelowCount ell j) (boundarySet ell j))
      (f := fun σ => boundarySel n a hn k ell j σ) (fun σ _ => hsel σ)
    rw [Finset.card_univ] at h
    exact h.symm
  -- the fiber card is constant over t-subsets of the boundary block
  have hconst : ∀ Y : Finset (Fin n), Y ⊆ boundarySet ell j →
      Finset.card Y = k - labelBelowCount ell j →
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = Y).card =
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = X).card := by
    intro Y hY hcardY
    exact (boundarySel_fiber_card_const n a hn k ell hj Y X hY hX (hcardY.trans hcard.symm)).symm
  -- the sum is choose(b,t) * fiberCard(X)
  have hsumconst : ∑ Y ∈ Finset.powersetCard (k - labelBelowCount ell j) (boundarySet ell j),
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = Y).card =
      (Finset.powersetCard (k - labelBelowCount ell j) (boundarySet ell j)).card *
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = X).card := by
    have hsumeq : (∑ Y ∈ Finset.powersetCard (k - labelBelowCount ell j) (boundarySet ell j),
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = Y).card) =
      (∑ Y ∈ Finset.powersetCard (k - labelBelowCount ell j) (boundarySet ell j),
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = X).card) := by
      apply Finset.sum_congr rfl
      intro Y hY
      exact hconst Y (Finset.mem_powersetCard.mp hY).1 (Finset.mem_powersetCard.mp hY).2
    rw [hsumeq, Finset.sum_const, Nat.nsmul_eq_mul]
  have hkey : (Finset.powersetCard (k - labelBelowCount ell j) (boundarySet ell j)).card *
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = X).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← hsumconst]; exact hsum
  have hchoose : (Finset.powersetCard (k - labelBelowCount ell j) (boundarySet ell j)).card =
      Nat.choose (labelEqCount ell j) (k - labelBelowCount ell j) := by
    rw [Finset.card_powersetCard]
    have hcardB : (boundarySet ell j).card = labelEqCount ell j := rfl
    rw [hcardB]
  rw [hchoose] at hkey
  -- convert to Rats and divide
  have hchoose_pos : 0 < (Nat.choose (labelEqCount ell j) (k - labelBelowCount ell j) : Rat) := by
    exact_mod_cast Nat.choose_pos htle
  have hc_pos : (0 : Rat) < (Fintype.card (Equiv.Perm (Fin n)) : Rat) := by
    exact_mod_cast perm_card_pos n
  have hkey_rat : (Nat.choose (labelEqCount ell j) (k - labelBelowCount ell j) : Rat) *
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = X).card =
      (Fintype.card (Equiv.Perm (Fin n)) : Rat) := by
    exact_mod_cast hkey
  have h2 : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = X).card /
      (Fintype.card (Equiv.Perm (Fin n)) : Rat) =
      1 / (Nat.choose (labelEqCount ell j) (k - labelBelowCount ell j) : Rat) := by
    field_simp [hc_pos.ne', hchoose_pos.ne']
    rw [mul_comm _ _]
    exact hkey_rat
  exact h2

/-- **The plain prefix's boundary-restricted subset occurs as the fiber for
exactly `|Perm| / choose b t` tie-breakers** — a direct corollary of
`boundarySel_fiber_prob`. -/
theorem plainBoundary_fiber_prob (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (hk : k ≤ n) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => boundarySel n a hn k ell j σ = plainBoundarySel n a hn k ell j).card /
        (Fintype.card (Equiv.Perm (Fin n)) : Rat) =
      1 / (Nat.choose (labelEqCount ell j) (k - labelBelowCount ell j) : Rat) := by
  classical
  have hXmem : (plainBoundarySel n a hn k ell j) ⊆ boundarySet ell j := by
    intro x hx
    simp only [plainBoundarySel, Finset.mem_filter] at hx
    exact boundarySet_mem_iff.mpr hx.2
  have hXcard : Finset.card (plainBoundarySel n a hn k ell j) = k - labelBelowCount ell j := by
    rw [plainBoundarySel]
    exact selectedPrefix_boundary_card n a hn k ell hj hk
  exact boundarySel_fiber_prob n a hn k ell hj hk (plainBoundarySel n a hn k ell j) hXmem hXcard

/-- The disagreement bridge: the two prefixes differ iff their boundary-restricted
subsets differ (agreeing outside the boundary block). -/
theorem prefix_ne_iff_boundary_ne (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (σ : Equiv.Perm (Fin n)) :
    (tieRankSelected n a hn k ell σ ≠ selectedPrefix n a hn k ell) ↔
      (boundarySel n a hn k ell j σ ≠ plainBoundarySel n a hn k ell j) := by
  constructor
  · intro hne hb
    apply hne
    apply Finset.ext
    intro x
    by_cases hx : ell x = j
    · constructor
      · intro hxQ
        have hxB : x ∈ boundarySel n a hn k ell j σ := by
          simp only [boundarySel, Finset.mem_filter]
          exact ⟨hxQ, hx⟩
        rw [hb] at hxB
        simp only [plainBoundarySel, Finset.mem_filter] at hxB
        exact hxB.1
      · intro hxP
        have hxP' : x ∈ plainBoundarySel n a hn k ell j := by
          simp only [plainBoundarySel, Finset.mem_filter]
          exact ⟨hxP, hx⟩
        rw [← hb] at hxP'
        simp only [boundarySel, Finset.mem_filter] at hxP'
        exact hxP'.1
    · exact (selectedPrefix_tieRankSelected_agree_outside_boundary n a hn k ell hj σ hx).symm
  · intro hne he
    apply hne
    exact congrArg (fun S => S.filter (fun x => ell x = j)) he

/-- **The bridge in equality form**: the full prefixes are equal iff the
boundary-restricted subsets are equal. -/
theorem prefix_eq_iff_boundary_eq (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (σ : Equiv.Perm (Fin n)) :
    (tieRankSelected n a hn k ell σ = selectedPrefix n a hn k ell) ↔
      (boundarySel n a hn k ell j σ = plainBoundarySel n a hn k ell j) := by
  constructor
  · intro h
    exact congrArg (fun S => S.filter (fun x => ell x = j)) h
  · intro h
    apply Finset.ext
    intro x
    by_cases hx : ell x = j
    · constructor
      · intro hxQ
        have hxB : x ∈ boundarySel n a hn k ell j σ := by
          simp only [boundarySel, Finset.mem_filter]
          exact ⟨hxQ, hx⟩
        rw [h] at hxB
        simp only [plainBoundarySel, Finset.mem_filter] at hxB
        exact hxB.1
      · intro hxP
        have hxP' : x ∈ plainBoundarySel n a hn k ell j := by
          simp only [plainBoundarySel, Finset.mem_filter]
          exact ⟨hxP, hx⟩
        rw [← h] at hxP'
        simp only [boundarySel, Finset.mem_filter] at hxP'
        exact hxP'.1
    · exact (selectedPrefix_tieRankSelected_agree_outside_boundary n a hn k ell hj σ hx).symm

/-- **Conditional disagreement probability**: the plain prefix `P` and the
tie-broken prefix `Q σ` agree outside the boundary block, so they disagree iff
their boundary-restricted subsets differ. Every `t`-subset of the boundary
block occurs with equal mass `1 / choose b t`, hence
`disagreementProbability = 1 − 1/choose b t`. -/
theorem disagreementProbability_eq_one_sub (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (hk : k ≤ n) :
    disagreementProbability n a hn k ell =
      1 - 1 / (Nat.choose (labelEqCount ell j) (k - labelBelowCount ell j) : Rat) := by
  classical
  have hsum0 : ∑ σ : Equiv.Perm (Fin n),
      (if tieRankSelected n a hn k ell σ = selectedPrefix n a hn k ell then (0 : Rat) else 1) =
      ∑ σ : Equiv.Perm (Fin n),
        (if boundarySel n a hn k ell j σ = plainBoundarySel n a hn k ell j then (0 : Rat) else 1) := by
    apply Finset.sum_congr rfl
    intro σ _
    exact if_congr (prefix_eq_iff_boundary_eq n a hn k ell hj σ) rfl rfl
  have hstep : ∑ σ : Equiv.Perm (Fin n),
      (if boundarySel n a hn k ell j σ = plainBoundarySel n a hn k ell j then (0 : Rat) else 1) =
      ∑ σ : Equiv.Perm (Fin n),
        (if boundarySel n a hn k ell j σ ≠ plainBoundarySel n a hn k ell j then (1 : Rat) else 0) := by
      apply Finset.sum_congr rfl
      intro σ _
      by_cases h : boundarySel n a hn k ell j σ = plainBoundarySel n a hn k ell j
      · rw [h]; simp
      · simp [h]
  have hnum : disagreementProbability n a hn k ell =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
        boundarySel n a hn k ell j σ ≠ plainBoundarySel n a hn k ell j).card /
        (Fintype.card (Equiv.Perm (Fin n)) : Rat) := by
    unfold disagreementProbability
    rw [hsum0, hstep, ← Finset.natCast_card_filter]
  -- #{σ | boundarySel ≠ plainBoundary} = c − #{σ | boundarySel = plainBoundary}
  have hcard_ne : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
        boundarySel n a hn k ell j σ ≠ plainBoundarySel n a hn k ell j).card =
      Fintype.card (Equiv.Perm (Fin n)) -
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
          boundarySel n a hn k ell j σ = plainBoundarySel n a hn k ell j).card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ]
  rw [hcard_ne] at hnum
  have hle : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
        boundarySel n a hn k ell j σ = plainBoundarySel n a hn k ell j).card ≤
      Fintype.card (Equiv.Perm (Fin n)) := by
    have := Finset.card_filter_le (Finset.univ : Finset (Equiv.Perm (Fin n))) (fun σ => boundarySel n a hn k ell j σ = plainBoundarySel n a hn k ell j)
    rw [Finset.card_univ] at this
    exact this
  rw [Nat.cast_sub hle] at hnum
  rw [hnum]
  have hfiber := plainBoundary_fiber_prob n a hn k ell hj hk
  have key : ((Fintype.card (Equiv.Perm (Fin n)) : Rat) -
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
          boundarySel n a hn k ell j σ = plainBoundarySel n a hn k ell j).card) /
        (Fintype.card (Equiv.Perm (Fin n)) : Rat) =
      1 - ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
          boundarySel n a hn k ell j σ = plainBoundarySel n a hn k ell j).card /
        (Fintype.card (Equiv.Perm (Fin n)) : Rat) := by
    rw [sub_div]
    have hc_ne : (Fintype.card (Equiv.Perm (Fin n)) : Rat) ≠ 0 := by
      simp only [ne_eq, Nat.cast_eq_zero]
      exact (perm_card_pos n).ne'
    rw [div_self hc_ne]
  rw [key, hfiber]

/-- **The sharp conditional TV bound**: the plain and tie-broken prefix laws are
within `1 − 1/choose b t` total variation, where `b = labelEqCount ell j` and
`t = k − L(j)`. This chains the coupling bound with the exact disagreement
identity — the conditional version of the plain `tv_le_expectation_le_two_t`
chain, with the `2t` / `2t(b−t)/b` expectations replaced by the sharp
`1 − 1/choose b t`. -/
theorem tv_le_conditionalDisagreement (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (hk : k ≤ n) :
    Dist.tv ((GSR.uniformDist (Equiv.Perm (Fin n))).map (fun σ => tieRankSelected n a hn k ell σ))
        ((GSR.uniformDist (Equiv.Perm (Fin n))).map (fun _σ => selectedPrefix n a hn k ell)) ≤
      1 - 1 / (Nat.choose (labelEqCount ell j) (k - labelBelowCount ell j) : Rat) := by
  have h1 := tv_le_disagreementProbability_uniform n a hn k ell
  rw [disagreementProbability_eq_one_sub n a hn k ell hj hk] at h1
  exact h1

/-- **The small-case bound**: `disagreementProbability ≤ b/4` — the familiar
`m/(4·2^r)`-style form (`m/4`-like per-block denominator). Proof by cases:
- `b ≥ 4`: `1 − 1/choose ≤ 1 ≤ b/4` — trivial.
- `b = 3`: `t ∈ {1, 2}` and `choose 3 t = 3`, so `1 − 1/3 = 2/3 ≤ 3/4`.
- `b = 2`: `t = 1` and `choose 2 1 = 2`, so `1 − 1/2 = 1/2 ≤ 2/4`. -/
theorem conditionalDisagreement_le_quarter_b (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) {j : Fin a}
    (hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j)
    (hk : k ≤ n) :
    disagreementProbability n a hn k ell ≤ (labelEqCount ell j : Rat) / 4 := by
  rw [disagreementProbability_eq_one_sub n a hn k ell hj hk]
  have hb2 : 2 ≤ labelEqCount ell j := by omega
  rcases lt_or_ge (labelEqCount ell j) 4 with hlt | hge
  · -- b = 2 or 3
    have h2 : labelEqCount ell j = 2 ∨ labelEqCount ell j = 3 := by omega
    rcases h2 with h2 | h2
    · rw [h2]
      have ht1' : k - labelBelowCount ell j = 1 := by omega
      rw [ht1']
      norm_num [Nat.choose]
    · rw [h2]
      have ht_pair : k - labelBelowCount ell j = 1 ∨ k - labelBelowCount ell j = 2 := by omega
      rcases ht_pair with ht' | ht'
      · rw [ht']; norm_num [Nat.choose]
      · rw [ht']; norm_num [Nat.choose]
  · -- b ≥ 4
    have hchoose : 0 < Nat.choose (labelEqCount ell j) (k - labelBelowCount ell j) := by
      have htpos : 0 < k - labelBelowCount ell j := by omega
      have htlt : k - labelBelowCount ell j ≤ labelEqCount ell j := by omega
      exact Nat.choose_pos htlt
    have hchoose_rat : (0 : Rat) < (Nat.choose (labelEqCount ell j) (k - labelBelowCount ell j) : Rat) := by
      exact_mod_cast hchoose
    have h1 : (1 : Rat) - 1 / (Nat.choose (labelEqCount ell j) (k - labelBelowCount ell j) : Rat) ≤ 1 := by
      have : (0 : Rat) < 1 / (Nat.choose (labelEqCount ell j) (k - labelBelowCount ell j) : Rat) := by positivity
      linarith
    have h2 : (1 : Rat) ≤ (labelEqCount ell j : Rat) / 4 := by
      have h3 : (4 : Rat) ≤ (labelEqCount ell j : Rat) := by exact_mod_cast hge
      linarith
    linarith

end Shufflemath
