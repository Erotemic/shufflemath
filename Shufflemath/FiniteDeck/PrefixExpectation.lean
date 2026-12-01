module

public import Mathlib.Tactic
public import Shufflemath.FiniteDeck.BoundaryBlock
public import Shufflemath.FiniteDeck.StablePrefix
public import Shufflemath.FiniteDeck.Gate6TieRank
public import Shufflemath.FiniteDeck.ConditionalTV
public import Shufflemath.FiniteDeck.BoundaryExpectation
public import Shufflemath.FiniteDeck.TieRankCoupling
public import Shufflemath.FiniteDeck.BiasedRankLaw
public import Shufflemath.Finite
public import Shufflemath.GSR

@[expose] public section

namespace Shufflemath.FiniteDeck

/-!
# §4.3/§4.4 integration layer — the empty-block base

The deterministic base of the §4.3 binding theorem (guide §4): when the
boundary block is empty, the cut falls exactly at a label boundary and the
plain and tie-broken prefixes agree for every tie-breaker.

* `le_labelBelowCount` — the strict count is weak-monotone.
* `weakCount_eq_strict_next_label` — `L(j) + E(j) = L(j+1)`.
* `sameLabelBelowCount_le_eqCount_sub_one` — `sameLabelBelow ≤ E − 1`.

Standard axioms only.
-/

variable {n a : Nat}

/-- `j₁ ≤ j₂` implies `labelBelowCount ell j₁ ≤ labelBelowCount ell j₂`. -/
theorem le_labelBelowCount {ell : Fin n → Fin a} {j₁ j₂ : Fin a} (h : (j₁).val ≤ (j₂).val) :
    labelBelowCount ell j₁ ≤ labelBelowCount ell j₂ := by
  have hsub : (Finset.univ : Finset (Fin n)).filter (fun i => (ell i).val < (j₁).val) ⊆
      (Finset.univ : Finset (Fin n)).filter (fun i => (ell i).val < (j₂).val) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Nat.lt_of_lt_of_le hi h
  exact Finset.card_le_card hsub

/-- `L(j) + E(j) = L(j+1)`. -/
theorem weakCount_eq_strict_next_label {ell : Fin n → Fin a} {j : Fin a} (hjlt : (j).val + 1 < a) :
    labelBelowCount ell j + labelEqCount ell j = labelBelowCount ell ⟨(j).val + 1, hjlt⟩ := by
  have key : ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val ≤ (j).val).card =
      labelBelowCount ell j + labelEqCount ell j := (labelLeCount_eq_filter ell j).symm
  have hfilter : (Finset.univ : Finset (Fin n)).filter (fun i => (ell i).val ≤ (j).val) =
      (Finset.univ : Finset (Fin n)).filter (fun i => (ell i).val < ((j).val + 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : (j).val < a := (j).isLt
    omega
  rw [← key, hfilter]
  rfl

/-- `sameLabelBelowCount i ≤ labelEqCount (ell i) − 1` — the fiber of `i` contains `i`. -/
theorem sameLabelBelowCount_le_eqCount_sub_one {ell : Fin n → Fin a} (i : Fin n) :
    sameLabelBelowCount ell i + 1 ≤ labelEqCount ell (ell i) := by
  have hsplit : (Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i) =
      (Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val < i.val) ∪
        (Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val ≥ i.val) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      by_cases hx : x.val < i.val
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨heq, _⟩ | ⟨heq, _⟩)
      · exact heq
      · exact heq
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val < i.val))
      ((Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val ≥ i.val)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    omega
  have hi : i ∈ (Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val ≥ i.val) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, le_refl i.val⟩
  have hcard_ge : 1 ≤ ((Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val ≥ i.val)).card := by
    have hmem : i ∈ (Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val ≥ i.val) := hi
    exact Finset.card_pos.mpr ⟨i, hmem⟩
  have hcard : ((Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i)).card =
      ((Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val < i.val)).card +
        ((Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val ≥ i.val)).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hfiber : labelEqCount ell (ell i) = ((Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i)).card := rfl
  rw [hfiber]
  have hdef : sameLabelBelowCount ell i =
      ((Finset.univ : Finset (Fin n)).filter (fun x => ell x = ell i ∧ x.val < i.val)).card := rfl
  rw [hdef, hcard]
  omega



/-- The σ-predecessor same-label count is bounded by the fiber minus one. -/
theorem sigmaBelowCount_le_eqCount_sub_one {ell : Fin n → Fin a} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    ((Finset.univ : Finset (Fin n)).filter fun w => ell w = ell i ∧ (σ w).val < (σ i).val).card
      + 1 ≤ labelEqCount ell (ell i) := by
  have hsplit : (Finset.univ : Finset (Fin n)).filter (fun w => ell w = ell i) =
      (Finset.univ : Finset (Fin n)).filter (fun w => ell w = ell i ∧ (σ w).val < (σ i).val) ∪
        (Finset.univ : Finset (Fin n)).filter (fun w => ell w = ell i ∧ (σ w).val ≥ (σ i).val) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      by_cases hx : (σ w).val < (σ i).val
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨heq, _⟩ | ⟨heq, _⟩)
      · exact heq
      · exact heq
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin n)).filter (fun w => ell w = ell i ∧ (σ w).val < (σ i).val))
      ((Finset.univ : Finset (Fin n)).filter (fun w => ell w = ell i ∧ (σ w).val ≥ (σ i).val)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    omega
  have hpi : i ∈ (Finset.univ : Finset (Fin n)).filter (fun w => ell w = ell i ∧ (σ w).val ≥ (σ i).val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, le_refl _⟩
  have hcard_ge : 1 ≤ ((Finset.univ : Finset (Fin n)).filter (fun w => ell w = ell i ∧ (σ w).val ≥ (σ i).val)).card :=
    Finset.card_pos.mpr ⟨i, hpi⟩
  have hcard : ((Finset.univ : Finset (Fin n)).filter (fun w => ell w = ell i)).card =
      ((Finset.univ : Finset (Fin n)).filter (fun w => ell w = ell i ∧ (σ w).val < (σ i).val)).card +
        ((Finset.univ : Finset (Fin n)).filter (fun w => ell w = ell i ∧ (σ w).val ≥ (σ i).val)).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hfiber : labelEqCount ell (ell i) = ((Finset.univ : Finset (Fin n)).filter (fun w => ell w = ell i)).card := rfl
  rw [hfiber, hcard]
  omega

/-- In the empty-boundary case, the tie-broken and stable-sort prefixes agree at
every position: every rank value lies in `[L, L+E)` and `k` falls entirely
outside that interval, either at or above the lower end or at or above the
upper end. -/
theorem prefixes_agree_of_empty_boundary (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) (hempty : boundaryBlock ell k = ∅)
    (σ : Equiv.Perm (Fin n)) :
    selectedPrefix n a hn k ell = tieRankSelected n a hn k ell σ := by
  ext i
  simp only [selectedPrefix, tieRankSelected, Finset.mem_filter, Finset.mem_univ, true_and]
  have hL : labelBelowCount ell (ell i) ≤ rankVal n a ell i := by
    have hrank := rankVal_eq_labelBelow_add_sameBelow n a ell i
    omega
  have hLt : rankVal n a ell i < labelBelowCount ell (ell i) + labelEqCount ell (ell i) := by
    have hrank := rankVal_eq_labelBelow_add_sameBelow n a ell i
    have hcap := sameLabelBelowCount_le_eqCount_sub_one (ell := ell) (i := i)
    rw [hrank]
    omega
  have hLσ : labelBelowCount ell (ell i) ≤ (tieRank n a hn ell σ i).val := by
    have hsig := tieRank_boundary_rank_eq (n := n) (a := a) (hn := hn) (k := k) (ell := ell) (j := ell i) (σ := σ) (x := i) (hx := rfl)
    omega
  have hLtσ : (tieRank n a hn ell σ i).val < labelBelowCount ell (ell i) + labelEqCount ell (ell i) := by
    have hsig := tieRank_boundary_rank_eq (n := n) (a := a) (hn := hn) (k := k) (ell := ell) (j := ell i) (σ := σ) (x := i) (hx := rfl)
    have hcap := sigmaBelowCount_le_eqCount_sub_one (ell := ell) (i := i) (σ := σ)
    omega
  have hc : k ≤ labelBelowCount ell (ell i) ∨
      labelBelowCount ell (ell i) + labelEqCount ell (ell i) ≤ k := by
    rcases not_and_or.mp ((boundaryBlock_empty_iff ell).mp hempty (ell i)) with hlow | hhigh
    · left; omega
    · right; omega
  rcases hc with hle | hle
  · have h1 : ¬(rankVal n a ell i < k) := by omega
    have h2 : ¬((tieRank n a hn ell σ i).val < k) := by omega
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  · have h1 : rankVal n a ell i < k := by omega
    have h2 : (tieRank n a hn ell σ i).val < k := by omega
    exact ⟨fun _ => h2, fun _ => h1⟩

/-- In the empty-boundary case, the disagreement probability vanishes. -/
theorem disagreementProbability_eq_zero_of_empty_boundary (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) (hempty : boundaryBlock ell k = ∅) :
    disagreementProbability n a hn k ell = 0 := by
  unfold disagreementProbability
  have hagree : ∀ σ : Equiv.Perm (Fin n), tieRankSelected n a hn k ell σ = selectedPrefix n a hn k ell :=
    fun σ => (prefixes_agree_of_empty_boundary n a hn k ell hempty σ).symm
  have hs : (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ => if tieRankSelected n a hn k ell σ = selectedPrefix n a hn k ell
      then (0 : Rat) else 1) = 0 := by
    apply Finset.sum_eq_zero
    intro σ _
    rw [hagree σ]
    simp
  rw [hs, zero_div]

/-- **All-label conditional bound.** For any label word and any `k ≤ n`, the
disagreement probability is at most the boundary-block size over four: the block
is empty (both prefixes agree everywhere), or its nonempty fiber is the unique
crossing label's fiber with `conditionalDisagreement_le_quarter_b` applied. -/
theorem disagreement_le_boundaryCard_quarter (n a : Nat) (hn : 0 < n)
    (k : Nat) (hk : k ≤ n) (ell : Fin n → Fin a) :
    disagreementProbability n a hn k ell ≤ ((boundaryBlock ell k).card : Rat) / 4 := by
  by_cases hempty : boundaryBlock ell k = ∅
  · rw [disagreementProbability_eq_zero_of_empty_boundary n a hn k ell hempty, hempty]
    simp
  · have hblock : (boundaryBlock ell k).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨j, hfilter⟩ := boundaryBlock_eq_filter_of_nonempty ell k hblock
    obtain ⟨i, hi_mem⟩ := hblock
    have h2 : i ∈ (Finset.univ : Finset (Fin n)).filter (fun x => ell x = j) := by
      rw [← hfilter]
      exact hi_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    have heq : ell i = j := h2
    have hj : labelBelowCount ell j < k ∧ k < labelBelowCount ell j + labelEqCount ell j := by
      rw [← heq]
      exact boundaryBlock_mem ell k i |>.mp hi_mem
    have hcard : (boundaryBlock ell k).card = labelEqCount ell j := by
      rw [hfilter]
      rfl
    rw [hcard]
    exact conditionalDisagreement_le_quarter_b n a hn k ell hj hk


/-! ### §1.2 — the indicator-expectation double-count identity -/

/-- The general double-counting identity: the total weight times block size is the
sum over positions of the subtype-fiber weight. -/
theorem indicator_expectation_identity {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    (s : X → Finset I) (w : X → Rat) :
    ∑ x : X, w x * (s x).card = ∑ i : I, ∑ x : {x // i ∈ s x}, w x.val := by
  have step1 : ∀ x : X, w x * (s x).card = ∑ i ∈ s x, w x := by
    intro x
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have step2 : ∀ x : X, ∑ i ∈ s x, w x = ∑ i : I, if i ∈ s x then w x else 0 := by
    intro x
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ∑ x : X, w x * (s x).card
      = ∑ x : X, ∑ i : I, (if i ∈ s x then w x else 0) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [step1 x, step2 x]
    _ = ∑ i : I, ∑ x : X, (if i ∈ s x then w x else 0) :=
        Finset.sum_comm
    _ = ∑ i : I, ∑ x : {x // i ∈ s x}, w x.val := by
        refine Finset.sum_congr rfl ?_
        intro i _
        have h : (∑ x : X, (if i ∈ s x then w x else 0)) =
            ((Finset.filter (fun x => i ∈ s x) Finset.univ)).sum w := by
          rw [Finset.sum_filter]
        exact h.trans (Finset.sum_subtype (p := fun x => i ∈ s x)
          (Finset.filter (fun x => i ∈ s x) Finset.univ)
          (fun x => by simp [Finset.mem_filter, Finset.mem_univ]) w)

/-- `L(j) + E(j) ≤ n` — the weak count of a label never exceeds the deck size. -/
theorem labelLeCount_le_n (ell : Fin n → Fin a) (j : Fin a) :
    labelBelowCount ell j + labelEqCount ell j ≤ n := by
  have h : labelBelowCount ell j + labelEqCount ell j =
      ((Finset.univ : Finset (Fin n)).filter (fun i => (ell i).val ≤ (j).val)).card :=
    labelLeCount_eq_filter ell j
  have hcard : ((Finset.univ : Finset (Fin n)).filter (fun i => (ell i).val ≤ (j).val)).card ≤ n := by
    have hle := Finset.card_le_univ ((Finset.univ : Finset (Fin n)).filter fun i => (ell i).val ≤ (j).val)
    rw [Fintype.card_fin] at hle
    exact hle
  rw [h]
  exact hcard

/-- The boundary block at cut 0 is always empty. -/
theorem boundaryBlock_empty_zero (ell : Fin n → Fin a) : boundaryBlock ell 0 = ∅ := by
  rw [boundaryBlock_empty_iff ell]
  intro j h
  rcases h with ⟨hlt, _⟩
  omega

/-- The boundary block at cut n is always empty. -/
theorem boundaryBlock_empty_at_n (ell : Fin n → Fin a) : boundaryBlock ell n = ∅ := by
  rw [boundaryBlock_empty_iff ell]
  intro j h
  rcases h with ⟨_, hhigh⟩
  have hle := labelLeCount_le_n ell j
  omega

/-! ### §1.3 — the joint mismatch mass -/

/-- The joint source of biased label words and uniform priorities, internalizing
the `Nonempty (Fin n → Fin a)` instance from `ha` and `hn`. -/
noncomputable def jointBiasedSource {p : Fin a → Rat} (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    Dist ((Fin n → Fin a) × Equiv.Perm (Fin n)) :=
  haveI : Nonempty (Fin n → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  distProduct (biasedLabels p ha hn hp_nonneg hp_total) (GSR.uniformDist (Equiv.Perm (Fin n)))

/-- The joint-coupling mismatch mass of the two prefix maps under the independent
product source of biased label words and uniform priorities. -/
noncomputable def mismatchMassProduct {p : Fin a → Rat} (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) (k : Nat) : Rat :=
  (∑ z : (Fin n → Fin a) × Equiv.Perm (Fin n),
    if tieRankSelected n a hn k z.1 z.2 = selectedPrefix n a hn k z.1 then 0 else
      Dist.mass (jointBiasedSource (p := p) ha hn hp_nonneg hp_total) z)

theorem mismatchMass_eq_sum_biased (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) (k : Nat) :
    mismatchMassProduct (p := p) ha hn hp_nonneg hp_total k =
      ∑ ell : Fin n → Fin a, (∏ i, p (ell i)) * disagreementProbability n a hn k ell := by
  haveI : Nonempty (Fin n → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  have hmass : ∀ (ell : Fin n → Fin a) (σ : Equiv.Perm (Fin n)),
      Dist.mass (distProduct (biasedLabels p ha hn hp_nonneg hp_total) (GSR.uniformDist (Equiv.Perm (Fin n)))) (ell, σ) =
        (∏ i, p (ell i)) * Dist.mass (GSR.uniformDist (Equiv.Perm (Fin n))) σ := by
    intro ell σ
    rw [distProduct_mass, biasedLabels_mass]
  unfold mismatchMassProduct
  unfold jointBiasedSource
  rw [show (Finset.univ : Finset ((Fin n → Fin a) × Equiv.Perm (Fin n))) =
      (Finset.univ : Finset (Fin n → Fin a)) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n))) from by
    ext z
    simp [Finset.mem_univ]]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro ℓ _
  have hsplit : ∀ σ : Equiv.Perm (Fin n), (if tieRankSelected n a hn k ℓ σ = selectedPrefix n a hn k ℓ then (0 : Rat) else
      Dist.mass (distProduct (biasedLabels p ha hn hp_nonneg hp_total) (GSR.uniformDist (Equiv.Perm (Fin n)))) (ℓ, σ)) =
    (∏ i, p (ℓ i)) * (if tieRankSelected n a hn k ℓ σ = selectedPrefix n a hn k ℓ then (0 : Rat) else
      Dist.mass (GSR.uniformDist (Equiv.Perm (Fin n))) σ) := by
    intro σ
    rw [hmass ℓ σ]
    by_cases h : tieRankSelected n a hn k ℓ σ = selectedPrefix n a hn k ℓ
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl (fun σ _ => hsplit σ), ← Finset.mul_sum, mismatchSum_uniform]

/-- The joint prefix-mismatch mass vanishes at the endpoints `k = 0` and `k = n`. -/
theorem mismatchMass_eq_zero_at_endpoints (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) (k : Nat) (hk : k = 0 ∨ k = n) :
    mismatchMassProduct (p := p) ha hn hp_nonneg hp_total k = 0 := by
  haveI : Nonempty (Fin n → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  have hempty : ∀ z : (Fin n → Fin a) × Equiv.Perm (Fin n), boundaryBlock z.1 k = ∅ := by
    rcases hk with rfl | rfl
    · intro z
      exact boundaryBlock_empty_zero z.1
    · intro z
      exact boundaryBlock_empty_at_n z.1
  unfold mismatchMassProduct
  apply Finset.sum_eq_zero
  intro z _
  have hagree := prefixes_agree_of_empty_boundary n a hn k z.1 (hempty z) z.2
  rw [hagree]
  simp

/-- **The single-pile averaged coupling bound**: for IID biased labels the
joint prefix-mismatch mass is at most `n * pmax / 4`, and zero at the endpoints. -/
theorem mismatchMass_le_budget (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) (pmax : Rat) (hpmax : ∀ j, p j ≤ pmax)
    (k : Nat) (hk : k ≤ n) :
    mismatchMassProduct (p := p) ha hn hp_nonneg hp_total k ≤ (n : Rat) * pmax / 4 := by
  haveI : Nonempty (Fin n → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  have hmax0 : 0 ≤ pmax := le_trans (hp_nonneg ⟨0, ha⟩) (hpmax ⟨0, ha⟩)
  by_cases hk0 : k = 0
  · subst hk0
    rw [mismatchMass_eq_zero_at_endpoints p ha hn hp_nonneg hp_total 0 (Or.inl rfl)]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) hmax0) (by norm_num)
  · by_cases hk_n : k = n
    · rw [hk_n]
      rw [mismatchMass_eq_zero_at_endpoints p ha hn hp_nonneg hp_total n (Or.inr rfl)]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) hmax0) (by norm_num)
    · have hk1 : 0 < k := Nat.pos_of_ne_zero hk0
      have hk2 : k ≤ n - 1 := by omega
      rw [mismatchMass_eq_sum_biased p ha hn hp_nonneg hp_total k]
      have step1 : (∑ ell : Fin n → Fin a, (∏ i, p (ell i)) * disagreementProbability n a hn k ell) ≤
          ∑ ell : Fin n → Fin a, (∏ i, p (ell i)) * (((boundaryBlock ell k).card : Rat) / 4) := by
        refine Finset.sum_le_sum ?_
        intro ell _
        exact mul_le_mul_of_nonneg_left (disagreement_le_boundaryCard_quarter n a hn k hk ell)
          (Finset.prod_nonneg (f := fun i => p (ell i)) (s := Finset.univ) fun i _ => hp_nonneg (ell i))
      have step2 : (∑ ell : Fin n → Fin a, (∏ i, p (ell i)) * (((boundaryBlock ell k).card : Rat) / 4)) =
          (∑ ell : Fin n → Fin a, (∏ i, p (ell i)) * (boundaryBlock ell k).card) / 4 := by
        simp_rw [Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro ell _
        ring
      have step3 : (∑ ell : Fin n → Fin a, (∏ i, p (ell i)) * (boundaryBlock ell k).card) ≤ (n : Rat) * pmax := by
        rw [indicator_expectation_identity]
        exact expectedBlockCard_biased (p := p) ha hp_nonneg hp_total pmax hpmax k hk1 hk2
      calc (∑ ell : Fin n → Fin a, (∏ i, p (ell i)) * disagreementProbability n a hn k ell)
          ≤ ∑ ell : Fin n → Fin a, (∏ i, p (ell i)) * (((boundaryBlock ell k).card : Rat) / 4) := step1
        _ = (∑ ell : Fin n → Fin a, (∏ i, p (ell i)) * (boundaryBlock ell k).card) / 4 := step2
        _ ≤ ((n : Rat) * pmax) / 4 := by
            have h4 : (0 : Rat) ≤ 4 := by norm_num
            apply div_le_div_of_nonneg_right _ h4
            exact step3

/-! ### §1.3 law-level form — TV for the joint biased source -/

/-- **Law-level coupling bound**: the total variation between the tie-broken
prefix law and the plain-prefix law (pushforwards of the independent biased-label /
uniform-priority source) is at most `n * pmax / 4`. -/
theorem tv_maps_le_mismatch_budget (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) (pmax : Rat) (hpmax : ∀ j, p j ≤ pmax)
    (k : Nat) (hk : k ≤ n) :
    Dist.tv ((jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
        (fun z => tieRankSelected n a hn k z.1 z.2))
      ((jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
        (fun z => selectedPrefix n a hn k z.1)) ≤
    (n : Rat) * pmax / 4 := by
  have hcoupling := Dist.tv_maps_le_mismatch (jointBiasedSource (p := p) ha hn hp_nonneg hp_total)
    (fun z => tieRankSelected n a hn k z.1 z.2) (fun z => selectedPrefix n a hn k z.1)
  exact hcoupling.trans (mismatchMass_le_budget p ha hn hp_nonneg hp_total pmax hpmax k hk)

/-- **Zero at the endpoints, law level**: the total variation between the two prefix
laws vanishes at `k = 0` and `k = n` (both maps select every position or none). -/
theorem tv_maps_le_mismatch_endpoints (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1)
    (k : Nat) (hk : k = 0 ∨ k = n) :
    Dist.tv ((jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
        (fun z => tieRankSelected n a hn k z.1 z.2))
      ((jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
        (fun z => selectedPrefix n a hn k z.1)) = 0 := by
  have hcoupling := Dist.tv_maps_le_mismatch (jointBiasedSource (p := p) ha hn hp_nonneg hp_total)
    (fun z => tieRankSelected n a hn k z.1 z.2) (fun z => selectedPrefix n a hn k z.1)
  have hzero := mismatchMass_eq_zero_at_endpoints p ha hn hp_nonneg hp_total k hk
  have hle : Dist.tv ((jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
        (fun z => tieRankSelected n a hn k z.1 z.2))
      ((jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
        (fun z => selectedPrefix n a hn k z.1)) ≤ 0 := by
    have h1 : Dist.tv ((jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
        (fun z => tieRankSelected n a hn k z.1 z.2))
      ((jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
        (fun z => selectedPrefix n a hn k z.1)) ≤
        mismatchMassProduct (p := p) ha hn hp_nonneg hp_total k := hcoupling
    rw [hzero] at h1
    exact h1
  exact le_antisymm hle (Dist.tv_nonneg _ _)

/-! ### §2.1 — the generic product-mismatch union bound -/

/-- Generic mismatch mass: the source mass of the event on which two maps disagree. -/
noncomputable def mismatchMass {Ω X : Type*} [Fintype Ω] [DecidableEq X] (ρ : Dist Ω) (F G : Ω → X) : Rat :=
  (Finset.univ : Finset Ω).sum fun w => if F w = G w then 0 else Dist.mass ρ w

/-- **Union-bound for two prefix discrepancies over a product source**: if the
two global maps agree whenever the two marginal coordinate maps agree, then the
joint mismatch mass is at most the sum of the marginal mismatch masses. -/
theorem mismatchMass_product_le {α β X Y : Type*} [Fintype α] [Fintype β] [Fintype X] [Fintype Y]
    [DecidableEq α] [DecidableEq β] [DecidableEq X] [DecidableEq Y]
    [Nonempty α] [Nonempty β]
    (JL : Dist α) (JR : Dist β)
    (PL QL : α → X) (PR QR : β → Y)
    (F G : α × β → X × Y)
    (h : ∀ z : α × β, PL z.1 = QL z.1 → PR z.2 = QR z.2 → F z = G z) :
    mismatchMass (distProduct JL JR) F G ≤
      mismatchMass JL PL QL + mismatchMass JR PR QR := by
  have huniv : (Finset.univ : Finset (α × β)) =
      (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β) := by
    ext z
    simp [Finset.mem_univ]
  have hpoint : ∀ z : α × β,
      (if F z = G z then 0 else Dist.mass (distProduct JL JR) z) ≤
        (if PL z.1 = QL z.1 then (0 : Rat) else 1) * Dist.mass JL z.1 * Dist.mass JR z.2 +
        (if PR z.2 = QR z.2 then (0 : Rat) else 1) * Dist.mass JL z.1 * Dist.mass JR z.2 := by
    intro z
    obtain ⟨a, b⟩ := z
    rw [distProduct_mass]
    by_cases hfg : F ⟨a, b⟩ = G ⟨a, b⟩
    · rw [ite_eq_left hfg]
      have hA : (0 : Rat) ≤ (if PL a = QL a then (0 : Rat) else 1) * Dist.mass JL a * Dist.mass JR b := by
        by_cases h : PL a = QL a
        · simp [h]
        · simp [h]
          exact mul_nonneg (Dist.mass_nonneg JL a) (Dist.mass_nonneg JR b)
      have hB : (0 : Rat) ≤ (if PR b = QR b then (0 : Rat) else 1) * Dist.mass JL a * Dist.mass JR b := by
        by_cases h : PR b = QR b
        · simp [h]
        · simp [h]
          exact mul_nonneg (Dist.mass_nonneg JL a) (Dist.mass_nonneg JR b)
      linarith
    · have hnot : PL a ≠ QL a ∨ PR b ≠ QR b := by
        rw [← not_and_or]
        intro hcon
        exact hfg (h ⟨a, b⟩ hcon.1 hcon.2)
      rw [ite_eq_right hfg]
      rcases hnot with h1 | h1
      · have hA : (if PL a = QL a then (0 : Rat) else 1) = 1 := by
          by_cases h : PL a = QL a
          · exact absurd h h1
          · simp [h]
        rw [hA, one_mul]
        have hB : (0 : Rat) ≤ (if PR b = QR b then (0 : Rat) else 1) * Dist.mass JL a * Dist.mass JR b := by
          by_cases h : PR b = QR b
          · simp [h]
          · simp [h]
            exact mul_nonneg (Dist.mass_nonneg JL a) (Dist.mass_nonneg JR b)
        linarith
      · have hB : (if PR b = QR b then (0 : Rat) else 1) = 1 := by
          by_cases h : PR b = QR b
          · exact absurd h h1
          · simp [h]
        rw [hB, one_mul]
        have hA : (0 : Rat) ≤ (if PL a = QL a then (0 : Rat) else 1) * Dist.mass JL a * Dist.mass JR b := by
          by_cases h : PL a = QL a
          · simp [h]
          · simp [h]
            exact mul_nonneg (Dist.mass_nonneg JL a) (Dist.mass_nonneg JR b)
        linarith
  have hL : (Finset.univ : Finset (α × β)).sum
      (fun z => (if PL z.1 = QL z.1 then 0 else 1) * Dist.mass JL z.1 * Dist.mass JR z.2) =
      (Finset.univ : Finset α).sum (fun a => (if PL a = QL a then 0 else 1) * Dist.mass JL a) *
        (Finset.univ : Finset β).sum (fun b => Dist.mass JR b) := by
    rw [huniv, Finset.sum_product]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro a _
    show (Finset.univ : Finset β).sum (fun y => (if PL a = QL a then 0 else 1) * Dist.mass JL a * Dist.mass JR y) =
      (if PL a = QL a then 0 else 1) * Dist.mass JL a * (Finset.univ : Finset β).sum (fun b => Dist.mass JR b)
    rw [← Finset.mul_sum]
  have hR : (Finset.univ : Finset (α × β)).sum
      (fun z => (if PR z.2 = QR z.2 then 0 else 1) * Dist.mass JL z.1 * Dist.mass JR z.2) =
      (Finset.univ : Finset α).sum (fun a => Dist.mass JL a) *
        (Finset.univ : Finset β).sum (fun b => (if PR b = QR b then 0 else 1) * Dist.mass JR b) := by
    rw [huniv, Finset.sum_product]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro a _
    show (Finset.univ : Finset β).sum (fun y => (if PR y = QR y then 0 else 1) * Dist.mass JL a * Dist.mass JR y) =
      Dist.mass JL a * (Finset.univ : Finset β).sum (fun b => (if PR b = QR b then 0 else 1) * Dist.mass JR b)
    rw [show (fun y => (if PR y = QR y then 0 else 1) * Dist.mass JL a * Dist.mass JR y) =
        (fun y => Dist.mass JL a * ((if PR y = QR y then 0 else 1) * Dist.mass JR y)) from
        funext fun y => by ring]
    rw [← Finset.mul_sum]
  calc mismatchMass (distProduct JL JR) F G
      = (Finset.univ : Finset (α × β)).sum (fun z => if F z = G z then 0 else Dist.mass (distProduct JL JR) z) := rfl
    _ ≤ (Finset.univ : Finset (α × β)).sum (fun z => (if PL z.1 = QL z.1 then 0 else 1) * Dist.mass JL z.1 * Dist.mass JR z.2 + (if PR z.2 = QR z.2 then 0 else 1) * Dist.mass JL z.1 * Dist.mass JR z.2) := by
        apply Finset.sum_le_sum
        intro z _
        exact hpoint z
    _ = (Finset.univ : Finset (α × β)).sum (fun z => (if PL z.1 = QL z.1 then 0 else 1) * Dist.mass JL z.1 * Dist.mass JR z.2) + (Finset.univ : Finset (α × β)).sum (fun z => (if PR z.2 = QR z.2 then 0 else 1) * Dist.mass JL z.1 * Dist.mass JR z.2) := by
        rw [← Finset.sum_add_distrib]
    _ = (∑ a : α, (if PL a = QL a then 0 else 1) * Dist.mass JL a) * (∑ b : β, Dist.mass JR b) + (∑ a : α, Dist.mass JL a) * (∑ b : β, (if PR b = QR b then 0 else 1) * Dist.mass JR b) := by
        rw [hL, hR]
    _ = mismatchMass JL PL QL + mismatchMass JR PR QR := by
        unfold mismatchMass
        rw [Dist.sum_mass, Dist.sum_mass]
        rw [mul_one, one_mul]
        have h1 : (Finset.univ : Finset α).sum (fun a => (if PL a = QL a then 0 else 1) * Dist.mass JL a) =
            Finset.univ.sum (fun a => (if PL a = QL a then 0 else Dist.mass JL a)) := by
          refine Finset.sum_congr rfl ?_
          intro a _
          by_cases h : PL a = QL a
          · simp [h]
          · simp [h]
        have h2 : (Finset.univ : Finset β).sum (fun b => (if PR b = QR b then 0 else 1) * Dist.mass JR b) =
            Finset.univ.sum (fun b => (if PR b = QR b then 0 else Dist.mass JR b)) := by
          refine Finset.sum_congr rfl ?_
          intro b _
          by_cases h : PR b = QR b
          · simp [h]
          · simp [h]
        rw [h1, h2]

/-- **Two-pile prefix TV union bound**: the total variation between two joint
prefix laws (the same global prefix maps under the same independent product
source) is at most the sum of the marginal prefix mismatch masses. The joint
mismatch mass factors as the sum of the marginal mismatch masses
(`mismatchMass_product_le`); each marginal mismatch mass itself bounds its
marginal law TV (`tv_maps_le_mismatch`), so the joint TV is bounded by a
sum of two explicit per-pile quantities — the union-bound coupling behind the
two-pile random-size cut. -/
theorem tv_maps_le_marginal_mismatch_sum
    {α β X Y : Type*} [Fintype α] [Fintype β] [Fintype X] [Fintype Y]
    [DecidableEq α] [DecidableEq β] [DecidableEq X] [DecidableEq Y]
    [Nonempty α] [Nonempty β]
    (JL : Dist α) (JR : Dist β)
    (PL QL : α → X) (PR QR : β → Y)
    (F G : α × β → X × Y)
    (h : ∀ z : α × β, PL z.1 = QL z.1 → PR z.2 = QR z.2 → F z = G z) :
    Dist.tv ((distProduct JL JR).map F) ((distProduct JL JR).map G) ≤
      mismatchMass JL PL QL + mismatchMass JR PR QR := by
  have h1 := Dist.tv_maps_le_mismatch (distProduct JL JR) F G
  have h2 := mismatchMass_product_le JL JR PL QL PR QR F G h
  exact le_trans h1 h2

/-! ### §4.4 — the two-pile prefix union bound -/

/-- The product source for the two-pile prefix coupling: the independent product of the
two per-pile joint biased-label/uniform-priority laws (`jointBiasedSource`),
internalizing the `Nonempty` instances. -/
noncomputable def twoPilePrefixSource {aL aR : Nat} (pL : Fin aL → Rat) (pR : Fin aR → Rat)
    (ha : 0 < aL) (hb : 0 < aR)
    (m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    Dist (((Fin m → Fin aL) × Equiv.Perm (Fin m)) × ((Fin n → Fin aR) × Equiv.Perm (Fin n))) :=
  haveI : Nonempty (Fin m → Fin aL) := ⟨fun _ => ⟨0, ha⟩⟩
  haveI : Nonempty (Fin n → Fin aR) := ⟨fun _ => ⟨0, hb⟩⟩
  distProduct
    (jointBiasedSource (p := pL) ha hm hpL_nonneg hpL_total)
    (jointBiasedSource (p := pR) hb hn hpR_nonneg hpR_total)

/-- **Two-pile prefix TV union bound (§4.4)**: for the independent product source
of the two per-pile joint biased-label/uniform-priority laws, the TV between the
joint plain-prefix law and the joint tie-broken-prefix law is at most the sum of
the per-pile prefix bounds — each `pileSize * pmax / 4` — where `pmax` is the
per-pile maximum label probability. The two global maps agree whenever the two
marginal coordinate maps agree, so the §2.1 union bound applies directly. This
is the per-pile analytic form behind the two-pile random-size cut
(`m/(4·2^r) + n/(4·2^s)` for fair uniform labels). -/
theorem twoPile_prefixTV_le_union {aL aR : Nat} (pL : Fin aL → Rat) (pR : Fin aR → Rat)
    (ha : 0 < aL) (hb : 0 < aR)
    (m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (pmaxL pmaxR : Rat) (hpmaxL : ∀ j, pL j ≤ pmaxL) (hpmaxR : ∀ j, pR j ≤ pmaxR)
    (kL kR : Nat) (hkL : kL ≤ m) (hkR : kR ≤ n) :
    Dist.tv
      ((twoPilePrefixSource pL pR ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (fun z => (tieRankSelected m aL hm kL z.1.1 z.1.2,
                   tieRankSelected n aR hn kR z.2.1 z.2.2)))
      ((twoPilePrefixSource pL pR ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (fun z => (selectedPrefix m aL hm kL z.1.1,
                   selectedPrefix n aR hn kR z.2.1))) ≤
      (m : Rat) * pmaxL / 4 + (n : Rat) * pmaxR / 4 := by
  haveI : Nonempty (Fin m → Fin aL) := ⟨fun _ => ⟨0, ha⟩⟩
  haveI : Nonempty (Fin n → Fin aR) := ⟨fun _ => ⟨0, hb⟩⟩
  have hcond : ∀ z : ((Fin m → Fin aL) × Equiv.Perm (Fin m)) × ((Fin n → Fin aR) × Equiv.Perm (Fin n)),
      (tieRankSelected m aL hm kL z.1.1 z.1.2 : Finset (Fin m)) = (selectedPrefix m aL hm kL z.1.1 : Finset (Fin m)) →
      (tieRankSelected n aR hn kR z.2.1 z.2.2 : Finset (Fin n)) = (selectedPrefix n aR hn kR z.2.1 : Finset (Fin n)) →
      (tieRankSelected m aL hm kL z.1.1 z.1.2, tieRankSelected n aR hn kR z.2.1 z.2.2) =
      (selectedPrefix m aL hm kL z.1.1, selectedPrefix n aR hn kR z.2.1) := by
    intro z hL hR
    exact Prod.ext hL hR
  have h1 := tv_maps_le_marginal_mismatch_sum
    (jointBiasedSource (p := pL) ha hm hpL_nonneg hpL_total)
    (jointBiasedSource (p := pR) hb hn hpR_nonneg hpR_total)
    (fun z => tieRankSelected m aL hm kL z.1 z.2)
    (fun z => selectedPrefix m aL hm kL z.1)
    (fun z => tieRankSelected n aR hn kR z.1 z.2)
    (fun z => selectedPrefix n aR hn kR z.1)
    (fun z => (tieRankSelected m aL hm kL z.1.1 z.1.2, tieRankSelected n aR hn kR z.2.1 z.2.2))
    (fun z => (selectedPrefix m aL hm kL z.1.1, selectedPrefix n aR hn kR z.2.1))
    hcond
  have hBudgetL := mismatchMass_le_budget pL ha hm hpL_nonneg hpL_total pmaxL hpmaxL kL hkL
  have hBudgetR := mismatchMass_le_budget pR hb hn hpR_nonneg hpR_total pmaxR hpmaxR kR hkR
  exact le_trans h1 (add_le_add hBudgetL hBudgetR)

/-- The fair uniform-label product source for the two-pile prefix coupling: the independent
product of the two per-pile joint biased-label/uniform-priority laws with uniform label
probabilities (`1/a` on each of the `a` symbols). -/
noncomputable def twoPileFairPrefixSource (aL aR : Nat) (ha : 0 < aL) (hb : 0 < aR)
    (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    Dist (((Fin m → Fin aL) × Equiv.Perm (Fin m)) × ((Fin n → Fin aR) × Equiv.Perm (Fin n))) :=
  have hpL_nonneg : ∀ i : Fin aL, 0 ≤ (1 / (aL : Rat) : Rat) := fun _ => by positivity
  have hpL_total : ∑ i : Fin aL, (1 / (aL : Rat) : Rat) = 1 := by
    simp [Finset.sum_const, Fintype.card_fin]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha))
  have hpR_nonneg : ∀ i : Fin aR, 0 ≤ (1 / (aR : Rat) : Rat) := fun _ => by positivity
  have hpR_total : ∑ i : Fin aR, (1 / (aR : Rat) : Rat) = 1 := by
    simp [Finset.sum_const, Fintype.card_fin]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb))
  twoPilePrefixSource (fun _ : Fin aL => 1 / (aL : Rat)) (fun _ : Fin aR => 1 / (aR : Rat))
    ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total

/-- **Two-pile cut-selection union bound (§4.4)**: the joint plain-vs-tie-broken
selection law for the two-pile cut — the LEFT pile's **suffix** block `[m − k, m)`
(the left selection under the stable order) and the RIGHT pile's **prefix** block
`[0, k)` (the right selection) — has total variation bounded by the sum of the
per-pile budgets, `m·pmaxL/4 + n·pmaxR/4`.  The left-pile suffix is routed through
the prefix law via the complement reduction (`selectedSuffix` = `univ \ (m − k)-prefix`),
which is exact by complement injectivity, then the joint bound goes through the
marginal-mismatch-sum union bound on the shared product source.  This is the
per-`k` selection-level form of the two-pile metric coupling (the §4.4 metric
coupling couples this bound through the actual deck map and the `twoPileSwap` cut). -/
theorem twoPile_cutPairTV_le_union {aL aR : Nat} (pL : Fin aL → Rat) (pR : Fin aR → Rat)
    (ha : 0 < aL) (hb : 0 < aR)
    (m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (pmaxL pmaxR : Rat) (hpmaxL : ∀ j, pL j ≤ pmaxL) (hpmaxR : ∀ j, pR j ≤ pmaxR)
    (kL kR : Nat) (hkL : kL ≤ m) (hkR : kR ≤ n) :
    Dist.tv
      ((twoPilePrefixSource pL pR ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (fun z => (tieRankSuffix m aL hm kL z.1.1 z.1.2,
                   tieRankSelected n aR hn kR z.2.1 z.2.2)))
      ((twoPilePrefixSource pL pR ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (fun z => (selectedSuffix m aL hm kL z.1.1,
                   selectedPrefix n aR hn kR z.2.1)))
    ≤ (m : Rat) * pmaxL / 4 + (n : Rat) * pmaxR / 4 := by
  haveI : Nonempty (Fin m → Fin aL) := ⟨fun _ => ⟨0, ha⟩⟩
  haveI : Nonempty (Fin n → Fin aR) := ⟨fun _ => ⟨0, hb⟩⟩
  have hcond : ∀ z : ((Fin m → Fin aL) × Equiv.Perm (Fin m)) × ((Fin n → Fin aR) × Equiv.Perm (Fin n)),
      (tieRankSuffix m aL hm kL z.1.1 z.1.2 : Finset (Fin m)) = (selectedSuffix m aL hm kL z.1.1 : Finset (Fin m)) →
      (tieRankSelected n aR hn kR z.2.1 z.2.2 : Finset (Fin n)) = (selectedPrefix n aR hn kR z.2.1 : Finset (Fin n)) →
      (tieRankSuffix m aL hm kL z.1.1 z.1.2, tieRankSelected n aR hn kR z.2.1 z.2.2) =
      (selectedSuffix m aL hm kL z.1.1, selectedPrefix n aR hn kR z.2.1) := by
    intro z hL hR
    exact Prod.ext hL hR
  have h1 := tv_maps_le_marginal_mismatch_sum
    (jointBiasedSource (p := pL) ha hm hpL_nonneg hpL_total)
    (jointBiasedSource (p := pR) hb hn hpR_nonneg hpR_total)
    (fun z => tieRankSuffix m aL hm kL z.1 z.2)
    (fun z => selectedSuffix m aL hm kL z.1)
    (fun z => tieRankSelected n aR hn kR z.1 z.2)
    (fun z => selectedPrefix n aR hn kR z.1)
    (fun z => (tieRankSuffix m aL hm kL z.1.1 z.1.2, tieRankSelected n aR hn kR z.2.1 z.2.2))
    (fun z => (selectedSuffix m aL hm kL z.1.1, selectedPrefix n aR hn kR z.2.1))
    hcond
  have hLeft : mismatchMass (jointBiasedSource (p := pL) ha hm hpL_nonneg hpL_total)
      (fun z => tieRankSuffix m aL hm kL z.1 z.2) (fun z => selectedSuffix m aL hm kL z.1)
      ≤ (m : Rat) * pmaxL / 4 := by
    have hcompl : ∀ (A B : Finset (Fin m)), (Finset.univ : Finset (Fin m)) \ A = (Finset.univ : Finset (Fin m)) \ B → A = B := by
      intro A B h
      ext x
      have heq := congrArg (fun C => x ∈ C) h
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at heq
      constructor
      · intro ha'
        have hne : ¬(x ∉ A) := fun hnp => hnp ha'
        rw [heq] at hne
        exact not_not.mp hne
      · intro hb'
        have hne : ¬(x ∉ B) := fun hnp => hnp hb'
        rw [← heq] at hne
        exact not_not.mp hne
    have hpt : ∀ z : ((Fin m → Fin aL) × Equiv.Perm (Fin m)),
        (if tieRankSuffix m aL hm kL z.1 z.2 = selectedSuffix m aL hm kL z.1 then (0 : Rat) else Dist.mass (jointBiasedSource (p := pL) ha hm hpL_nonneg hpL_total) z)
          = (if tieRankSelected m aL hm (m - kL) z.1 z.2 = selectedPrefix m aL hm (m - kL) z.1 then (0 : Rat) else Dist.mass (jointBiasedSource (p := pL) ha hm hpL_nonneg hpL_total) z) := by
      intro z
      have hL1 : tieRankSuffix m aL hm kL z.1 z.2 = (Finset.univ : Finset (Fin m)) \ tieRankSelected m aL hm (m - kL) z.1 z.2 :=
        tieRankSuffix_eq_univ_sdiff_tieRankSelected m aL hm kL hkL z.1 z.2
      have hL2 : selectedSuffix m aL hm kL z.1 = (Finset.univ : Finset (Fin m)) \ selectedPrefix m aL hm (m - kL) z.1 :=
        selectedSuffix_eq_univ_sdiff_prefix m aL hm kL hkL z.1
      have hiff : (tieRankSuffix m aL hm kL z.1 z.2 = selectedSuffix m aL hm kL z.1) ↔
          (tieRankSelected m aL hm (m - kL) z.1 z.2 = selectedPrefix m aL hm (m - kL) z.1) := by
        rw [hL1, hL2]
        constructor
        · intro h
          exact hcompl _ _ h
        · intro h
          rw [h]
      by_cases h : tieRankSelected m aL hm (m - kL) z.1 z.2 = selectedPrefix m aL hm (m - kL) z.1
      · have hsuf : tieRankSuffix m aL hm kL z.1 z.2 = selectedSuffix m aL hm kL z.1 := hiff.mpr h
        simp only [hsuf, h, ite_true]
      · have hne : tieRankSuffix m aL hm kL z.1 z.2 ≠ selectedSuffix m aL hm kL z.1 := by
          intro hsuffix
          exact h (hiff.mp hsuffix)
        rw [ite_eq_right hne, ite_eq_right h]
    unfold mismatchMass
    rw [Finset.sum_congr rfl (fun z _ => hpt z)]
    exact mismatchMass_le_budget pL ha hm hpL_nonneg hpL_total pmaxL hpmaxL (m - kL) (by omega)
  have hRight : mismatchMass (jointBiasedSource (p := pR) hb hn hpR_nonneg hpR_total)
      (fun z => tieRankSelected n aR hn kR z.1 z.2) (fun z => selectedPrefix n aR hn kR z.1)
      ≤ (n : Rat) * pmaxR / 4 :=
    mismatchMass_le_budget pR hb hn hpR_nonneg hpR_total pmaxR hpmaxR kR hkR
  exact le_trans h1 (add_le_add hLeft hRight)

/-- **Fair uniform-label corollary (§4.4)**: with uniform label probabilities over an
`a`-symbol alphabet (`a = 2^r`), the bound specializes to `(m + n) / (4·a)`. -/
theorem twoPile_prefixTV_le_union_fair (aL aR : Nat) (ha : 0 < aL) (hb : 0 < aR)
    (m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (kL kR : Nat) (hkL : kL ≤ m) (hkR : kR ≤ n) :
    Dist.tv
      ((twoPileFairPrefixSource aL aR ha hb m n hm hn).map
        (fun z => (tieRankSelected m aL hm kL z.1.1 z.1.2,
                   tieRankSelected n aR hn kR z.2.1 z.2.2)))
      ((twoPileFairPrefixSource aL aR ha hb m n hm hn).map
        (fun z => (selectedPrefix m aL hm kL z.1.1,
                   selectedPrefix n aR hn kR z.2.1))) ≤
      (m : Rat) / (4 * (aL : Rat)) + (n : Rat) / (4 * (aR : Rat)) := by
  have hpL_nonneg : ∀ i : Fin aL, 0 ≤ (1 / (aL : Rat) : Rat) := fun _ => by positivity
  have hpL_total : ∑ i : Fin aL, (1 / (aL : Rat) : Rat) = 1 := by
    simp [Finset.sum_const, Fintype.card_fin]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha))
  have hpR_nonneg : ∀ i : Fin aR, 0 ≤ (1 / (aR : Rat) : Rat) := fun _ => by positivity
  have hpR_total : ∑ i : Fin aR, (1 / (aR : Rat) : Rat) = 1 := by
    simp [Finset.sum_const, Fintype.card_fin]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb))
  have hp_pmaxL : ∀ j : Fin aL, (1 / (aL : Rat) : Rat) ≤ 1 / (aL : Rat) := fun _ => le_refl _
  have hp_pmaxR : ∀ j : Fin aR, (1 / (aR : Rat) : Rat) ≤ 1 / (aR : Rat) := fun _ => le_refl _
  have h := twoPile_prefixTV_le_union
    (fun _ : Fin aL => 1 / (aL : Rat)) (fun _ : Fin aR => 1 / (aR : Rat))
    ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total
    (1 / (aL : Rat)) (1 / (aR : Rat)) hp_pmaxL hp_pmaxR kL kR hkL hkR
  have h2 : (m : Rat) * (1 / (aL : Rat)) / 4 + (n : Rat) * (1 / (aR : Rat)) / 4 =
      (m : Rat) / (4 * (aL : Rat)) + (n : Rat) / (4 * (aR : Rat)) := by ring
  rwa [h2] at h

/-- **Random-size cut (§4.4)**: the `wK`-averaged fair prefix union bound.
For the two-pile random-size cut law `wK` over the valid cut sizes `k`, the total
variation between the tie-broken-prefix mixture and the plain-prefix mixture is at most
`m/(4·aL) + n/(4·aR)` — the per-`k` fair bound averaged with `wK`.  Because the per-`k`
bound is independent of `k`, the average collapses to the same bound.  This is the
parallel of `twoPile_prefixTV_le_union_fair` at the level of the k-sampled prefix law,
and is the per-`k`-uniform form used by the wK-mixture argument of the §4.4 metric coupling. -/
theorem twoPile_prefixTV_le_union_wK (aL aR : Nat) (ha : 0 < aL) (hb : 0 < aR)
    (N m : Nat) (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m) :
    Dist.tv
      (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPileFairPrefixSource aL aR ha hb m (N - m) hnm hnr).map
          (fun z => (tieRankSelected m aL hnm kk.val z.1.1 z.1.2,
                     tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2))))
      (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPileFairPrefixSource aL aR ha hb m (N - m) hnm hnr).map
          (fun z => (selectedPrefix m aL hnm kk.val z.1.1,
                     selectedPrefix (N - m) aR hnr kk.val z.2.1))))
      ≤ (m : Rat) / (4 * (aL : Rat)) + ((N - m : Nat) : Rat) / (4 * (aR : Rat)) := by
  have h1 := Dist.pairedMixtureTV (twoPileWK N m hm)
    (fun kk => (twoPileFairPrefixSource aL aR ha hb m (N - m) hnm hnr).map
      (fun z => (tieRankSelected m aL hnm kk.val z.1.1 z.1.2,
                 tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2)))
    (fun kk => (twoPileFairPrefixSource aL aR ha hb m (N - m) hnm hnr).map
      (fun z => (selectedPrefix m aL hnm kk.val z.1.1,
                 selectedPrefix (N - m) aR hnr kk.val z.2.1)))
  have hbound : ∀ kk : TwoPileK N m,
      Dist.tv ((twoPileFairPrefixSource aL aR ha hb m (N - m) hnm hnr).map
        (fun z => (tieRankSelected m aL hnm kk.val z.1.1 z.1.2,
                   tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2)))
        ((twoPileFairPrefixSource aL aR ha hb m (N - m) hnm hnr).map
          (fun z => (selectedPrefix m aL hnm kk.val z.1.1,
                     selectedPrefix (N - m) aR hnr kk.val z.2.1)))
        ≤ (m : Rat) / (4 * (aL : Rat)) + ((N - m : Nat) : Rat) / (4 * (aR : Rat)) := by
    intro kk
    have hkKm : kk.val ≤ m := by
      have h := kk.isLt
      have hmin := min_le_left m (N - m)
      omega
    have hkK : kk.val ≤ N - m := by
      have h := kk.isLt
      have hmin := min_le_right m (N - m)
      omega
    exact twoPile_prefixTV_le_union_fair aL aR ha hb m (N - m) hnm hnr kk.val kk.val hkKm hkK
  calc Dist.tv (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPileFairPrefixSource aL aR ha hb m (N - m) hnm hnr).map
          (fun z => (tieRankSelected m aL hnm kk.val z.1.1 z.1.2,
                     tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2))))
        (FiniteKernel.apply (twoPileWK N m hm)
          (fun kk => (twoPileFairPrefixSource aL aR ha hb m (N - m) hnm hnr).map
            (fun z => (selectedPrefix m aL hnm kk.val z.1.1,
                       selectedPrefix (N - m) aR hnr kk.val z.2.1))))
      ≤ ∑ kk : TwoPileK N m, Dist.mass (twoPileWK N m hm) kk *
        Dist.tv ((twoPileFairPrefixSource aL aR ha hb m (N - m) hnm hnr).map
          (fun z => (tieRankSelected m aL hnm kk.val z.1.1 z.1.2,
                     tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2)))
        ((twoPileFairPrefixSource aL aR ha hb m (N - m) hnm hnr).map
          (fun z => (selectedPrefix m aL hnm kk.val z.1.1,
                     selectedPrefix (N - m) aR hnr kk.val z.2.1))) := h1
    _ ≤ ∑ kk : TwoPileK N m, Dist.mass (twoPileWK N m hm) kk *
        ((m : Rat) / (4 * (aL : Rat)) + ((N - m : Nat) : Rat) / (4 * (aR : Rat))) := by
        refine Finset.sum_le_sum ?_
        intro kk _
        exact mul_le_mul_of_nonneg_left (hbound kk) (Dist.mass_nonneg _ _)
    _ = (m : Rat) / (4 * (aL : Rat)) + ((N - m : Nat) : Rat) / (4 * (aR : Rat)) := by
        rw [← Finset.sum_mul]
        rw [Dist.sum_mass, one_mul]

/-- **Random-size cut (§4.4), general biased form**: the `wK`-averaged prefix union
bound for general per-pile label laws — for `k ~ wK`, the wK-averaged joint
plain-vs-tie-broken prefix TV is at most `m·pmaxL/4 + n·pmaxR/4`, the per-`k` biased
bound which is k-independent, so the average collapses to the same bound.  This is the
general-labels sibling of `twoPile_prefixTV_le_union_wK`; the deck-level
two-pile composition (§4.4 metric coupling) consumes exactly this form. -/
theorem twoPile_prefixTV_le_union_wK_biased {aL aR : Nat} (pL : Fin aL → Rat) (pR : Fin aR → Rat)
    (ha : 0 < aL) (hb : 0 < aR)
    (N m : Nat) (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (pmaxL pmaxR : Rat) (hpmaxL : ∀ j, pL j ≤ pmaxL) (hpmaxR : ∀ j, pR j ≤ pmaxR) :
    Dist.tv
      (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
          (fun z => (tieRankSelected m aL hnm kk.val z.1.1 z.1.2,
                     tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2))))
      (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
          (fun z => (selectedPrefix m aL hnm kk.val z.1.1,
                     selectedPrefix (N - m) aR hnr kk.val z.2.1))))
      ≤ (m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4 := by
  have h1 := Dist.pairedMixtureTV (twoPileWK N m hm)
    (fun kk => (twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
      (fun z => (tieRankSelected m aL hnm kk.val z.1.1 z.1.2,
                 tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2)))
    (fun kk => (twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
      (fun z => (selectedPrefix m aL hnm kk.val z.1.1,
                 selectedPrefix (N - m) aR hnr kk.val z.2.1)))
  have hbound : ∀ kk : TwoPileK N m,
      Dist.tv ((twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (fun z => (tieRankSelected m aL hnm kk.val z.1.1 z.1.2,
                   tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2)))
        ((twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
          (fun z => (selectedPrefix m aL hnm kk.val z.1.1,
                     selectedPrefix (N - m) aR hnr kk.val z.2.1)))
        ≤ (m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4 := by
    intro kk
    have hkKm : kk.val ≤ m := by
      have h := kk.isLt
      have hmin := min_le_left m (N - m)
      omega
    have hkK : kk.val ≤ N - m := by
      have h := kk.isLt
      have hmin := min_le_right m (N - m)
      omega
    exact twoPile_prefixTV_le_union pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total
      pmaxL pmaxR hpmaxL hpmaxR kk.val kk.val hkKm hkK
  calc Dist.tv (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
          (fun z => (tieRankSelected m aL hnm kk.val z.1.1 z.1.2,
                     tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2))))
        (FiniteKernel.apply (twoPileWK N m hm)
          (fun kk => (twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
            (fun z => (selectedPrefix m aL hnm kk.val z.1.1,
                       selectedPrefix (N - m) aR hnr kk.val z.2.1))))
      ≤ ∑ kk : TwoPileK N m, Dist.mass (twoPileWK N m hm) kk *
        Dist.tv ((twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
          (fun z => (tieRankSelected m aL hnm kk.val z.1.1 z.1.2,
                     tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2)))
        ((twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
          (fun z => (selectedPrefix m aL hnm kk.val z.1.1,
                     selectedPrefix (N - m) aR hnr kk.val z.2.1))) := h1
    _ ≤ ∑ kk : TwoPileK N m, Dist.mass (twoPileWK N m hm) kk *
        ((m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4) := by
        refine Finset.sum_le_sum ?_
        intro kk _
        exact mul_le_mul_of_nonneg_left (hbound kk) (Dist.mass_nonneg _ _)
    _ = (m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4 := by
        rw [← Finset.sum_mul]
        rw [Dist.sum_mass, one_mul]

/-- **Random-size cut (§4.4), general biased form**: the `wK`-averaged two-pile
cut-selection union bound — the per-`k` left-suffix / right-prefix bound is
k-independent, so the average collapses.  The deck-level §4.4 metric coupling
composes this bound with the card-level split theorems through `twoPileSwap`. -/
theorem twoPile_cutPairTV_le_union_wK_biased {aL aR : Nat} (pL : Fin aL → Rat) (pR : Fin aR → Rat)
    (ha : 0 < aL) (hb : 0 < aR)
    (N m : Nat) (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (pmaxL pmaxR : Rat) (hpmaxL : ∀ j, pL j ≤ pmaxL) (hpmaxR : ∀ j, pR j ≤ pmaxR) :
    Dist.tv
      (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
          (fun z => (tieRankSuffix m aL hnm kk.val z.1.1 z.1.2,
                     tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2))))
      (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
          (fun z => (selectedSuffix m aL hnm kk.val z.1.1,
                     selectedPrefix (N - m) aR hnr kk.val z.2.1))))
      ≤ (m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4 := by
  have h1 := Dist.pairedMixtureTV (twoPileWK N m hm)
    (fun kk => (twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
      (fun z => (tieRankSuffix m aL hnm kk.val z.1.1 z.1.2,
                 tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2)))
    (fun kk => (twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
      (fun z => (selectedSuffix m aL hnm kk.val z.1.1,
                 selectedPrefix (N - m) aR hnr kk.val z.2.1)))
  have hbound : ∀ kk : TwoPileK N m,
      Dist.tv ((twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (fun z => (tieRankSuffix m aL hnm kk.val z.1.1 z.1.2,
                   tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2)))
        ((twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
          (fun z => (selectedSuffix m aL hnm kk.val z.1.1,
                     selectedPrefix (N - m) aR hnr kk.val z.2.1)))
        ≤ (m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4 := by
    intro kk
    have hkKm : kk.val ≤ m := by
      have h := kk.isLt
      have hmin := min_le_left m (N - m)
      omega
    have hkK : kk.val ≤ N - m := by
      have h := kk.isLt
      have hmin := min_le_right m (N - m)
      omega
    exact twoPile_cutPairTV_le_union pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total
      pmaxL pmaxR hpmaxL hpmaxR kk.val kk.val hkKm hkK
  calc Dist.tv (FiniteKernel.apply (twoPileWK N m hm)
        (fun kk => (twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
          (fun z => (tieRankSuffix m aL hnm kk.val z.1.1 z.1.2,
                     tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2))))
        (FiniteKernel.apply (twoPileWK N m hm)
          (fun kk => (twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
            (fun z => (selectedSuffix m aL hnm kk.val z.1.1,
                       selectedPrefix (N - m) aR hnr kk.val z.2.1))))
      ≤ ∑ kk : TwoPileK N m, Dist.mass (twoPileWK N m hm) kk *
        Dist.tv ((twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
          (fun z => (tieRankSuffix m aL hnm kk.val z.1.1 z.1.2,
                     tieRankSelected (N - m) aR hnr kk.val z.2.1 z.2.2)))
        ((twoPilePrefixSource pL pR ha hb m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
          (fun z => (selectedSuffix m aL hnm kk.val z.1.1,
                     selectedPrefix (N - m) aR hnr kk.val z.2.1))) := h1
    _ ≤ ∑ kk : TwoPileK N m, Dist.mass (twoPileWK N m hm) kk *
        ((m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4) := by
        refine Finset.sum_le_sum ?_
        intro kk _
        exact mul_le_mul_of_nonneg_left (hbound kk) (Dist.mass_nonneg _ _)
    _ = (m : Rat) * pmaxL / 4 + ((N - m : Nat) : Rat) * pmaxR / 4 := by
        rw [← Finset.sum_mul]
        rw [Dist.sum_mass, one_mul]

/-- **Zero at the endpoints (§4.4)**: when each pile's cut is at one of its endpoints
(`kL = 0` or `kL = m`; `kR = 0` or `kR = n`), the tie-broken and plain prefixes agree
pointwise, so the joint TV vanishes. At `k = 0` this is the `k = 0` cut; at
`kL = m` and `kR = n` it is the full-cut case. -/
theorem twoPile_prefixTV_eq_zero_at_endpoints {aL aR : Nat} (pL : Fin aL → Rat) (pR : Fin aR → Rat)
    (ha : 0 < aL) (hb : 0 < aR)
    (m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (kL kR : Nat) (hkL : kL = 0 ∨ kL = m) (hkR : kR = 0 ∨ kR = n) :
    Dist.tv
      ((twoPilePrefixSource pL pR ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (fun z => (tieRankSelected m aL hm kL z.1.1 z.1.2,
                   tieRankSelected n aR hn kR z.2.1 z.2.2)))
      ((twoPilePrefixSource pL pR ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (fun z => (selectedPrefix m aL hm kL z.1.1,
                   selectedPrefix n aR hn kR z.2.1))) = 0 := by
  have hcoupling := Dist.tv_maps_le_mismatch
    (twoPilePrefixSource pL pR ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total)
    (fun z => (tieRankSelected m aL hm kL z.1.1 z.1.2, tieRankSelected n aR hn kR z.2.1 z.2.2))
    (fun z => (selectedPrefix m aL hm kL z.1.1, selectedPrefix n aR hn kR z.2.1))
  have hzero : (Finset.univ : Finset (((Fin m → Fin aL) × Equiv.Perm (Fin m)) × ((Fin n → Fin aR) × Equiv.Perm (Fin n)))).sum
      (fun w => if (tieRankSelected m aL hm kL w.1.1 w.1.2, tieRankSelected n aR hn kR w.2.1 w.2.2) =
                 (selectedPrefix m aL hm kL w.1.1, selectedPrefix n aR hn kR w.2.1)
                then (0 : Rat)
                else (twoPilePrefixSource pL pR ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total).mass w) = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    have hagreeL : tieRankSelected m aL hm kL z.1.1 z.1.2 = selectedPrefix m aL hm kL z.1.1 := by
      rcases hkL with h0 | h1
      · rw [h0]
        have hempty : boundaryBlock z.1.1 0 = ∅ := boundaryBlock_empty_zero z.1.1
        exact (prefixes_agree_of_empty_boundary m aL hm 0 z.1.1 hempty z.1.2).symm
      · rw [h1]
        have hempty : boundaryBlock z.1.1 m = ∅ := boundaryBlock_empty_at_n z.1.1
        exact (prefixes_agree_of_empty_boundary m aL hm m z.1.1 hempty z.1.2).symm
    have hagreeR : tieRankSelected n aR hn kR z.2.1 z.2.2 = selectedPrefix n aR hn kR z.2.1 := by
      rcases hkR with h0 | h1
      · rw [h0]
        have hempty : boundaryBlock z.2.1 0 = ∅ := boundaryBlock_empty_zero z.2.1
        exact (prefixes_agree_of_empty_boundary n aR hn 0 z.2.1 hempty z.2.2).symm
      · rw [h1]
        have hempty : boundaryBlock z.2.1 n = ∅ := boundaryBlock_empty_at_n z.2.1
        exact (prefixes_agree_of_empty_boundary n aR hn n z.2.1 hempty z.2.2).symm
    have hagree : (tieRankSelected m aL hm kL z.1.1 z.1.2, tieRankSelected n aR hn kR z.2.1 z.2.2) =
                 (selectedPrefix m aL hm kL z.1.1, selectedPrefix n aR hn kR z.2.1) := Prod.ext hagreeL hagreeR
    rw [ite_eq_left hagree]
  have hle : Dist.tv
      ((twoPilePrefixSource pL pR ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (fun z => (tieRankSelected m aL hm kL z.1.1 z.1.2,
                   tieRankSelected n aR hn kR z.2.1 z.2.2)))
      ((twoPilePrefixSource pL pR ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (fun z => (selectedPrefix m aL hm kL z.1.1,
                   selectedPrefix n aR hn kR z.2.1))) ≤ 0 := by
    have h1 := hcoupling
    rw [hzero] at h1
    exact h1
  exact le_antisymm hle (Dist.tv_nonneg _ _)

/-- **Zero at the k = 0 endpoint (§4.4)**: with the cut at `k = 0`, both piles select the
empty prefix (the tie-broken and plain prefixes agree pointwise), so the joint TV vanishes. -/
theorem twoPile_prefixTV_eq_zero_at_zero {aL aR : Nat} (pL : Fin aL → Rat) (pR : Fin aR → Rat)
    (ha : 0 < aL) (hb : 0 < aR)
    (m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    Dist.tv
      ((twoPilePrefixSource pL pR ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (fun z => (tieRankSelected m aL hm 0 z.1.1 z.1.2,
                   tieRankSelected n aR hn 0 z.2.1 z.2.2)))
      ((twoPilePrefixSource pL pR ha hb m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total).map
        (fun z => (selectedPrefix m aL hm 0 z.1.1,
                   selectedPrefix n aR hn 0 z.2.1))) = 0 :=
  twoPile_prefixTV_eq_zero_at_endpoints pL pR ha hb m n hm hn hpL_nonneg hpL_total
    hpR_nonneg hpR_total 0 0 (Or.inl rfl) (Or.inl rfl)

/-- **Union-bound for two prefix discrepancies over a product source**, generalized
    to an arbitrary target type: the two global maps agree whenever the two marginal
    coordinate maps agree, so the joint mismatch mass is at most the sum of the
    marginal mismatch masses.  Mirror of `mismatchMass_product_le` with `Z` replacing
    `X × Y` (marginal target types unchanged). -/
theorem mismatchMass_product_le_gen {α β X Y Z : Type*} [Fintype α] [Fintype β]
    [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    [Nonempty α] [Nonempty β]
    (JL : Dist α) (JR : Dist β)
    (PL QL : α → X) (PR QR : β → Y)
    (F G : α × β → Z)
    (h : ∀ z : α × β, PL z.1 = QL z.1 → PR z.2 = QR z.2 → F z = G z) :
    mismatchMass (distProduct JL JR) F G ≤
      mismatchMass JL PL QL + mismatchMass JR PR QR := by

  have huniv : (Finset.univ : Finset (α × β)) =
      (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β) := by
    ext z
    simp [Finset.mem_univ]
  have hpoint : ∀ z : α × β,
      (if F z = G z then 0 else Dist.mass (distProduct JL JR) z) ≤
        (if PL z.1 = QL z.1 then (0 : Rat) else 1) * Dist.mass JL z.1 * Dist.mass JR z.2 +
        (if PR z.2 = QR z.2 then (0 : Rat) else 1) * Dist.mass JL z.1 * Dist.mass JR z.2 := by
    intro z
    obtain ⟨a, b⟩ := z
    rw [distProduct_mass]
    by_cases hfg : F ⟨a, b⟩ = G ⟨a, b⟩
    · rw [ite_eq_left hfg]
      have hA : (0 : Rat) ≤ (if PL a = QL a then (0 : Rat) else 1) * Dist.mass JL a * Dist.mass JR b := by
        by_cases h : PL a = QL a
        · simp [h]
        · simp [h]
          exact mul_nonneg (Dist.mass_nonneg JL a) (Dist.mass_nonneg JR b)
      have hB : (0 : Rat) ≤ (if PR b = QR b then (0 : Rat) else 1) * Dist.mass JL a * Dist.mass JR b := by
        by_cases h : PR b = QR b
        · simp [h]
        · simp [h]
          exact mul_nonneg (Dist.mass_nonneg JL a) (Dist.mass_nonneg JR b)
      linarith
    · have hnot : PL a ≠ QL a ∨ PR b ≠ QR b := by
        rw [← not_and_or]
        intro hcon
        exact hfg (h ⟨a, b⟩ hcon.1 hcon.2)
      rw [ite_eq_right hfg]
      rcases hnot with h1 | h1
      · have hA : (if PL a = QL a then (0 : Rat) else 1) = 1 := by
          by_cases h : PL a = QL a
          · exact absurd h h1
          · simp [h]
        rw [hA, one_mul]
        have hB : (0 : Rat) ≤ (if PR b = QR b then (0 : Rat) else 1) * Dist.mass JL a * Dist.mass JR b := by
          by_cases h : PR b = QR b
          · simp [h]
          · simp [h]
            exact mul_nonneg (Dist.mass_nonneg JL a) (Dist.mass_nonneg JR b)
        linarith
      · have hB : (if PR b = QR b then (0 : Rat) else 1) = 1 := by
          by_cases h : PR b = QR b
          · exact absurd h h1
          · simp [h]
        rw [hB, one_mul]
        have hA : (0 : Rat) ≤ (if PL a = QL a then (0 : Rat) else 1) * Dist.mass JL a * Dist.mass JR b := by
          by_cases h : PL a = QL a
          · simp [h]
          · simp [h]
            exact mul_nonneg (Dist.mass_nonneg JL a) (Dist.mass_nonneg JR b)
        linarith
  have hL : (Finset.univ : Finset (α × β)).sum
      (fun z => (if PL z.1 = QL z.1 then 0 else 1) * Dist.mass JL z.1 * Dist.mass JR z.2) =
      (Finset.univ : Finset α).sum (fun a => (if PL a = QL a then 0 else 1) * Dist.mass JL a) *
        (Finset.univ : Finset β).sum (fun b => Dist.mass JR b) := by
    rw [huniv, Finset.sum_product]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro a _
    show (Finset.univ : Finset β).sum (fun y => (if PL a = QL a then 0 else 1) * Dist.mass JL a * Dist.mass JR y) =
      (if PL a = QL a then 0 else 1) * Dist.mass JL a * (Finset.univ : Finset β).sum (fun b => Dist.mass JR b)
    rw [← Finset.mul_sum]
  have hR : (Finset.univ : Finset (α × β)).sum
      (fun z => (if PR z.2 = QR z.2 then 0 else 1) * Dist.mass JL z.1 * Dist.mass JR z.2) =
      (Finset.univ : Finset α).sum (fun a => Dist.mass JL a) *
        (Finset.univ : Finset β).sum (fun b => (if PR b = QR b then 0 else 1) * Dist.mass JR b) := by
    rw [huniv, Finset.sum_product]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro a _
    show (Finset.univ : Finset β).sum (fun y => (if PR y = QR y then 0 else 1) * Dist.mass JL a * Dist.mass JR y) =
      Dist.mass JL a * (Finset.univ : Finset β).sum (fun b => (if PR b = QR b then 0 else 1) * Dist.mass JR b)
    rw [show (fun y => (if PR y = QR y then 0 else 1) * Dist.mass JL a * Dist.mass JR y) =
        (fun y => Dist.mass JL a * ((if PR y = QR y then 0 else 1) * Dist.mass JR y)) from
        funext fun y => by ring]
    rw [← Finset.mul_sum]
  calc mismatchMass (distProduct JL JR) F G
      = (Finset.univ : Finset (α × β)).sum (fun z => if F z = G z then 0 else Dist.mass (distProduct JL JR) z) := rfl
    _ ≤ (Finset.univ : Finset (α × β)).sum (fun z => (if PL z.1 = QL z.1 then 0 else 1) * Dist.mass JL z.1 * Dist.mass JR z.2 + (if PR z.2 = QR z.2 then 0 else 1) * Dist.mass JL z.1 * Dist.mass JR z.2) := by
        apply Finset.sum_le_sum
        intro z _
        exact hpoint z
    _ = (Finset.univ : Finset (α × β)).sum (fun z => (if PL z.1 = QL z.1 then 0 else 1) * Dist.mass JL z.1 * Dist.mass JR z.2) + (Finset.univ : Finset (α × β)).sum (fun z => (if PR z.2 = QR z.2 then 0 else 1) * Dist.mass JL z.1 * Dist.mass JR z.2) := by
        rw [← Finset.sum_add_distrib]
    _ = (∑ a : α, (if PL a = QL a then 0 else 1) * Dist.mass JL a) * (∑ b : β, Dist.mass JR b) + (∑ a : α, Dist.mass JL a) * (∑ b : β, (if PR b = QR b then 0 else 1) * Dist.mass JR b) := by
        rw [hL, hR]
    _ = mismatchMass JL PL QL + mismatchMass JR PR QR := by
        unfold mismatchMass
        rw [Dist.sum_mass, Dist.sum_mass]
        rw [mul_one, one_mul]
        have h1 : (Finset.univ : Finset α).sum (fun a => (if PL a = QL a then 0 else 1) * Dist.mass JL a) =
            Finset.univ.sum (fun a => (if PL a = QL a then 0 else Dist.mass JL a)) := by
          refine Finset.sum_congr rfl ?_
          intro a _
          by_cases h : PL a = QL a
          · simp [h]
          · simp [h]
        have h2 : (Finset.univ : Finset β).sum (fun b => (if PR b = QR b then 0 else 1) * Dist.mass JR b) =
            Finset.univ.sum (fun b => (if PR b = QR b then 0 else Dist.mass JR b)) := by
          refine Finset.sum_congr rfl ?_
          intro b _
          by_cases h : PR b = QR b
          · simp [h]
          · simp [h]
        rw [h1, h2]


/-- **Two-pile prefix TV union bound** (arbitrary target): the joint prefix law's
    TV is bounded by the sum of the marginal prefix mismatch masses.  Mirror of
    `tv_maps_le_marginal_mismatch_sum` with `Z` replacing `X × Y`. -/
theorem tv_maps_le_marginal_mismatch_sum_gen
    {α β X Y Z : Type*} [Fintype α] [Fintype β] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    [Nonempty α] [Nonempty β]
    (JL : Dist α) (JR : Dist β)
    (PL QL : α → X) (PR QR : β → Y)
    (F G : α × β → Z)
    (h : ∀ z : α × β, PL z.1 = QL z.1 → PR z.2 = QR z.2 → F z = G z) :
    Dist.tv ((distProduct JL JR).map F) ((distProduct JL JR).map G) ≤
      mismatchMass JL PL QL + mismatchMass JR PR QR := by
  have h1 := Dist.tv_maps_le_mismatch (distProduct JL JR) F G
  have h2 := mismatchMass_product_le_gen JL JR PL QL PR QR F G h
  exact le_trans h1 h2

end Shufflemath.FiniteDeck
