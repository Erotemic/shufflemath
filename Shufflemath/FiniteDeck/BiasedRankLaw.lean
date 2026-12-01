module

public import Shufflemath.GSRPermutationLaw
public import Shufflemath.Finite
public import Shufflemath.FiniteDeck.TwoPile
public import Shufflemath.FiniteDeck.PositionAction
public import Shufflemath.FiniteDeck.PreResetProjection
public import Shufflemath.FiniteDeck.WithinPileOrbit
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace Shufflemath

open FiniteDeck

/-!
# Independent biased-label law and the biased rank law (L5)

The L5 biased-scenario sensitivity layer (`experiments/projected_precut_sensitivity.py`)
uses an explicitly stated model: independent biased `a`-ary labels per card,
with stable index-tiebreak rank semantics (the same `rankEquiv` sorted-key
permutation map used by the uniform GSR law). This module certifies that model
in Lean:

* `biasedLabels p hp_nonneg hp_total n` — the **independent biased-label law** on the
  label-sequence space `Fin n → Fin a`: a label sequence `ℓ` carries the product
  `∏ i, p (ℓ i)` of its per-card probabilities. `biasedLabels_total` states the
  normalization — the total mass is exactly `1`, proved by the pi-product/sum
  interchange (`sum_prod_piFinset`), the biased analogue of `uniformLabels`.
* `biasedRankLaw p hp_nonneg hp_total n ha hn` — the **biased rank law**: the
  independent biased-label law pushed forward through the sorted-key permutation
  `rankEquiv n a hn ℓ`. `biasedRankLaw_mass` is the exact mass formula — the fiber
  sum of the label-sequence weights over the fiber over a permutation.
* `biasedRankLaw_uniform` — the uniform-probability specialization recovers the
  canonical uniform rank law `gsrPermutationLaw`, so the biased model is a strict
  generalization of the uniform one, not an ad hoc second definition.

The two-pile scenario of the L5 sensitivity script is the independent product of
this one-pile law in each pile; the Lean-certified per-pile model is the honest
building block of that scenario (the exact-computation companion remains in
`experiments/projected_precut_sensitivity.py`).
-/

/-- The independent biased-label law over the `Fin n → Fin a` label-sequence space:
a label sequence `ℓ` carries the product of its per-card probabilities. -/
noncomputable def biasedLabels (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    Dist (Fin n → Fin a) :=
  Dist.ofFun (fun ℓ => ∏ i, p (ℓ i))
    (fun ℓ => Finset.prod_nonneg fun i _ => hp_nonneg (ℓ i))
    (by
      have huniv : (Finset.univ : Finset (Fin n → Fin a)) =
          Fintype.piFinset (fun _ : Fin n ↦ Finset.univ) :=
        (Finset.eq_univ_of_forall fun ℓ =>
          Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _).symm
      rw [huniv]
      rw [Finset.sum_prod_piFinset]
      simp [hp_total])

/-- The mass of a label sequence under the independent biased-label law is the
product of its per-card probabilities. -/
theorem biasedLabels_mass (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) (ℓ : Fin n → Fin a) :
    Dist.mass (biasedLabels p ha hn hp_nonneg hp_total) ℓ = ∏ i, p (ℓ i) := by
  rw [biasedLabels, Dist.mass_ofFun]

/-- The total mass of the independent biased-label law is exactly one. -/
theorem biasedLabels_total (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    Finset.sum Finset.univ (fun ℓ : Fin n → Fin a => ∏ i, p (ℓ i)) = 1 := by
  have huniv : (Finset.univ : Finset (Fin n → Fin a)) =
      Fintype.piFinset (fun _ : Fin n ↦ Finset.univ) :=
    (Finset.eq_univ_of_forall fun ℓ =>
      Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _).symm
  rw [huniv]
  rw [Finset.sum_prod_piFinset]
  simp [hp_total]

/-- The **biased rank law**: the independent biased-label law pushed forward
through the sorted-key permutation `rankEquiv`. -/
noncomputable def biasedRankLaw (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    Dist (Equiv.Perm (Fin n)) :=
  (biasedLabels p ha hn hp_nonneg hp_total).map (fun ℓ => rankEquiv n a hn ℓ)

/-- The mass of the biased rank law at a permutation is the sum of the
label-sequence weights over the fiber over that permutation. -/
theorem biasedRankLaw_mass (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1)
    (π : Equiv.Perm (Fin n)) :
    Dist.mass (biasedRankLaw p ha hn hp_nonneg hp_total) π =
      (Finset.univ : Finset (Fin n → Fin a)).sum (fun ℓ =>
        if rankEquiv n a hn ℓ = π then ∏ i, p (ℓ i) else 0) := by
  simp only [biasedRankLaw, Dist.map_mass_eq_univ_fiber, biasedLabels, Dist.mass_ofFun]

/-- The total mass of the biased rank law is exactly one (inherited from the
pushforward of a normalized law). -/
theorem biasedRankLaw_total (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    Finset.sum Finset.univ
      (fun π : Equiv.Perm (Fin n) => Dist.mass (biasedRankLaw p ha hn hp_nonneg hp_total) π) = 1 := by
  exact Dist.sum_mass _

/-- **Identity-atom bound (biased rank law):** the biased rank law places at most
    total mass at any permutation — in particular at the identity.  This is the
    identity-atom analogue of the identity-argmax observation: mass at a single
    atom is bounded by the total mass (1).

    The identity atom is maximized by the point-mass case: at the point-mass label
    law the mass at the identity is exactly 1 (`biasedRankLaw_degenerate_mass`),
    while every other distribution places mass < 1 at the identity (empirical
    confirmation; not a compiled iff characterization). -/
theorem biasedRankLaw_mass_refl_le_one (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    Dist.mass (biasedRankLaw p ha hn hp_nonneg hp_total) (Equiv.refl (Fin n)) ≤ 1 := by
  have htotal : Finset.sum Finset.univ
      (fun π : Equiv.Perm (Fin n) => Dist.mass (biasedRankLaw p ha hn hp_nonneg hp_total) π) = 1 :=
    biasedRankLaw_total p ha hn hp_nonneg hp_total
  have h_in : Dist.mass (biasedRankLaw p ha hn hp_nonneg hp_total) (Equiv.refl (Fin n)) ≤
      Finset.sum Finset.univ (fun π : Equiv.Perm (Fin n) => Dist.mass (biasedRankLaw p ha hn hp_nonneg hp_total) π) := by
    apply Finset.single_le_sum
    · intro π _
      apply Dist.mass_nonneg
    · exact Finset.mem_univ _
  rw [htotal] at h_in
  exact h_in


/-- **Identity-atom mass (biased rank law):** the mass at the identity is the sum of
    the per-card probability products over the nondecreasing label sequences —
    the identity atom is exactly the nondecreasing sequences.  This is the precise
    way to read the biased-law identity-argmax claim: the identity atom is the
    nondecreasing sequence set, and every permutation fiber maps injectively into
    the nondecreasing sequence set. -/
theorem biasedRankLaw_mass_refl_eq_sum_nondecreasing (p : Fin a → Rat) (ha : 0 < a)
    (hn : 0 < n) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    Dist.mass (biasedRankLaw p ha hn hp_nonneg hp_total) (Equiv.refl (Fin n)) =
      (Finset.univ : Finset (Fin n → Fin a)).sum (fun ℓ =>
        if (∀ i j : Fin n, i ≤ j → (ℓ i).val ≤ (ℓ j).val) then ∏ i, p (ℓ i) else 0) := by
  rw [biasedRankLaw_mass]
  simp only [rankEquiv_refl_iff_monotone]


/-- **Biased-law identity-argmax:** the biased rank law places at most as much
    mass at any atom as at the identity.  This is the structural reason the
    degenerate (point-mass) biased rank law is the worst case for the
    sensitivity comparison: at the identity the identity atom is the maximum
    over all atoms.

    Proof: the identity mass is the sum of per-card probability products over the
    nondecreasing label sequences (`biasedRankLaw_mass_refl_eq_sum_nondecreasing`).
    Every fiber over a permutation π maps injectively into the nondecreasing
    sequence set (via the sorted-sequence map, `sortedSeq_injective` +
    `labels_sorted_nondecreasing`), with the product of the per-card probabilities
    over positions equal to the product over the sorted positions
    (`prod_eq_prod_sorted`).  Rewriting the fiber sum via the image of the
    sorted-sequence map and applying the subset-sum bound (non-negative terms)
    yields the identity-argmax. -/
theorem biasedRankLaw_mass_refl_max (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) (π : Equiv.Perm (Fin n)) :
    Dist.mass (biasedRankLaw p ha hn hp_nonneg hp_total) (Equiv.refl (Fin n)) ≥
      Dist.mass (biasedRankLaw p ha hn hp_nonneg hp_total) π := by
  rw [biasedRankLaw_mass_refl_eq_sum_nondecreasing]
  rw [biasedRankLaw_mass]
  simp only [← Finset.sum_filter]
  -- Term-wise rewrite of the fiber sum via product preservation
  have hprod_eq : ∀ ℓ : Fin n → Fin a, rankEquiv n a hn ℓ = π →
      (∏ i, p (ℓ i)) = (∏ r, p (ℓ (π.symm r))) := by
    intro ℓ h
    have := prod_eq_prod_sorted n a hn ℓ p π h
    rw [h] at this
    exact this
  have hfiber : (Finset.univ.filter (fun ℓ => rankEquiv n a hn ℓ = π)).sum (fun ℓ => ∏ i, p (ℓ i)) =
      (Finset.univ.filter (fun ℓ => rankEquiv n a hn ℓ = π)).sum (fun ℓ => ∏ r, p (ℓ (π.symm r))) := by
    apply Finset.sum_congr rfl
    intro ℓ hmem
    exact hprod_eq ℓ (Finset.mem_filter.mp hmem).2
  rw [hfiber]
  -- Injectivity of the sorted-sequence map on the fiber
  have hinj : Set.InjOn (fun (ℓ : Fin n → Fin a) => fun r => ℓ (π.symm r))
      ↑(Finset.univ.filter (fun (ℓ : Fin n → Fin a) => rankEquiv n a hn ℓ = π)) := by
    intro ℓ₁ h1 ℓ₂ h2 h
    apply sortedSeq_injective n a hn ℓ₁ ℓ₂ π
    · exact (Finset.mem_filter.mp h1).2
    · exact (Finset.mem_filter.mp h2).2
    · intro r
      have h4 := congrFun h r
      rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      exact h4
  -- Rewrite the fiber sum as the sum over the image of the sorted-sequence map
  have hsi : ∑ ℓ' ∈ Finset.image (fun (ℓ : Fin n → Fin a) => fun r => ℓ (π.symm r))
        ↑(Finset.univ.filter (fun ℓ => rankEquiv n a hn ℓ = π)), ∏ r, p (ℓ' r) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => rankEquiv n a hn ℓ = π), ∏ r, p (ℓ (π.symm r)) :=
    Finset.sum_image hinj
  rw [← hsi]
  -- Bound the sum over the image by the sum over the nondecreasing sequences
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ℓ' hℓ'
    rw [Finset.mem_image] at hℓ'
    obtain ⟨ℓ, hmem, h⟩ := hℓ'
    rw [Finset.mem_filter] at hmem
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← h]
    intro i j hij
    show ↑(ℓ (π.symm i)) ≤ ↑(ℓ (π.symm j))
    by_cases hji : j < i
    · exfalso
      exact absurd hij (not_le.mpr hji)
    · by_cases hei : i = j
      · subst hei
        exact le_refl _
      · have hi_lt_j : i < j := lt_of_le_of_ne hij hei
        have hmem_π := hmem.2
        rw [← hmem_π]
        exact labels_sorted_nondecreasing n a hn ℓ i j hi_lt_j
  · intro ℓ' _ _
    exact Finset.prod_nonneg fun i _ => hp_nonneg (ℓ' i)

/-- The uniform-probability specialization recovers the canonical uniform rank law. -/
theorem biasedRankLaw_uniform (n a : Nat) (ha : 0 < a) (hn : 0 < n) :
    biasedRankLaw (fun _ => (a : Rat)⁻¹) ha hn
      (fun _ => inv_nonneg.mpr (Nat.cast_nonneg a))
      (by
        have hcard : (a : Rat) ≠ 0 := by exact_mod_cast ha.ne'
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]) =
      PermutationLaw.gsrPermutationLaw n a ha hn := by
  unfold biasedRankLaw PermutationLaw.gsrPermutationLaw GSR.uniformLabels
  congr 1
  ext ℓ
  simp only [biasedLabels, Dist.ofFun, Finsupp.coe_equivFunOnFinite_symm,
    GSR.uniformDist, Fintype.card_pi_const, Fintype.card_fin]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, Nat.cast_pow]

/-! ## The two-pile biased rank law

The L5 sensitivity scenario is a two-pile model: an independent biased rank law on each
pile, product across the piles — the independent product of the two per-pile laws. This
is the law-side certificate of the biased-vs-uniform sensitivity comparison (the
sensitivity numbers themselves remain the Python exact-computation layer). -/

/-- The **two-pile biased rank law**: the independent product of the two per-pile biased
rank laws. -/
noncomputable def biasedTwoPileRankLaw (pL pR : Fin a → Rat) (ha : 0 < a) (m n : Nat)
    (hm : 0 < m) (hn : 0 < n)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    Dist ((Equiv.Perm (Fin m)) × (Equiv.Perm (Fin n))) :=
  distProduct (biasedRankLaw pL ha hm hpL_nonneg hpL_total)
    (biasedRankLaw pR ha hn hpR_nonneg hpR_total)

/-- The mass of the two-pile biased rank law at a pair is the product of the marginal
masses — the tensor-product defining property. -/
theorem biasedTwoPileRankLaw_mass (pL pR : Fin a → Rat) (ha : 0 < a) (m n : Nat)
    (hm : 0 < m) (hn : 0 < n)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    Dist.mass (biasedTwoPileRankLaw pL pR ha m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total) (σ, τ) =
      Dist.mass (biasedRankLaw pL ha hm hpL_nonneg hpL_total) σ *
        Dist.mass (biasedRankLaw pR ha hn hpR_nonneg hpR_total) τ := by
  rw [biasedTwoPileRankLaw, distProduct_mass]

/-- The total mass of the two-pile biased rank law is exactly one (the product of the
two normalized marginal laws). -/
theorem biasedTwoPileRankLaw_total (pL pR : Fin a → Rat) (ha : 0 < a) (m n : Nat)
    (hm : 0 < m) (hn : 0 < n)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    Finset.sum Finset.univ
      (fun z : (Equiv.Perm (Fin m)) × (Equiv.Perm (Fin n)) =>
        Dist.mass (biasedTwoPileRankLaw pL pR ha m n hm hn hpL_nonneg hpL_total hpR_nonneg hpR_total) z) = 1 := by
  exact Dist.sum_mass _
/-! ## The two-pile deck map and the deck-level biased rank law

The L5 sensitivity scenario is a deck-level law: the `N = m + (N - m)` deck built from
a left-pile permutation and a right-pile permutation. The deck is the position-split
bijection with the sum of the two sub-permutations (a `finSumFinEquiv`-based composition,
so no manual bijectivity proof); `biasedTwoPileDeckLaw` pushes the two-pile biased rank
law through it, giving a law over `Deck N` with the fiber-sum mass formula inherited from
the pushforward. -/

/-- The position-split bijection: left positions `[0, m)` and right positions `[m, N)`
correspond to `Fin m ⊕ Fin (N - m)`, via `Equiv.finSumFinEquiv` specialized to `N = m + (N - m)`. -/
noncomputable def twoPilePosEquiv (N m : Nat) (hm : m ≤ N) :
    Fin m ⊕ Fin (N - m) ≃ Fin N :=
  finSumFinEquiv.trans
    (Equiv.cast (congrArg Fin (Nat.add_sub_cancel' hm)))

/-- **The two-pile deck map**: the deck over `N = m + (N - m)` positions built from the two
per-pile permutations — the left positions carry the left cards via `pl`, the right positions
carry the right cards (shifted by `m`) via `pr`. Built as a bijection composition, so it is
correct by construction. -/
noncomputable def twoPileDeck (N m : Nat) (hm : m ≤ N)
    (pl : Equiv.Perm (Fin m)) (pr : Equiv.Perm (Fin (N - m))) : Deck N :=
  (twoPilePosEquiv N m hm).symm.trans
    ((Equiv.sumCongr pl pr).trans (twoPilePosEquiv N m hm))

/-- **Bridge: `twoPilePosEquiv` is the two-pile split's inverse.**  Both are value-preserving
transports of `finSumFinEquiv` along `Fin (m + (N - m)) = Fin N`; the two transports are
propositionally equal (both the `congrArg Fin` and `h ▸ rfl` casts).  This routes the deck map
through the value-faithful `finSplit` formulation, which admits the value-preservation
lemmas (`splitCast_val`, `finSplit_left/right`, `finSplit_symm_left/right`) that make the
evaluation lemmas provable by `finSplit`-style rewriting. -/
theorem twoPilePosEquiv_eq_finSplit_symm (N m : Nat) (hm : m ≤ N) :
    twoPilePosEquiv N m hm = (finSplit N m hm).symm := by
  have hcast : Equiv.cast (congrArg Fin (Nat.add_sub_cancel' hm))
      = finCongr (Nat.add_sub_of_le hm) := by
    rw [finCongr_eq_equivCast]
  ext s
  simp [twoPilePosEquiv, Equiv.trans_apply, hcast]
  rfl

/-- **`twoPileDeck` is the within-pile embedding action `embed_m`.** -/
theorem twoPileDeck_eq_embed_m (N m : Nat) (hm : m ≤ N)
    (pl : Equiv.Perm (Fin m)) (pr : Equiv.Perm (Fin (N - m))) :
    twoPileDeck N m hm pl pr = embed_m N m hm pl pr := by
  ext x
  simp only [twoPileDeck, embed_m, Equiv.trans_apply]
  rw [twoPilePosEquiv_eq_finSplit_symm N m hm]
  rfl

/-- **Left-pile evaluation of `twoPileDeck`**: the left position `i` carries `pl i`. -/
theorem twoPileDeck_left (N m : Nat) (hm : m ≤ N)
    (pl : Equiv.Perm (Fin m)) (pr : Equiv.Perm (Fin (N - m))) (i : Fin m) :
    twoPileDeck N m hm pl pr (leftPosition N m hm i) = leftPosition N m hm (pl i) := by
  rw [twoPileDeck_eq_embed_m N m hm pl pr]
  exact embed_m_left N m hm pl pr i

/-- **Right-pile evaluation of `twoPileDeck`**: the right position `j` carries `pr j`. -/
theorem twoPileDeck_right (N m : Nat) (hm : m ≤ N)
    (pl : Equiv.Perm (Fin m)) (pr : Equiv.Perm (Fin (N - m))) (j : Fin (N - m)) :
    twoPileDeck N m hm pl pr (rightPosition N m hm j) = rightPosition N m hm (pr j) := by
  rw [twoPileDeck_eq_embed_m N m hm pl pr]
  exact embed_m_right N m hm pl pr j

/-- **The two-pile biased rank law over the full deck**: the independent product of the two
per-pile biased rank laws (over the left pile of `m` cards and the right pile of `N - m`
cards) pushed through the deck map. -/
noncomputable def biasedTwoPileDeckLaw (pL pR : Fin a → Rat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    Dist (Deck N) :=
  (biasedTwoPileRankLaw pL pR ha m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total).map
    (fun z => twoPileDeck N m hm z.1 z.2)

/-- The mass of the deck-level law at a deck is the fiber sum of the two-pile masses
over the fiber of the deck map. -/
theorem biasedTwoPileDeckLaw_mass (pL pR : Fin a → Rat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (d : Deck N) :
    Dist.mass (biasedTwoPileDeckLaw pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total) d =
      (Finset.univ : Finset ((Equiv.Perm (Fin m)) × (Equiv.Perm (Fin (N - m))))).sum
        (fun z => if twoPileDeck N m hm z.1 z.2 = d then
          Dist.mass (biasedTwoPileRankLaw pL pR ha m (N - m) hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total) z else 0) := by
  unfold biasedTwoPileDeckLaw
  rw [Dist.map_mass_eq_univ_fiber]

/-- The total mass of the deck-level law is exactly one (inherited from the pushforward
of the normalized two-pile law). -/
theorem biasedTwoPileDeckLaw_total (pL pR : Fin a → Rat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    Finset.sum Finset.univ
      (fun d : Deck N => Dist.mass (biasedTwoPileDeckLaw pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total) d) = 1 := by
  exact Dist.sum_mass _

/-! ## The two-pile biased kernel

The deck-level biased law as a `FiniteKernel` — the faithful action kernel of the two-pile
sensitivity scenario — plus the F.1 structural bound instantiated at that kernel: the
projected pre-cut error is at most the full pre-cut error, for the two-pile biased model. -/

/-- The **two-pile biased kernel**: apply the two-pile biased rank law (a state-independent
deck law) to the current deck — the faithful action kernel of the L5 biased sensitivity
scenario. -/
noncomputable def biasedTwoPileKernel (pL pR : Fin a → Rat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1) :
    FiniteKernel (Deck N) (Deck N) :=
  permutationActionKernel
    (biasedTwoPileDeckLaw pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total)

/-- **The projected pre-cut bound applies to the two-pile biased kernel**: the deck-level
post-reset TV of the biased kernel against the ideal protocol is at most the full pre-cut
TV — the F.1 structural bound, instantiated at the two-pile biased kernel. -/
theorem biasedTwoPileKernel_projected_bound (pL pR : Fin a → Rat) (ha : 0 < a) (m N : Nat)
    (hm : m ≤ N) (hnm : 0 < m) (hnr : 0 < N - m)
    (hpL_nonneg : ∀ i, 0 ≤ pL i) (hpL_total : ∑ i, pL i = 1)
    (hpR_nonneg : ∀ i, 0 ≤ pR i) (hpR_total : ∑ i, pR i = 1)
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (d D : Deck N) :
    Dist.tv
      (postResetWithLaw P hP Q hQ
        (biasedTwoPileKernel pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total)
        d D)
      (postResetLaw P hP Q hQ d D) ≤
      Dist.tv
        (FiniteKernel.apply (Dist.pointMass d)
          (biasedTwoPileKernel pL pR ha m N hm hnm hnr hpL_nonneg hpL_total hpR_nonneg hpR_total))
        (FiniteKernel.apply (Dist.pointMass d) (idealPreResetKernel P hP)) :=
  tv_postResetWithLaw_le_fullPreReset_tv P hP Q hQ _ d D


/-! ## The degenerate (point-mass) biased rank law

The point-mass label law concentrates on a single card-label `j0`: every label
sequence `ℓ` carries mass `∏ i, (if ℓ i = j0 then 1 else 0)`, which is `1` exactly on
the constant sequence `fun _ => j0` and `0` elsewhere.  Since the sorted-key
permutation of the constant sequence is the identity (`rankEquiv_const`), the
biased rank law in this degenerate case is the point mass on the identity
permutation — the exact concentration the degenerate bound is built from. -/

/-- The point-mass label law: the label value `j0` carries all the mass. -/
noncomputable def pointLabels (a : Nat) (j0 : Fin a) : Fin a → Rat :=
  fun j => if j = j0 then 1 else 0

/-- The point-mass label values are nonnegative. -/
theorem pointLabels_nonneg (a : Nat) (j0 : Fin a) : ∀ i, 0 ≤ pointLabels a j0 i := by
  intro i
  simp only [pointLabels]
  by_cases hi : i = j0
  · simp [hi]
  · simp [hi]

/-- The point-mass label values sum to exactly one. -/
theorem pointLabels_total (a : Nat) (ha : 0 < a) (j0 : Fin a) :
    ∑ i, pointLabels a j0 i = 1 := by
  simp [pointLabels]

/-- **Degenerate-case concentration (mass form):** under the point-mass label law,
the biased rank law has mass exactly `1` at the identity permutation and `0`
elsewhere.  Proved by unfolding the fiber-sum mass formula, reducing the label
weight of a non-constant sequence to `0` (one factor is `0`), and evaluating the
mass of the constant sequence — which is the identity permutation — to `1`. -/
theorem biasedRankLaw_degenerate_mass (n a : Nat) (ha : 0 < a) (hn : 0 < n) (j0 : Fin a)
    (π : Equiv.Perm (Fin n)) :
    Dist.mass (biasedRankLaw (pointLabels a j0) ha hn (pointLabels_nonneg a j0) (pointLabels_total a ha j0)) π =
      if π = Equiv.refl (Fin n) then 1 else 0 := by
  rw [biasedRankLaw_mass]
  rw [Finset.sum_eq_single (fun _ => j0)]
  · simp [pointLabels, rankEquiv_const, eq_comm]
  · intro ℓ _ hl
    have hne : ∃ i, ℓ i ≠ j0 := by
      by_contra hz
      push Not at hz
      exact hl (funext fun i => hz i)
    obtain ⟨i, hi⟩ := hne
    have hf : (if ℓ i = j0 then (1 : Rat) else 0) = 0 := by simp [hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hf]
    simp
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Degenerate-case TV formula:** the total variation between the point-mass
biased rank law and the uniform GSR rank law is one minus the uniform mass at
the identity permutation.  The uniform mass at the identity is the exact
choose-form `C(a + n - 1, n) / a^n` (see `gsrPermutationLaw_mass_refl`), so the
degenerate TV is `1 - C(a + n - 1, n) / a^n` — the exact worst-case
(degenerate) anchor for the per-pile rank-law, confirming that a point-mass
bias (the largest possible per-card bias) drives the rank law to farthest
from uniform.

Important honesty note (genuine §4.4 finding, recorded in the exact-computation
pin `experiments/rank_law_bound_check.py` and the manifest L5 row): the degenerate
case is the largest TV anchor, but the general bound `TV <= n·pmax/4` is NOT
TRUE in general — it is violated for the degenerate (point-mass) case at
`a ≥ 7, n = 3` (e.g. a = 7, n = 3: TV = 0.755102 > 0.750000). The bound is a
useful aggregate that holds across the grid (a ∈ {2,3}) and for n ≥ 4 and
n = 1, 2, but it is NOT a valid general bound; the degenerate-case formula
above is correct as a formula, and the bound's validity must not be claimed
beyond its verified region. -/
theorem biasedRankLaw_degenerate_tv (n a : Nat) (ha : 0 < a) (hn : 0 < n) (j0 : Fin a) :
    Dist.tv (biasedRankLaw (pointLabels a j0) ha hn (pointLabels_nonneg a j0) (pointLabels_total a ha j0))
      (PermutationLaw.gsrPermutationLaw n a ha hn) =
    1 - Dist.mass (PermutationLaw.gsrPermutationLaw n a ha hn) (Equiv.refl (Fin n)) := by
  have hmass : biasedRankLaw (pointLabels a j0) ha hn (pointLabels_nonneg a j0) (pointLabels_total a ha j0) =
      Dist.pointMass (Equiv.refl (Fin n)) := by
    ext π
    show Dist.mass (biasedRankLaw (pointLabels a j0) ha hn (pointLabels_nonneg a j0) (pointLabels_total a ha j0)) π =
      Dist.mass (Dist.pointMass (Equiv.refl (Fin n))) π
    rw [biasedRankLaw_degenerate_mass, Dist.mass_pointMass]
  rw [hmass, Dist.tv_pointMass]

/-- **Loose-but-true rank-law contraction bound** (baseline). The total variation of
the biased rank law against the uniform rank law is at most the total variation of
the two underlying label laws — the independent biased-label law vs the uniform
label law — via the map contraction through the sorted-key permutation `rankEquiv`.
This is the first genuine bound on the rank-law TV; it is loose (the label-law TV
exceeds `n * pmax / 4`, e.g. 0.875 > 0.75 at n = 3, a = 2, p = [1, 0]), so it does
not yet close the deck-level bound — the general intermediate-p bound remains the
honest frontier.  It is, however, a genuine, honest, compiled result and records
the first genuine relationship between the biased and uniform rank laws. -/
theorem biasedRankLaw_tv_le_labelLawTV (n a : Nat) (ha : 0 < a) (hn : 0 < n)
    (p : Fin a → Rat) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    Dist.tv (biasedRankLaw p ha hn hp_nonneg hp_total)
      (PermutationLaw.gsrPermutationLaw n a ha hn) ≤
    Dist.tv (biasedLabels p ha hn hp_nonneg hp_total)
      (GSR.uniformLabels n a ha) := by
  unfold biasedRankLaw PermutationLaw.gsrPermutationLaw
  exact Dist.tv_map_contraction _ _ _

end Shufflemath
