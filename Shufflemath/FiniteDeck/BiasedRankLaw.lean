module

public import Shufflemath.GSRPermutationLaw
public import Shufflemath.Finite

@[expose] public section

namespace Shufflemath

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

end Shufflemath
