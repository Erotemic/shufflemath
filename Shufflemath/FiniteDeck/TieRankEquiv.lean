module

public import Shufflemath.FiniteDeck.Gate6TieRank
public import Shufflemath.FiniteDeck.PrefixExpectation
public import Shufflemath.FiniteDeck.Optimizer
public import Shufflemath.FiniteDeck.BinaryStableSort
public import Shufflemath.Gate6K1Bridges

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# The mass-preserving change of variables for tie ranks (§2.1)

The capstone guide (`docs/planning/proof-strategies/
2026-11-30-capstone-after-431c46b.md` §2.1) describes a change of variables on the
joint biased source that makes uniform tie ranks for **all** IID alphabet probabilities
`p`:

* Write `J = jointBiasedSource (p := p) ha hn hp_nonneg hp_total` — the joint law of an
  independent biased label word `(ℓ, σ)`. Its mass is `∏ i, p (ℓ i) · (card Perm)⁻¹`.
* Let `eta = fun j => ell (σ.symm j)` and `R(eta) = rankEquiv n a hn eta`. The map

    T(ell, sigma) = (eta, sigma.trans (R eta))

  is an equivalence of the *same* pair type (`(Fin n → Fin a) × Equiv.Perm (Fin n)`),
  with explicit inverse

    T⁻¹(eta, r) = (fun i => eta ((r.trans (R eta).symm) i), r.trans (R eta).symm).

  The second component of `T(ell, sigma)` is exactly `tieRank n a hn ell sigma`,
  so `T` is the change of variables that normalizes tie ranks: reindexing the label
  word by `σ.symm`, applying the plain sorted-key rank, and conjugating back by `σ`.
* `T` preserves the mass of `J` (`∏ i, p (ell (σ.symm i)) = ∏ i, p (ell i)`), so
  `J.map T = J`. Mapping `Prod.snd` through this identity and then through the
  second-marginal lemma gives `J.map (tieRank) = uniformDist` for **every** `p` —
  including point-mass `p`, where the fair-only `tieRankLaw_uniform` (custom local
  `Fintype`) does not apply.
* The first marginal is in turn the biased label law, and pushing the plain rank
  map forward and inverting gives the actual biased pullback
  `(biasedRankLaw p …).map (fun r => r.symm)` — the general form, with the fair
  specialization recovered as the uniform `pullLaw`.

Standard axioms only. This module deliberately uses only the existing
`jointBiasedSource` (`PrefixExpectation.lean`) and `tieRank`
(`Gate6TieRank.lean`); no new distribution API is introduced.
-/

/-- The forward map of the tie-reindex equivalence: reindex the label word by
    `σ.symm`, then conjugate the plain stable-sort rank by `σ`. -/
noncomputable def tieReindexToFun (n a : Nat) (hn : 0 < n)
    (z : (Fin n → Fin a) × Equiv.Perm (Fin n)) : (Fin n → Fin a) × Equiv.Perm (Fin n) :=
  (fun j => z.1 (z.2.symm j), z.2.trans (rankEquiv n a hn (fun j => z.1 (z.2.symm j))))

/-- The inverse map of the tie-reindex equivalence: conjugate `r` back through
    `R (z.1)` and read the label at the inverse-conjugated index. -/
noncomputable def tieReindexInvFun (n a : Nat) (hn : 0 < n)
    (z : (Fin n → Fin a) × Equiv.Perm (Fin n)) : (Fin n → Fin a) × Equiv.Perm (Fin n) :=
  (fun i => z.1 ((z.2.trans (rankEquiv n a hn z.1).symm) i),
   z.2.trans (rankEquiv n a hn z.1).symm)

/-- The inverse map applied to the forward map is the identity. -/
theorem tieReindexInvFun_apply_toFun (n a : Nat) (hn : 0 < n)
    (z : (Fin n → Fin a) × Equiv.Perm (Fin n)) :
    tieReindexInvFun n a hn (tieReindexToFun n a hn z) = z := by
  obtain ⟨ell, σ⟩ := z
  simp only [tieReindexToFun, tieReindexInvFun]
  have hs : (σ.trans (rankEquiv n a hn (fun j => ell (σ.symm j)))).trans (rankEquiv n a hn (fun j => ell (σ.symm j))).symm = σ := by
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl]
  rw [hs]
  apply Prod.ext
  · funext i
    exact congrArg ell (Equiv.symm_apply_apply σ i)
  · rfl

/-- The forward map applied to the inverse map is the identity. -/
theorem tieReindexToFun_apply_invFun (n a : Nat) (hn : 0 < n)
    (z : (Fin n → Fin a) × Equiv.Perm (Fin n)) :
    tieReindexToFun n a hn (tieReindexInvFun n a hn z) = z := by
  obtain ⟨eta, r⟩ := z
  simp only [tieReindexToFun, tieReindexInvFun]
  have hq : (r.trans (rankEquiv n a hn eta).symm).symm = (rankEquiv n a hn eta).trans r.symm := by
    rw [Equiv.symm_trans, Equiv.symm_symm]
  have hArr : (fun j => (fun i => eta (r.trans (rankEquiv n a hn eta).symm i)) ((r.trans (rankEquiv n a hn eta).symm).symm j)) = eta := by
    funext j
    rw [hq]
    exact congrArg eta (Equiv.apply_symm_apply _ _)
  have hs : (r.trans (rankEquiv n a hn eta).symm).trans (rankEquiv n a hn (fun j => eta j)) = r := by
    rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
  rw [hArr, hs]

/-- **The tie-reindex equivalence** `T` of §2.1: the change of variables on
    `(Fin n → Fin a) × Equiv.Perm (Fin n)` that reindexes the label word by
    `σ.symm` and re-sorts. The second component of `T(ell, σ)` is exactly
    `tieRank n a hn ell σ`. -/
noncomputable def tieReindexEquiv (n a : Nat) (hn : 0 < n) :
    ((Fin n → Fin a) × Equiv.Perm (Fin n)) ≃
    ((Fin n → Fin a) × Equiv.Perm (Fin n)) where
  toFun := tieReindexToFun n a hn
  invFun := tieReindexInvFun n a hn
  left_inv := tieReindexInvFun_apply_toFun n a hn
  right_inv := tieReindexToFun_apply_invFun n a hn

/-- The second component of the tie-reindex equivalence is the tie-broken rank. -/
theorem tieReindexEquiv_snd (n a : Nat) (hn : 0 < n)
    (z : (Fin n → Fin a) × Equiv.Perm (Fin n)) :
    (tieReindexEquiv n a hn z).2 = tieRank n a hn z.1 z.2 := rfl

/-- The first component of the tie-reindex equivalence reindexes the label word. -/
theorem tieReindexEquiv_fst (n a : Nat) (hn : 0 < n)
    (z : (Fin n → Fin a) × Equiv.Perm (Fin n)) :
    (tieReindexEquiv n a hn z).1 = (fun j => z.1 (z.2.symm j)) := rfl

/-- The label product is invariant under reindexing by `σ.symm`. -/
theorem tieReindexEquiv_label_prod_invariant
    (p : Fin a → Rat) (σ : Equiv.Perm (Fin n)) (ell : Fin n → Fin a) :
    (∏ j, p (ell (σ.symm j))) = ∏ i, p (ell i) := by
  rw [show (∏ j, p (ell (σ.symm j))) = ∏ j, (fun x => p (ell x)) (σ.symm j) from rfl]
  exact Equiv.prod_comp σ.symm (fun x => p (ell x))

/-- **The mass-preserving change of variables**: `T` preserves the mass of the
    joint biased source. -/
theorem tieReindexEquiv_mass_preserves (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1)
    (z : (Fin n → Fin a) × Equiv.Perm (Fin n)) :
    Dist.mass (jointBiasedSource (p := p) ha hn hp_nonneg hp_total) (tieReindexEquiv n a hn z) =
      Dist.mass (jointBiasedSource (p := p) ha hn hp_nonneg hp_total) z := by
  have : Nonempty (Fin n → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  obtain ⟨ell, σ⟩ := z
  rw [jointBiasedSource, distProduct_mass, biasedLabels_mass]
  rw [tieReindexEquiv_fst, tieReindexEquiv_snd]
  rw [tieReindexEquiv_label_prod_invariant p σ ell,
    distProduct_mass, biasedLabels_mass, GSR.mass_uniformDist, GSR.mass_uniformDist]

/-- **The generic mass-preserving pushforward lemma**: if an equivalence preserves
    the masses of a distribution, then it leaves the law fixed. -/
theorem dist_map_self_of_mass_preserved {X : Type*} [Fintype X] [DecidableEq X]
    (ρ : Dist X) (e : X ≃ X)
    (h : ∀ x, Dist.mass ρ (e x) = Dist.mass ρ x) :
    ρ.map e = ρ := by
  ext y
  have hL : (ρ.map e).weights y =
      (Finset.univ : Finset X).sum (fun x => (if e x = y then Dist.mass ρ x else 0)) :=
    Dist.map_mass_eq_univ_fiber ρ e y
  rw [hL]
  have hzero : ∀ x ∈ (Finset.univ : Finset X), x ≠ e.symm y →
      (if e x = y then Dist.mass ρ x else 0) = 0 := by
    intro x _ hx
    by_cases hne : e x = y
    · have hxy : e x = e (e.symm y) := by rw [Equiv.apply_symm_apply]; exact hne
      have hcontra : x = e.symm y := e.injective hxy
      exact absurd hcontra hx
    · rw [ite_eq_right hne]
  rw [Finset.sum_eq_single (e.symm y) hzero (by simp)]
  have hcond : e (e.symm y) = y := Equiv.apply_symm_apply _ _
  simp only [hcond, ite_true]
  have h1 := h (e.symm y)
  rw [hcond] at h1
  exact h1.symm

/-- **J.map T = J**: the joint biased source is invariant under the tie-reindex
    equivalence. This is the §2.1 mass-preservation conclusion. -/
theorem jointBiasedSource_map_tieReindexEquiv (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    (jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map (tieReindexEquiv n a hn) =
      jointBiasedSource (p := p) ha hn hp_nonneg hp_total :=
  dist_map_self_of_mass_preserved _ _ (tieReindexEquiv_mass_preserves p ha hn hp_nonneg hp_total)

/-- **Second marginal is uniform for every `p`**: the pushforward of the joint
    biased source through the tie-broken rank map is the uniform law on permutations,
    with no fairness assumption on the labels and no enumeration of permutations. -/
theorem jointBiasedSource_map_tieRank (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    (jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map (fun z => tieRank n a hn z.1 z.2) =
      GSR.uniformDist (Equiv.Perm (Fin n)) := by
  have : Nonempty (Fin n → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  have hmap := dist_map_self_of_mass_preserved _ _
    (tieReindexEquiv_mass_preserves p ha hn hp_nonneg hp_total)
  have heq : (fun z => tieRank n a hn z.1 z.2) = (fun z => (tieReindexEquiv n a hn z).2) := by
    funext z
    exact (tieReindexEquiv_snd n a hn z).symm
  rw [heq, ← Convexity.StdSimplex.map_map]
  rw [hmap]
  unfold jointBiasedSource
  exact Optimizer.map_snd_distProduct _ _

/-- **First marginal is the biased labels**: the pushforward of the joint biased
    source through the first coordinate is the independent biased-label law. -/
theorem jointBiasedSource_map_fst (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    (jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map Prod.fst =
      biasedLabels p ha hn hp_nonneg hp_total := by
  have : Nonempty (Fin n → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  unfold jointBiasedSource
  exact Optimizer.map_fst_distProduct _ _

/-- **The biased pullback**: the joint biased source pushed through the
    inverse of the plain rank map is the biased rank law pushed through the
    permutation inversion — the actual pullback law. -/
theorem jointBiasedSource_map_rankEquiv_symm (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    (jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map (fun z => (rankEquiv n a hn z.1).symm) =
      (biasedRankLaw p ha hn hp_nonneg hp_total).map (fun r => r.symm) := by
  have : Nonempty (Fin n → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  rw [← Convexity.StdSimplex.map_map]
  show ((jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
      (fun z => rankEquiv n a hn z.1)).map (fun r => r.symm) =
    (biasedRankLaw p ha hn hp_nonneg hp_total).map (fun r => r.symm)
  congr 1
  show (jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
    (fun z => rankEquiv n a hn z.1) = biasedRankLaw p ha hn hp_nonneg hp_total
  rw [← Convexity.StdSimplex.map_map]
  rw [show (jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map Prod.fst =
      biasedLabels p ha hn hp_nonneg hp_total from Optimizer.map_fst_distProduct _ _]
  rfl

/-- **The uniform pullback**: the joint biased source pushed through the inverse of
    the tie-broken rank map is exactly the uniform law on permutations. -/
theorem jointBiasedSource_map_tieRank_symm (p : Fin a → Rat) (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    (jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map (fun z => (tieRank n a hn z.1 z.2).symm) =
      GSR.uniformDist (Equiv.Perm (Fin n)) := by
  have : Nonempty (Fin n → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  rw [← Convexity.StdSimplex.map_map]
  show ((jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
      (fun z => tieRank n a hn z.1 z.2)).map (fun r => r.symm) =
    GSR.uniformDist (Equiv.Perm (Fin n))
  rw [jointBiasedSource_map_tieRank]
  exact perm_inverse_uniform

/-- **Uniform specialization of the biased pullback**: at the uniform label law,
    the plain-rank inversion of the joint source is exactly the canonical
    `BinaryStableSort.pullLaw`. -/
theorem jointBiasedSource_uniform_map_rankEquiv_symm (n a : Nat) (ha : 0 < a) (hn : 0 < n) :
    (jointBiasedSource (p := fun _ => (a : Rat)⁻¹) ha hn
      (fun _ => inv_nonneg.mpr (Nat.cast_nonneg a))
      (by
        have hcard : (a : Rat) ≠ 0 := by exact_mod_cast ha.ne'
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard])).map
      (fun z => (rankEquiv n a hn z.1).symm) =
    BinaryStableSort.pullLaw n a ha hn := by
  rw [jointBiasedSource_map_rankEquiv_symm]
  rw [biasedRankLaw_uniform]
  rfl

end FiniteDeck
end Shufflemath
