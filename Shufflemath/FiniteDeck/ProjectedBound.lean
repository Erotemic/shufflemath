module

public import Shufflemath.FiniteDeck.PrefixExpectation
public import Shufflemath.FiniteDeck.Optimizer
public import Shufflemath.FiniteDeck.Gate6TieRank

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# The projected prefix bound (L5 projected route)

The corrected §4.4/L5 target: the projected prefix/suffix membership bound,
`TV((L_p ∘ rankEquiv).map (rankPrefix k), (uniform).map (rankPrefix k)) ≤ n·pmax/4`,
is valid for all `n ≥ 1`, `a ≥ 1`, with zeros in `p` permitted.  The
*unprojected* full-rank bound `TV(L_p ∘ rankEquiv, U) ≤ n·pmax/4` is **false**
(refuted by the exact point-mass example — `n=3, a=7`: TV = `1 − choose(a+n−1, n)/a^n`
= `37/49 > 3/4`; the identity-argmax work is preserved as an independent result).

This module lands the four small marginal/observation lemmas and the composed
bound:

* `rankPrefix` — the prefix observation on a permutation (positions with rank < k).
* `selectedPrefix_eq_rankPrefix` / `tieRankSelected_eq_rankPrefix` — the stable and
  tie-broken prefixes are exactly the rankPrefix observations.
* `map_fst_distProduct` — first-marginal projection of a product law.
* `jointBiasedSource_map_rankEquiv` — the joint source's plain-rank marginal is the
  biased rank law (general `p`).
* `biasedLabels_fair` / `fairNonneg` / `fairTotal` / `fairRankLaw` — the fair (uniform
  label) specialization.
* `jointBiasedSource_fair_map_tieRank` — the joint source's tieRank marginal is the
  uniform law (fair case, via `tieRankLaw_uniform`).
* `joint_selectedPrefix_eq` — the selectedPrefix map under the joint source is the
  biased rank law's rankPrefix image.
* `biasedRankLaw_map_rankPrefix_tv_le_budget` — the generic projected bound
  `TV(biasedRankLaw.map rankPrefix k, J.map tieRankSelected) ≤ n·pmax/4`.
* `fair_tieRankSelected_eq_uniform_map_rankPrefix` — the fair tieRank-prefix map
  equals the uniform law's rankPrefix map.
* `projected_prefix_bound_fair` — the fair operational bound
  `TV(fairRankLaw.map rankPrefix k, uniformDist.map rankPrefix k) ≤ n/(4·a)`.

Standard axioms only.
-/

variable {n a : Nat} {p : Fin a → Rat}

/-- The prefix observation: positions whose rank is below `k`. -/
noncomputable def rankPrefix {n : Nat} (k : Nat) (r : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun i => (r i).val < k

/-- The stable prefix is exactly the rankPrefix observation at the rankEquiv. -/
theorem selectedPrefix_eq_rankPrefix (n a : Nat) (hn : 0 < n) (k : Nat) (ell : Fin n → Fin a) :
    selectedPrefix n a hn k ell = rankPrefix k (rankEquiv n a hn ell) := by
  have hval : ∀ i : Fin n, (rankEquiv n a hn ell i).val = rankVal n a ell i := fun i => by
    have h : rankEquiv n a hn ell i = Fin.mk (rankVal n a ell i) (rankVal_lt_n n a hn ell i) := rfl
    rw [h]
  simp only [selectedPrefix, rankPrefix, Finset.mem_filter, Finset.mem_univ, true_and, hval]

/-- The tie-broken prefix is exactly the rankPrefix observation at the tieRank. -/
theorem tieRankSelected_eq_rankPrefix (n a : Nat) (hn : 0 < n) (k : Nat)
    (ell : Fin n → Fin a) (σ : Equiv.Perm (Fin n)) :
    tieRankSelected n a hn k ell σ = rankPrefix k (tieRank n a hn ell σ) := by
  ext i
  rfl

/-- First-marginal projection of a product law. -/
theorem map_fst_distProduct {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Nonempty α] [Nonempty β] (μ : Dist α) (ν : Dist β) :
    (distProduct μ ν).map Prod.fst = μ := by
  ext x
  have hL : ((distProduct μ ν).map Prod.fst).weights x =
      (Finset.univ : Finset (α × β)).sum
        (fun q : α × β => (if Prod.fst q = x then Dist.mass (distProduct μ ν) q else 0)) :=
    Dist.map_mass_eq_univ_fiber (distProduct μ ν) Prod.fst x
  rw [hL]
  have hUniv : (Finset.univ : Finset (α × β)) =
      (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β) := by
    ext q; simp [Finset.mem_univ]
  rw [hUniv, Finset.sum_product]
  simp only [distProduct_mass]
  have inner : ∀ a : α,
      (∑ b ∈ (Finset.univ : Finset β), (if a = x then Dist.mass μ a * Dist.mass ν b else 0)) =
        (if a = x then Dist.mass μ a else 0) := by
    intro a
    by_cases ha : a = x
    · subst ha
      simp only [ite_true]
      rw [← Finset.mul_sum]
      have h1 : (∑ x ∈ (Finset.univ : Finset β), Dist.mass ν x) = 1 := by simp [Dist.sum_mass]
      rw [h1, mul_one]
    · simp [ha]
  rw [Finset.sum_congr rfl (fun a _ => inner a)]
  have hsingle : (∑ a ∈ (Finset.univ : Finset α), (if a = x then Dist.mass μ a else 0)) =
      (if x = x then Dist.mass μ x else 0) := by
    refine Finset.sum_eq_single (f := fun a => if a = x then Dist.mass μ a else 0) x ?_ ?_
    · intro b _ hb
      rw [ite_eq_right hb]
    · intro h
      exact (h (Finset.mem_univ x)).elim
  rw [ite_eq_left rfl] at hsingle
  exact hsingle

/-- The joint biased source's first-marginal pushforward through the plain rank map
    is the biased rank law. -/
theorem jointBiasedSource_map_rankEquiv (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) :
    (jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
      (fun z => rankEquiv n a hn z.1) = biasedRankLaw p ha hn hp_nonneg hp_total := by
  haveI : Nonempty (Fin n → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  haveI : Nonempty (Equiv.Perm (Fin n)) := ⟨Equiv.refl (Fin n)⟩
  rw [← Convexity.StdSimplex.map_map]
  unfold jointBiasedSource
  rw [map_fst_distProduct]
  rfl

/-- Fair-probability nonneg: `0 ≤ (a:Rat)⁻¹`. -/
theorem fairNonneg (ha : 0 < a) : ∀ i : Fin a, 0 ≤ (a : Rat)⁻¹ :=
  fun _ => inv_nonneg.mpr (Nat.cast_nonneg a)

/-- Fair-probability total: `∑ i, (a:Rat)⁻¹ = 1`. -/
theorem fairTotal (ha : 0 < a) : ∑ i : Fin a, (a : Rat)⁻¹ = 1 := by
  have hcard : (a : Rat) ≠ 0 := by exact_mod_cast ha.ne'
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]

/-- The fair (uniform-probability) rank law, as a named definition. -/
noncomputable def fairRankLaw (ha : 0 < a) (hn : 0 < n) : Dist (Equiv.Perm (Fin n)) :=
  biasedRankLaw (fun _ => (a : Rat)⁻¹) ha hn (fairNonneg ha) (fairTotal ha)

/-- The fair-probability specialization of the biased label law equals the uniform
    label law. -/
theorem biasedLabels_fair (ha : 0 < a) (hn : 0 < n) :
    biasedLabels (fun _ => (a : Rat)⁻¹) ha hn (fairNonneg ha) (fairTotal ha) =
      GSR.uniformLabels n a ha := by
  ext ℓ
  simp only [biasedLabels, Dist.ofFun, Finsupp.coe_equivFunOnFinite_symm,
    GSR.uniformLabels, GSR.uniformDist, Fintype.card_pi_const, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, inv_pow, Nat.cast_pow]

/-- Marginal lemma (fair): the joint biased source's tieRank pushforward is the
    uniform law on permutations. -/
theorem jointBiasedSource_fair_map_tieRank (ha : 0 < a) (hn : 0 < n) :
    (jointBiasedSource (p := fun _ => (a : Rat)⁻¹) ha hn (fairNonneg ha) (fairTotal ha)).map
      (fun z => tieRank n a hn z.1 z.2) = GSR.uniformDist (Equiv.Perm (Fin n)) := by
  haveI : Nonempty (Fin n → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  haveI : Nonempty (Equiv.Perm (Fin n)) := ⟨Equiv.refl (Fin n)⟩
  have hfair := biasedLabels_fair ha hn
  unfold jointBiasedSource
  rw [hfair]
  simp only [GSR.uniformLabels]
  rw [Optimizer.distProduct_uniformDist_eq_uniformDist]
  letI hFinPi : Fintype (Fin n → Fin a) := (by infer_instance : Fintype (Fin n → Fin a))
  letI hFinPerm : Fintype (Equiv.Perm (Fin n)) := (by infer_instance : Fintype (Equiv.Perm (Fin n)))
  letI hΩ : Fintype (ΩTieRank n a) := Fintype.mk (Finset.product hFinPi.elems hFinPerm.elems)
    (fun p => Finset.mem_product.2 ⟨hFinPi.complete p.1, hFinPerm.complete p.2⟩)
  letI hNonempty : Nonempty (ΩTieRank n a) := hNonemptyΩ n a ha
  show (GSR.uniformDist (ΩTieRank n a)).map (fun p => tieRank n a hn p.1 p.2) = _
  exact tieRankLaw_uniform n a ha hn

/-- The observation-composition bridge: the selectedPrefix map under the joint source
    is the biased rank law's rankPrefix image. -/
theorem joint_selectedPrefix_eq (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1) (k : Nat) :
    (jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
      (fun z => selectedPrefix n a hn k z.1) =
      (biasedRankLaw p ha hn hp_nonneg hp_total).map (rankPrefix k) := by
  rw [show (fun z : (Fin n → Fin a) × Equiv.Perm (Fin n) => selectedPrefix n a hn k z.1) =
      (fun z => rankPrefix k (rankEquiv n a hn z.1)) from
    funext fun z => selectedPrefix_eq_rankPrefix n a hn k z.1]
  rw [← Convexity.StdSimplex.map_map]
  rw [jointBiasedSource_map_rankEquiv]

/-- The generic biased projected prefix bound: the TV of the biased rank-law prefix law
    and the tieRank prefix law is bounded by the mismatch budget. -/
theorem biasedRankLaw_map_rankPrefix_tv_le_budget (ha : 0 < a) (hn : 0 < n)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1)
    (pmax : Rat) (hpmax : ∀ j, p j ≤ pmax) (k : Nat) (hk : k ≤ n) :
    Dist.tv ((biasedRankLaw p ha hn hp_nonneg hp_total).map (rankPrefix k))
            ((jointBiasedSource (p := p) ha hn hp_nonneg hp_total).map
              (fun z => tieRankSelected n a hn k z.1 z.2)) ≤
    (n : Rat) * pmax / 4 := by
  rw [← joint_selectedPrefix_eq]
  have h := tv_maps_le_mismatch_budget p ha hn hp_nonneg hp_total pmax hpmax k hk
  rw [Dist.tv_comm]
  exact h

/-- The fair joint source's tieRank-prefix map is the uniform law's rankPrefix map. -/
theorem fair_tieRankSelected_eq_uniform_map_rankPrefix (ha : 0 < a) (hn : 0 < n) (k : Nat) :
    (jointBiasedSource (p := fun _ => (a : Rat)⁻¹) ha hn (fairNonneg ha) (fairTotal ha)).map
      (fun z => tieRankSelected n a hn k z.1 z.2) =
      (GSR.uniformDist (Equiv.Perm (Fin n))).map (rankPrefix k) := by
  haveI : Nonempty (Fin n → Fin a) := ⟨fun _ => ⟨0, ha⟩⟩
  haveI : Nonempty (Equiv.Perm (Fin n)) := ⟨Equiv.refl (Fin n)⟩
  rw [show (fun z : (Fin n → Fin a) × Equiv.Perm (Fin n) => tieRankSelected n a hn k z.1 z.2) =
      (fun z => rankPrefix k (tieRank n a hn z.1 z.2)) from
    funext fun z => tieRankSelected_eq_rankPrefix n a hn k z.1 z.2]
  rw [← Convexity.StdSimplex.map_map]
  rw [jointBiasedSource_fair_map_tieRank]

/-- The fair projected prefix bound — the operational L5 certificate: the TV of the
    fair rank-law prefix law against the uniform law's rankPrefix map is bounded by
    `n/(4·a)`. -/
theorem projected_prefix_bound_fair (ha : 0 < a) (hn : 0 < n) (k : Nat) (hk : k ≤ n) :
    Dist.tv ((fairRankLaw ha hn).map (rankPrefix k))
      ((GSR.uniformDist (Equiv.Perm (Fin n))).map (rankPrefix k)) ≤
    (n : Rat) * ((a : Rat)⁻¹) / 4 := by
  have h1 := biasedRankLaw_map_rankPrefix_tv_le_budget
    (p := fun _ => (a : Rat)⁻¹) ha hn (fairNonneg ha) (fairTotal ha)
    ((a : Rat)⁻¹) (fun _ => le_refl _) k hk
  rw [fair_tieRankSelected_eq_uniform_map_rankPrefix] at h1
  exact h1

end FiniteDeck
end Shufflemath
