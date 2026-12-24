module

public import Shufflemath.HumanTime.Passes

@[expose] public section

/-!
# A resting pile: riffle one pile, swap two cards

Positions are `Fin (m + 2) ⊕ Fin 2`: a big pile, which is riffled, and two resting
cards, which change places with the bottom two cards of the big pile on every
route.  `routed_ge`: after three uniform phases and two routes every deck has at
least `m (m - 1) (m!)²` of the `((m + 2)!)³` outcomes.
-/

namespace Shufflemath.HumanTime

open Equiv Finset

variable {m : ℕ}

abbrev Pos (m : ℕ) := Fin (m + 2) ⊕ Fin 2

/-- Reorder the big pile. -/
abbrev big (σ : Perm (Fin (m + 2))) : Perm (Pos m) := sumCongr σ 1

/-- The bottom two cards of the big pile trade places with the resting cards. -/
def route (m : ℕ) : Perm (Pos m) :=
  swap (Sum.inl (Fin.natAdd m 0)) (Sum.inr 0) * swap (Sum.inl (Fin.natAdd m 1)) (Sum.inr 1)

lemma route_top (i : Fin m) : route m (.inl (Fin.castAdd 2 i)) = .inl (Fin.castAdd 2 i) := by
  have : ∀ j : Fin 2, Fin.castAdd 2 i ≠ Fin.natAdd m j := fun j h => by
    have := congrArg Fin.val h; simp at this; omega
  simp [route, Perm.mul_apply, swap_apply_of_ne_of_ne, this]

lemma route_bottom (j : Fin 2) : route m (.inl (Fin.natAdd m j)) = .inr j := by
  have : Fin.natAdd m (0 : Fin 2) ≠ Fin.natAdd m 1 := fun h => by simpa using congrArg Fin.val h
  fin_cases j <;> simp [route, Perm.mul_apply, swap_apply_of_ne_of_ne, this]

lemma route_rest (j : Fin 2) : route m (.inr j) = .inl (Fin.natAdd m j) := by
  have : Fin.natAdd m (0 : Fin 2) ≠ Fin.natAdd m 1 := fun h => by simpa using congrArg Fin.val h
  fin_cases j <;> simp [route, Perm.mul_apply, swap_apply_of_ne_of_ne, this.symm]

/-- A permutation that leaves both resting cards alone reorders the big pile. -/
lemma exists_big {g : Perm (Pos m)} (h : ∀ j, g (.inr j) = .inr j) : ∃ σ, big σ = g := by
  have : ∀ i, ∃ k, g (.inl i) = .inl k := fun i => by
    rcases hg : g (.inl i) with k | j
    · exact ⟨k, rfl⟩
    · have := g.injective (hg.trans (h j).symm); simp at this
  choose f hf using this
  have inj : Function.Injective f := fun a b e => by
    have : g (.inl a) = g (.inl b) := by rw [hf, hf, e]
    simpa using g.injective this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  ext x; rcases x with i | j <;> simp [hf, h]

/-- Orders of the big pile that keep two given cards away from its bottom. -/
lemma card_away (c d : Fin (m + 2)) (hcd : c ≠ d) :
    m * (m - 1) * m.factorial ≤ #{σ : Perm (Fin (m + 2)) |
      (σ⁻¹ c : ℕ) < m ∧ (σ⁻¹ d : ℕ) < m} := by
  have inv : #{σ : Perm (Fin (m + 2)) | (σ⁻¹ c : ℕ) < m ∧ (σ⁻¹ d : ℕ) < m} =
      #{σ : Perm (Fin (m + 2)) | (σ c : ℕ) < m ∧ (σ d : ℕ) < m} :=
    card_bij (fun σ _ => σ⁻¹) (by simp) (by simp) fun σ h => ⟨σ⁻¹, by
      simpa only [mem_filter, mem_univ, true_and, inv_inv] using h, inv_inv σ⟩
  rw [inv, card_eq_sum_card_fiberwise
    (t := (univ : Finset (Fin m)).offDiag.image fun p => (Fin.castAdd 2 p.1, Fin.castAdd 2 p.2))
    (f := fun σ => (σ c, σ d))]
  · rw [sum_image (by simp [Set.InjOn, Prod.ext_iff]), sum_congr rfl fun p hp => ?_, sum_const,
      offDiag_card, card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_sub_one]
    have hp : p.1 ≠ p.2 := by simpa using hp
    rw [filter_filter, ← card_two hcd (x := Fin.castAdd 2 p.1) (y := Fin.castAdd 2 p.2)
      (by simpa using hp)]
    congr 1; ext σ
    simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
    refine ⟨fun h => h.2, fun h => ⟨by simp [h.1, h.2], h⟩⟩
  · intro σ hσ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ
    simp only [coe_image, Set.mem_image, mem_coe, mem_offDiag, mem_univ, true_and]
    exact ⟨(⟨σ c, hσ.1⟩, ⟨σ d, hσ.2⟩), fun h => hcd (σ.injective (Fin.ext (by simpa using h))), rfl⟩

/-- Every deck is about as likely as it should be after two routes. -/
theorem routed_ge (g : Perm (Pos m)) :
    m * (m - 1) * m.factorial * m.factorial ≤
      ∑ σ₀, ∑ σ₁, ∑ σ₂, if big σ₀ * route m * big σ₁ * route m * big σ₂ = g then 1 else 0 := by
  -- the cards `c`, `d` that must not be at the bottom after the first phase
  obtain ⟨c, hc, hinj⟩ : ∃ c : Fin 2 → Fin (m + 2),
      (∀ j k, g (.inr j) = .inl k → c j = k) ∧ c 0 ≠ c 1 := by
    have ne : g (.inr 0) ≠ g (.inr 1) := g.injective.ne (by simp)
    have other : ∀ k : Fin (m + 2), ∃ k', k' ≠ k := exists_ne
    rcases h0 : g (.inr 0) with a | a <;> rcases h1 : g (.inr 1) with b | b
    · exact ⟨![a, b], by simp [Fin.forall_fin_two, h0, h1], by simpa [h0, h1] using ne⟩
    · obtain ⟨b', hb⟩ := other a
      exact ⟨![a, b'], by simp [Fin.forall_fin_two, h0, h1], by simpa using hb.symm⟩
    · obtain ⟨a', ha⟩ := other b
      exact ⟨![a', b], by simp [Fin.forall_fin_two, h0, h1], by simpa using ha⟩
    · exact ⟨![0, 1], by simp [Fin.forall_fin_two, h0, h1], by simp⟩
  refine (Nat.mul_le_mul_right _ (card_away _ _ hinj)).trans ?_
  rw [← smul_eq_mul, ← sum_const, ]
  refine (sum_le_sum fun σ₀ h₀ => ?_).trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  -- where the second phase must take the final resting cards from
  obtain ⟨x, hx⟩ : ∃ x : Fin 2 → Fin (m + 2),
      ∀ j, big σ₀ (route m (.inl (x j))) = g (.inr j) := by
    have h₀ : ∀ j, (σ₀⁻¹ (c j) : ℕ) < m := by simpa [Fin.forall_fin_two] using h₀
    suffices h : ∀ j, ∃ y, big σ₀ (route m (.inl y)) = g (.inr j) from
      ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩
    intro j
    rcases h : g (.inr j) with k | k
    · have := route_top ⟨_, h₀ j⟩
      simp only [Fin.castAdd_mk, Fin.eta] at this
      exact ⟨σ₀⁻¹ (c j), by rw [this]; simp [hc j k h]⟩
    · exact ⟨Fin.natAdd m k, by simp [route_bottom]⟩
  have hx01 : x 0 ≠ x 1 := fun e => by
    have := hx 0
    rw [e, hx 1] at this
    simpa using g.injective this
  have h01 : Fin.natAdd m (0 : Fin 2) ≠ Fin.natAdd m 1 := by simp
  rw [← card_two h01 hx01, card_eq_sum_ones]
  refine (sum_le_sum fun σ₁ h₁ => ?_).trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have h₁ : ∀ j, σ₁ (Fin.natAdd m j) = x j := by simpa [Fin.forall_fin_two] using h₁
  set k := big σ₀ * route m * big σ₁ * route m
  obtain ⟨σ₂, h₂⟩ : ∃ σ, big σ = k⁻¹ * g := exists_big fun j => by
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq, ← hx j]
    simp [k, Perm.mul_apply, route_rest, h₁]
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ σ₂))
  rw [h₂]; simp

end Shufflemath.HumanTime
