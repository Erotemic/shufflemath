module

public import Shufflemath.HumanTime.Halves
public import Shufflemath.HumanTime.FewCards
public import Shufflemath.HumanTime.Levels
public import Shufflemath.HumanTime.OneCard

@[expose] public section

/-!
# What one exchange does to mixed piles

`round u κ` is: mix the piles, exchange cards by `κ`, mix again, less the mean.

* `round_size`: it is as small as its eigenvalues on statistics of a few cards.
* `carry_le`: behind mixed piles and an exchange no deck is more than `N! · c / k ^ 2` times as likely as in uniform order, where `k` counts the
  permutations that keep the piles and `c` those that keep them before and after the exchange.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ} {C : Type*} [DecidableEq C] {u : Fin N → C} {κ : Perm (Fin N)}

/-- **The size of an operator that treats all cards alike**, from its eigenvalues on clean statistics. -/
theorem Fair.size_le {B : Module.End ℝ (Perm (Fin N) → ℝ)} (fair : Fair B) {l : ℝ}
    (small : ∀ a, ∀ S : Finset (Fin N), 0 < #S → Module.End.eigenspace B a ⊓ cleans S ≠ ⊥ → a ^ 2 ≤ l) (l0 : 0 ≤ l) (f : Perm (Fin N) → ℝ) :
    size (B f) ^ 2 ≤ l * size f ^ 2 := by
  have main := sq_le_of_eigen (V := ⊤) fair.symmetric (fun _ _ => Submodule.mem_top) (c := l) (fun a ne => ?_) (vec f) Submodule.mem_top
  · rw [onVec_vec, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_vec, inner_vec] at main
    rw [size_sq, size_sq, avg, avg, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    simpa only [pow_two] using main
  · rw [inf_top_eq, eigen_map] at ne
    have ne' : Module.End.eigenspace B a ≠ ⊥ := fun z => ne (by rw [z, Submodule.map_bot])
    obtain ⟨g, hg, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne'
    obtain ⟨S, -, neS, -⟩ := exists_clean (empty_subset univ) (V := Module.End.eigenspace B a) (fun h hh π _ => fair.renames a h hh π) hg
      (fun x hx => by simp at hx) g0
    rcases S.eq_empty_or_nonempty with rfl | S0
    · -- constants
      obtain ⟨h, ⟨hh, cl⟩, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot neS
      have const : h = h 1 • fun _ => (1 : ℝ) := by
        funext σ
        have := coloured_eq (u := id) (S := ∅) (σ := σ) (τ := 1) (cleans_le subset_rfl cl)
          (fun τ hτ σ => by rw [show τ = 1 from Equiv.ext hτ, one_mul]) (by simp)
        simpa using this
      have ev := Module.End.mem_eigenspace_iff.mp hh
      rw [const, map_smul, fair.const, smul_zero] at ev
      have : a = 0 := by
        by_contra a0
        exact h0 (const.trans ((smul_eq_zero.mp ev.symm).resolve_left a0))
      rw [this]; simpa using l0
    · exact small a S (card_pos.mpr S0) neS

/-- **The size of a round**, from its eigenvalues. -/
theorem round_size (hκ : κ * κ = 1) {l : ℝ}
    (small : ∀ a, ∀ S : Finset (Fin N), 0 < #S → Module.End.eigenspace (round u κ) a ⊓ cleans S ≠ ⊥ → a ^ 2 ≤ l) (l0 : 0 ≤ l) (f : Perm (Fin N) → ℝ) :
    size (round u κ f) ^ 2 ≤ l * size f ^ 2 := (round_fair hκ).size_le small l0 f

/-- **Behind mixed piles and an exchange no deck is much more likely than in uniform order.**  The piles `w` behind the exchange may differ from `u`. -/
theorem carry_le_two {w : Fin N → C} {F : Perm (Fin N) → ℝ} (hF : Coloured w F) (F0 : ∀ σ, 0 ≤ F σ) (σ : Perm (Fin N)) :
    mean u (carry κ F) σ ≤ N.factorial * #(keeps fun x => (w (κ x), u x)) / ((#(keeps w) : ℝ) * #(keeps u)) * avg F := by
  set c : ℝ := (#(keeps w) : ℝ)
  set c' : ℝ := (#(keeps u) : ℝ)
  have c0 : 0 < c := keeps_pos
  have c0' : 0 < c' := keeps_pos
  -- the sum over both sides of the exchange
  have both : ∑ ρ ∈ keeps w, ∑ π ∈ keeps u, F (ρ * (κ * (π * σ))) = c * ∑ π ∈ keeps u, F (κ * (π * σ)) := by
    rw [sum_congr rfl fun ρ hρ => sum_congr rfl fun π _ => hF ρ (mem_keeps.mp hρ) (κ * (π * σ)), sum_const, nsmul_eq_mul]
  have few : ∑ ρ ∈ keeps w, ∑ π ∈ keeps u, F (ρ * (κ * (π * σ))) ≤ #(keeps fun x => (w (κ x), u x)) * ∑ τ, F τ := by
    rw [← sum_product', ← sum_fiberwise_of_maps_to (g := fun z : Perm (Fin N) × Perm (Fin N) => z.1 * (κ * (z.2 * σ))) (t := univ) fun _ _ => mem_univ _,
      mul_sum]
    refine sum_le_sum fun τ _ => ?_
    rw [sum_congr rfl fun z hz => congrArg F (mem_filter.mp hz).2, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (F0 τ)
    set A := (keeps w ×ˢ keeps u).filter fun z : Perm (Fin N) × Perm (Fin N) => z.1 * (κ * (z.2 * σ)) = τ with hA
    rcases A.eq_empty_or_nonempty with e | ⟨z₀, h₀⟩
    · rw [e]; simp
    have mem : ∀ {z}, z ∈ A ↔ (z.1 ∈ keeps w ∧ z.2 ∈ keeps u) ∧ z.1 * (κ * (z.2 * σ)) = τ := fun {z} => by rw [hA, mem_filter, mem_product]
    obtain ⟨⟨a₀, b₀⟩, e₀⟩ := mem.mp h₀
    refine card_le_card_of_injOn (fun z => z.2 * z₀.2⁻¹) (fun z hz => ?_) fun z hz z' hz' e => ?_
    · obtain ⟨⟨a, b⟩, e⟩ := mem.mp hz
      refine mem_keeps.mpr fun x => Prod.ext ?_ (mem_keeps.mp (keeps_mul b (keeps_inv b₀)) x)
      have : κ * (z.2 * z₀.2⁻¹) = z.1⁻¹ * z₀.1 * κ := by
        have := e.trans e₀.symm
        have k : z.1 * (κ * z.2) = z₀.1 * (κ * z₀.2) := by
          apply mul_right_cancel (b := σ); simpa only [mul_assoc] using this
        calc κ * (z.2 * z₀.2⁻¹) = z.1⁻¹ * (z.1 * (κ * z.2)) * z₀.2⁻¹ := by group
          _ = _ := by rw [k]; group
      change w ((κ * (z.2 * z₀.2⁻¹)) x) = w (κ x)
      rw [this, Perm.mul_apply]
      exact mem_keeps.mp (keeps_mul (keeps_inv a) a₀) (κ x)
    · have b : z.2 = z'.2 := mul_right_cancel e
      have e := (mem.mp hz).2.trans (mem.mp hz').2.symm
      rw [b] at e
      exact Prod.ext (mul_right_cancel e) b
  have : c * (c' * mean u (carry κ F) σ) ≤ #(keeps fun x => (w (κ x), u x)) * (N.factorial * avg F) := by
    rw [mean_apply, mul_div_cancel₀ _ c0'.ne', avg, Fintype.card_perm, Fintype.card_fin, mul_div_cancel₀ _ (by positivity)]
    exact both.symm.trans_le few
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc _ = c * (c' * mean u (carry κ F) σ) := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- The same if the piles behind the exchange are where they were. -/
theorem carry_le {F : Perm (Fin N) → ℝ} (hF : Coloured u F) (F0 : ∀ σ, 0 ≤ F σ) (σ : Perm (Fin N)) :
    mean u (carry κ F) σ ≤ N.factorial * #(keeps fun x => (u (κ x), u x)) / (#(keeps u) : ℝ) ^ 2 * avg F := by
  rw [sq]; exact carry_le_two hF F0 σ

/-- Permutations that keep the piles, counted. -/
lemma card_keeps [Fintype C] (v : Fin N → C) : #(keeps v) = ∏ a, (room v a).factorial := by
  have : keeps v = univ.filter fun σ => Wears v univ v σ := by ext π; simp [keeps, Wears]
  have h : wears v univ v = ∏ a, (room v a).factorial := by
    rw [count_colours, card_univ, Fintype.card_fin, Nat.sub_self, Nat.factorial_zero, one_mul]
    refine prod_congr rfl fun a _ => ?_
    rw [show want univ v a = room v a from rfl, Nat.descFactorial_self]
  rw [this]; exact h

end Shufflemath.HumanTime
