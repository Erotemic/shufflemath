module

public import Shufflemath.HumanTime.OneCard

@[expose] public section

/-!
# How much a shuffle can leave of a statistic

A shuffle with density `1 + d` takes a statistic of mean 0 to `push d f`.  Its mean square shrinks by a factor `ν` at least if `ν` is at least
(`push_sq_le`)

* the squares of the kernel of one card, less uniform, added up;
* the same with every order counted with its sign;
* the mean square of `d` that one card at a time does not explain, divided by a dimension `D` as in `dim_big`.

For the riffle of a pile the last of these is about `s ^ 2 / 2` times smaller than the mean square itself.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ}

/-- What the shuffle with density `d` makes of a statistic. -/
noncomputable def push (d : Perm (Fin N) → ℝ) : Module.End ℝ (Perm (Fin N) → ℝ) where
  toFun f σ := avg fun q => d q * f (q * σ)
  map_add' f g := by funext σ; simp only [Pi.add_apply, mul_add, avg_add]
  map_smul' c f := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← avg_mul]
    exact congrArg avg (funext fun q => by ring)

lemma push_apply (d f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) : push d f σ = avg fun q => d q * f (q * σ) := rfl

/-- The shuffle backwards is the adjoint. -/
lemma push_adj (d f g : Perm (Fin N) → ℝ) : ∑ σ, push d f σ * g σ = ∑ σ, f σ * push (fun q => d q⁻¹) g σ := by
  simp only [push_apply, avg, div_mul_eq_mul_div, mul_div_assoc', ← sum_div, sum_mul, mul_sum]
  congr 1
  rw [sum_comm]
  conv_rhs => rw [sum_comm, ← Equiv.sum_comp (Equiv.inv _)]
  refine sum_congr rfl fun q _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft q) fun σ => f σ * (d (Equiv.inv _ q)⁻¹ * g (Equiv.inv _ q * σ))]
  exact sum_congr rfl fun σ _ => by simp; ring

/-- The shuffle and then the same backwards. -/
noncomputable def twice (d : Perm (Fin N) → ℝ) : Module.End ℝ (Perm (Fin N) → ℝ) := push (fun q => d q⁻¹) * push d

lemma twice_adj (d f g : Perm (Fin N) → ℝ) : ∑ σ, twice d f σ * g σ = ∑ σ, push d f σ * push d g σ := by
  have := push_adj (fun q => d q⁻¹) (push d f) g
  simp only [inv_inv] at this
  exact this

lemma twice_fair {d : Perm (Fin N) → ℝ} (h0 : avg d = 0) : Fair (twice d) := by
  refine ⟨fun f g => ?_, fun f π => ?_, ?_⟩
  · rw [twice_adj, sum_congr rfl fun σ _ => mul_comm (f σ) _, twice_adj]
    exact sum_congr rfl fun σ _ => mul_comm _ _
  · funext σ
    change push _ (push d _) σ = push _ (push d f) (σ * π)
    simp only [push_apply, mul_assoc]
  · have : push d (fun _ => 1) = 0 := by funext σ; simpa [push_apply] using h0
    change push _ (push d _) = 0
    rw [this, map_zero]

/-- The kernel of one card, with orders weighted by `d`. -/
noncomputable def cardKernel (d : Perm (Fin N) → ℝ) (y x : Fin N) : ℝ := avg fun q => if q y = x then d q else 0

lemma push_card {d f : Perm (Fin N) → ℝ} {φ : Fin N → ℝ} {c : Fin N} (hf : ∀ σ, f σ = φ (σ c)) (σ : Perm (Fin N)) :
    push d f σ = ∑ x, cardKernel d (σ c) x * φ x := by
  simp only [push_apply, cardKernel, avg, div_mul_eq_mul_div, ← sum_div, sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun q _ => by simp [hf]

/-- Statistics of one card shrink by the squares of its kernel. -/
lemma push_card_sq {d f : Perm (Fin N) → ℝ} {φ : Fin N → ℝ} {c : Fin N} (hf : ∀ σ, f σ = φ (σ c)) {ν : ℝ}
    (hν : ∑ y, ∑ x, cardKernel d y x ^ 2 ≤ ν) : ∑ σ, push d f σ ^ 2 ≤ ν * ∑ σ, f σ ^ 2 := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast c.pos
  have sq0 : 0 ≤ ∑ x, φ x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine le_of_mul_le_mul_left ?_ N0
  set M : ℝ := ((Fintype.card (Perm (Fin N)) : ℕ) : ℝ) with hM
  calc _ ≤ (N : ℝ) * ∑ σ : Perm (Fin N), (∑ x, cardKernel d (σ c) x ^ 2) * ∑ x, φ x ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => ?_) N0.le
        rw [push_card hf]; exact sum_mul_sq_le_sq_mul_sq _ _ _
    _ = M * ((∑ y, ∑ x, cardKernel d y x ^ 2) * ∑ x, φ x ^ 2) := by
        rw [← sum_mul, ← mul_assoc, sum_place c fun y => ∑ x, cardKernel d y x ^ 2, mul_assoc]
    _ ≤ M * (ν * ∑ x, φ x ^ 2) := by gcongr
    _ = _ := by simp only [hf]; rw [mul_left_comm, ← sum_place c fun y => φ y ^ 2, mul_left_comm]

/-- A statistic of one card is a function of its place. -/
lemma local_card {f : Perm (Fin N) → ℝ} {c : Fin N} (hf : f ∈ locals {c}) : ∃ φ : Fin N → ℝ, ∀ σ, f σ = φ (σ c) := by
  refine ⟨fun x => f (swap c x), fun σ => coloured_eq (u := id) hf (fun τ hτ σ => ?_) fun x hx => ?_⟩
  · rw [show τ = 1 from Equiv.ext hτ, one_mul]
  · rw [mem_singleton.mp hx, swap_apply_left]

/-- The squares of `push d` on orthonormal functions add up to at most the mean square of `d`. -/
lemma push_basis_le (d : Perm (Fin N) → ℝ) {n : ℕ} {h : Fin n → Perm (Fin N) → ℝ}
    (orth : ∀ a b, ∑ x, h a x * h b x = if a = b then 1 else 0) :
    ∑ a, ∑ σ, push d (h a) σ ^ 2 ≤ avg fun q => d q ^ 2 := by
  set M : ℝ := ((Fintype.card (Perm (Fin N)) : ℕ) : ℝ)
  have M0 : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have on : Orthonormal ℝ fun a => vec (h a) := by
    rw [orthonormal_iff_ite]; intro a b; rw [inner_vec, orth]
  have row : ∀ a σ, push d (h a) σ = ∑ τ, h a τ * (d (τ * σ⁻¹) / M) := fun a σ => by
    rw [push_apply, avg, sum_div, ← Equiv.sum_comp (Equiv.mulRight σ⁻¹)]
    exact sum_congr rfl fun τ _ => by simp; ring
  have each : ∀ σ, ∑ a, push d (h a) σ ^ 2 ≤ ∑ q, (d q / M) ^ 2 := fun σ => by
    have := on.sum_inner_products_le (s := univ) (vec fun τ => d (τ * σ⁻¹) / M)
    simp only [Real.norm_eq_abs, sq_abs, inner_vec] at this
    refine (le_of_eq (sum_congr rfl fun a _ => by rw [row])).trans (this.trans (le_of_eq ?_))
    rw [← real_inner_self_eq_norm_sq, inner_vec, ← Equiv.sum_comp (Equiv.mulRight σ⁻¹) fun q => (d q / M) ^ 2]
    exact sum_congr rfl fun τ _ => by simp [sq]
  rw [sum_comm]
  refine (sum_le_sum fun σ _ => each σ).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, avg, sum_div, mul_sum]
  change ∑ q, M * (d q / M) ^ 2 = ∑ q, d q ^ 2 / M
  exact sum_congr rfl fun q _ => by field_simp

/-- Flat statistics see only the part of `d` that one card at a time does not explain. -/
lemma push_flat (hN : 2 ≤ N) {d : Perm (Fin N) → ℝ} (h0 : avg d = 0) : ∃ g : Perm (Fin N) → ℝ,
    (∀ f, Flat f → push d f = push g f) ∧ (avg fun q => g q ^ 2) = (avg fun q => d q ^ 2) - (N - 1) * ∑ y, ∑ x, cardKernel d y x ^ 2 := by
  obtain ⟨h, g, split, -, -, share, parts⟩ := split_one hN h0
  have n1 : (N : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                  linarith
  refine ⟨g, fun f hf => funext fun σ => ?_, ?_⟩
  · have := (hf.turn σ).orth h
    simp only [push_apply, split, add_mul, avg_add]
    rw [this, zero_add]
  · rw [size_sq, size_sq] at parts
    simp only [share, mul_pow, ← mul_sum] at parts
    refine mul_left_cancel₀ n1 ?_
    simp only [cardKernel]
    linear_combination parts

/-- **How much of a statistic a shuffle can leave.** -/
theorem push_sq_le (hN : 2 ≤ N) {d : Perm (Fin N) → ℝ} (h0 : avg d = 0) {a : ℕ} {D ν : ℝ} (room : Roomy N a D) (many : a * a < N) (hD : 0 < D)
    (one : ∑ y, ∑ x, cardKernel d y x ^ 2 ≤ ν)
    (sign : ∑ y, ∑ x, cardKernel (fun q => (Perm.sign q : ℤ) * d q) y x ^ 2 ≤ ν)
    (all : (avg fun q => d q ^ 2) - (N - 1) * ∑ y, ∑ x, cardKernel d y x ^ 2 ≤ ν * D) (f : Perm (Fin N) → ℝ) : ∑ σ, push d f σ ^ 2 ≤ ν * ∑ σ, f σ ^ 2 := by
  have fair := twice_fair h0
  have ν0 : 0 ≤ ν := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans one
  have energy : ∀ {a g}, g ∈ Module.End.eigenspace (twice d) a → ∑ σ, push d g σ ^ 2 = a * ∑ σ, g σ ^ 2 := fun {a g} hg => by
    have := twice_adj d g g
    rw [Module.End.mem_eigenspace_iff.mp hg] at this
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, ← sq] at this
    exact this.symm
  have mass : ∀ {g : Perm (Fin N) → ℝ}, g ≠ 0 → 0 < ∑ σ, g σ ^ 2 := fun {g} g0 => by
    obtain ⟨σ, hσ⟩ := Function.ne_iff.mp g0
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨σ, mem_univ _, by have := sq_pos_of_ne_zero hσ; exact this⟩
  -- eigenvalues
  have eig : ∀ e, Module.End.eigenspace (twice d) e ≠ ⊥ → e ≤ ν := fun e ne => by
    by_cases e0 : e = 0
    · rw [e0]; exact ν0
    set V := Module.End.eigenspace (twice d) e
    have few : ∀ S : Finset (Fin N), #S ≤ 1 → ∀ g ∈ cleans S, ∃ c, g ∈ locals {c} := fun S hS g hg => by
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      obtain ⟨c, hc⟩ := card_le_one_iff_subset_singleton.mp hS
      exact ⟨c, cleans_le hc hg⟩
    by_cases c1 : ∃ S : Finset (Fin N), #S ≤ 1 ∧ V ⊓ cleans S ≠ ⊥
    · obtain ⟨S, hS, ne⟩ := c1
      obtain ⟨g, ⟨hg, cl⟩, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
      obtain ⟨c, hc⟩ := few S hS g cl
      obtain ⟨φ, hφ⟩ := local_card hc
      have := push_card_sq hφ one
      rw [energy hg] at this
      exact le_of_mul_le_mul_right this (mass g0)
    by_cases c2 : ∃ S : Finset (Fin N), #S ≤ 1 ∧ signs V ⊓ cleans S ≠ ⊥
    · obtain ⟨S, hS, ne⟩ := c2
      obtain ⟨g, ⟨⟨k, hk, rfl⟩, cl⟩, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
      have k0 : k ≠ 0 := fun z => g0 (by rw [z]; exact map_zero _)
      obtain ⟨c, hc⟩ := few S hS _ cl
      obtain ⟨φ, hφ⟩ := local_card hc
      have := push_card_sq hφ sign
      have unit : ∀ σ : Perm (Fin N), (((Perm.sign σ : ℤ) : ℝ)) ^ 2 = 1 := fun σ => by
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
      have turn : ∀ σ, push (fun q => (Perm.sign q : ℤ) * d q) (signed k) σ = (Perm.sign σ : ℤ) * push d k σ := fun σ => by
        rw [push_apply, push_apply, ← avg_mul]
        refine congrArg avg (funext fun q => ?_)
        rw [signed_apply, Perm.sign_mul]; push_cast
        linear_combination (Perm.sign σ : ℤ) * d q * k (q * σ) * unit q
      have e1 : ∑ σ, push (fun q => (Perm.sign q : ℤ) * d q) (signed k) σ ^ 2 = ∑ σ, push d k σ ^ 2 :=
        sum_congr rfl fun σ _ => by rw [turn, mul_pow, unit, one_mul]
      have e2 : ∑ σ, signed k σ ^ 2 = ∑ σ, k σ ^ 2 := sum_congr rfl fun σ _ => by rw [signed_apply, mul_pow, unit, one_mul]
      change ∑ σ, push _ (signed k) σ ^ 2 ≤ ν * ∑ σ, signed k σ ^ 2 at this
      rw [e1, e2, energy hk] at this
      exact le_of_mul_le_mul_right this (mass k0)
    push Not at c1 c2
    have dim := dim_big room many (fair.renames e) ne c1 c2
    obtain ⟨h, mem, orth⟩ := exists_basis V
    obtain ⟨g, same, rest⟩ := push_flat hN h0
    have total := push_basis_le g orth
    simp only [← same _ (flat_of_no_card (fair.renames e) c1 (mem _)), rest] at total
    have unit : ∀ a, ∑ σ, push d (h a) σ ^ 2 = e := fun a => by
      rw [energy (mem a)]
      have := orth a a
      simp only [ite_true, ← sq] at this
      rw [this, mul_one]
    simp only [unit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
    by_contra big
    have := mul_le_mul_of_nonneg_right dim (ν0.trans (not_le.mp big).le)
    nlinarith [mul_lt_mul_of_pos_right (not_le.mp big) hD]
  -- spectral theorem
  have sym := fair.symmetric
  set b := sym.eigenvectorBasis rfl
  have val : ∀ i, sym.eigenvalues rfl i ≤ ν := fun i => eig _ fun z => by
    have m : b i ∈ Module.End.eigenspace (onVec (twice d)) (sym.eigenvalues rfl i) :=
      Module.End.mem_eigenspace_iff.mpr (sym.apply_eigenvectorBasis rfl i)
    rw [eigen_map, z, Submodule.map_bot, Submodule.mem_bot] at m
    exact b.orthonormal.ne_zero i m
  have e1 : ∑ σ, push d f σ ^ 2 = ∑ i, sym.eigenvalues rfl i * inner ℝ (b i) (vec f) ^ 2 := by
    have := twice_adj d f f
    rw [← inner_vec, ← onVec_vec, ← b.sum_inner_mul_inner] at this
    simp only [← sq] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [sym (vec f) (b i), sym.apply_eigenvectorBasis, inner_smul_right, real_inner_comm]
    simp only [RCLike.ofReal_real_eq_id, id_eq]; ring
  have e2 : ∑ σ, f σ ^ 2 = ∑ i, inner ℝ (b i) (vec f) ^ 2 := by
    have := b.sum_sq_norm_inner_right (vec f)
    simp only [Real.norm_eq_abs, sq_abs] at this
    rw [this, ← real_inner_self_eq_norm_sq, inner_vec]
    exact sum_congr rfl fun σ _ => sq _
  rw [e1, e2, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (val i) (sq_nonneg _)

end Shufflemath.HumanTime
