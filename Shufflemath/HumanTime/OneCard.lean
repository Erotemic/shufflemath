module

public import Shufflemath.HumanTime.BigSpaces
public import Shufflemath.HumanTime.Modes
public import Shufflemath.HumanTime.Squares
public import Shufflemath.HumanTime.Tables

@[expose] public section

/-!
# The part of a statistic that one card at a time explains

Every statistic of mean 0 is a sum of functions of one card and a `Flat` rest, at right angles (`split_one`).  A space closed under renaming the
cards is flat if it has no statistic of a single card (`flat_of_no_card`).
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ}

/-! ### Means and sizes -/

/-- Root mean square. -/
noncomputable def size {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := √(avg fun x => f x ^ 2)

section Size

variable {α : Type*} [Fintype α]

lemma mean_sq_nonneg (f : α → ℝ) : 0 ≤ avg fun x => f x ^ 2 := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma size_nonneg (f : α → ℝ) : 0 ≤ size f := Real.sqrt_nonneg _

lemma size_sq (f : α → ℝ) : size f ^ 2 = avg fun x => f x ^ 2 := Real.sq_sqrt (mean_sq_nonneg f)

lemma size_le {f : α → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : (avg fun x => f x ^ 2) ≤ b ^ 2) : size f ≤ b := Real.sqrt_le_iff.mpr ⟨hb, h⟩

/-- Cauchy and Schwarz. -/
lemma avg_mul_le (f g : α → ℝ) : |avg fun x => f x * g x| ≤ size f * size g := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (size_nonneg f) (size_nonneg g))
  rw [mul_pow, size_sq, size_sq]
  simp only [avg]
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

lemma sum_mul_le (f g : α → ℝ) : |∑ x, f x * g x| ≤ √(∑ x, f x ^ 2) * √(∑ x, g x ^ 2) := by
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)

end Size

/-! ### Two places of a random order -/

/-- Two places hold every pair of cards equally often. -/
lemma avg_pair {x y : Fin N} (ne : x ≠ y) (F : Fin N → Fin N → ℝ) :
    (avg fun σ : Perm (Fin N) => F (σ x) (σ y)) = (∑ a, ∑ b, if a = b then 0 else F a b) / (N * (N - 1)) := by
  let k : Fin N → Fin N → ℝ := fun a b => avg fun σ : Perm (Fin N) => if σ x = a ∧ σ y = b then 1 else 0
  have expand : ∀ F : Fin N → Fin N → ℝ, (avg fun σ : Perm (Fin N) => F (σ x) (σ y)) = ∑ a, ∑ b, F a b * k a b := fun F => by
    simp only [k, ← avg_mul, ← avg_fintype_sum]
    refine congrArg avg (funext fun σ => ?_)
    rw [sum_eq_single (σ x) (fun a _ h => sum_eq_zero fun b _ => by simp [h.symm]) (by simp),
      sum_eq_single (σ y) (fun b _ h => by simp [h.symm]) (by simp)]
    simp
  have diag : ∀ a, k a a = 0 := fun a => by
    have : ∀ σ : Perm (Fin N), ¬(σ x = a ∧ σ y = a) := fun σ h => ne (σ.injective (h.1.trans h.2.symm))
    simp only [k, this, ite_false]; simp [avg]
  have same : ∀ a b a' b', a ≠ b → a' ≠ b' → k a b = k a' b' := fun a b a' b' h h' => by
    let π : Perm (Fin N) := swap (swap a a' b) b' * swap a a'
    have c : swap a a' b ≠ a' := fun e => h (by
      have := congrArg (swap a a') e; rw [swap_apply_right] at this; simpa using this.symm)
    have pa : π a = a' := by simp only [π, Perm.mul_apply, swap_apply_left]; exact swap_apply_of_ne_of_ne c.symm h'
    have pb : π b = b' := by simp only [π, Perm.mul_apply, swap_apply_left]
    simp only [k]
    rw [← avg_mul_left π fun σ : Perm (Fin N) => if σ x = a' ∧ σ y = b' then (1 : ℝ) else 0]
    refine congrArg avg (funext fun σ => ?_)
    simp only [Perm.mul_apply, ← pa, ← pb, EmbeddingLike.apply_eq_iff_eq]
  have form : ∀ F : Fin N → Fin N → ℝ, (avg fun σ : Perm (Fin N) => F (σ x) (σ y)) = (∑ a, ∑ b, if a = b then 0 else F a b) * k x y := fun F => by
    rw [expand, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    split_ifs with e
    · rw [e, diag]; simp
    · rw [same a b x y e ne]
  have total := form fun _ _ => 1
  have cnt : (∑ a : Fin N, ∑ b : Fin N, if a = b then (0 : ℝ) else 1) = N * (N - 1) := by
    have : ∀ a : Fin N, (∑ b : Fin N, if a = b then (0 : ℝ) else 1) = N - 1 := fun a => by
      have : ∀ b : Fin N, (if a = b then (0 : ℝ) else 1) = 1 - if a = b then 1 else 0 := fun b => by split_ifs <;> simp
      simp [this]
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [avg_const, cnt] at total
  rw [form, eq_div_iff (left_ne_zero_of_mul (total ▸ one_ne_zero)), mul_assoc, mul_comm (k x y), ← total, mul_one]

lemma avg_one (x : Fin N) (g : Fin N → ℝ) : (avg fun σ : Perm (Fin N) => g (σ x)) = (∑ a, g a) / N := by
  have := sum_place x g
  have s0 : (0 : ℝ) < N := by exact_mod_cast x.pos
  rw [avg, div_eq_div_iff (by positivity) s0.ne']; linarith

/-! ### The part that adds up functions of one card -/

/-- No function of one card has a share in `f`. -/
def Flat (f : Perm (Fin N) → ℝ) : Prop := ∀ x c, (avg fun σ => if σ x = c then f σ else 0) = 0

lemma Flat.orth {f : Perm (Fin N) → ℝ} (hf : Flat f) (h : Fin N → Fin N → ℝ) : (avg fun σ => (∑ x, h x (σ x)) * f σ) = 0 := by
  have e : ∀ σ : Perm (Fin N), (∑ x, h x (σ x)) * f σ = ∑ x, ∑ c, h x c * if σ x = c then f σ else 0 := fun σ => by
    rw [sum_mul]; exact sum_congr rfl fun x _ => by simp
  simp only [e, avg_fintype_sum, avg_mul, hf _ _, mul_zero, sum_const_zero]

/-- **Every statistic of mean 0 is a sum of functions of one card and a flat rest.** -/
theorem split_one (hN : 2 ≤ N) {f : Perm (Fin N) → ℝ} (h0 : avg f = 0) : ∃ (h : Fin N → Fin N → ℝ) (g : Perm (Fin N) → ℝ),
    (∀ σ, f σ = ∑ x, h x (σ x) + g σ) ∧ Flat g ∧ (∀ x, ∑ c, h x c = 0) ∧ (∀ x c, h x c = (N - 1) * avg fun σ => if σ x = c then f σ else 0) ∧
      (∑ x, ∑ c, h x c ^ 2) + (N - 1) * size g ^ 2 = (N - 1) * size f ^ 2 := by
  have n0 : (N : ℝ) ≠ 0 := by positivity
  have n1 : (N : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                  linarith
  let m : Fin N → Fin N → ℝ := fun x c => avg fun σ : Perm (Fin N) => if σ x = c then f σ else 0
  have row : ∀ x, ∑ c, m x c = 0 := fun x => by simp only [m, ← avg_fintype_sum]; simpa using h0
  have col : ∀ c, ∑ x, m x c = 0 := fun c => by
    simp only [m, ← avg_fintype_sum]
    refine (congrArg avg (funext fun σ : Perm (Fin N) => ?_)).trans h0
    rw [sum_eq_single (σ.symm c) (fun x _ h => ite_eq_right fun e => h (by rw [← e, symm_apply_apply])) (by simp)]
    simp
  let h : Fin N → Fin N → ℝ := fun x c => (N - 1) * m x c
  let f₁ : Perm (Fin N) → ℝ := fun σ => ∑ x, h x (σ x)
  -- `f₁` has the same shares as `f`
  have share : ∀ x c, (avg fun σ => if σ x = c then f₁ σ else 0) = m x c := fun a c => by
    have e : ∀ σ : Perm (Fin N), (if σ a = c then f₁ σ else 0) = ∑ x, if σ a = c then h x (σ x) else 0 := fun σ => by
      split_ifs <;> simp [f₁]
    have at_a : (avg fun σ : Perm (Fin N) => if σ a = c then h a (σ a) else 0) = h a c / N := by
      rw [avg_one a fun b => if b = c then h a b else 0]; simp
    have off : ∀ x, x ≠ a → (avg fun σ : Perm (Fin N) => if σ a = c then h x (σ x) else 0) = -h x c / (N * (N - 1)) := fun x ne => by
      rw [avg_pair ne.symm fun u v => if u = c then h x v else 0]
      congr 1
      rw [sum_eq_single c (fun u _ hu => sum_eq_zero fun v _ => by simp [hu]) (by simp)]
      have : ∀ v, (if c = v then (0 : ℝ) else if c = c then h x v else 0) = h x v - if c = v then h x v else 0 := fun v => by
        split_ifs <;> simp_all
      rw [sum_congr rfl fun v _ => this v, sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _)]
      simp only [h, ← mul_sum, row, mul_zero, zero_sub]
    simp only [e, avg_fintype_sum]
    rw [← add_sum_erase _ _ (mem_univ a), at_a, sum_congr rfl fun x hx => off x (ne_of_mem_erase hx), ← sum_div, sum_neg_distrib]
    have : ∑ x ∈ univ.erase a, h x c = -h a c := by
      have := add_sum_erase univ (fun x => h x c) (mem_univ a)
      simp only [h, ← mul_sum, col, mul_zero] at this ⊢; linarith
    rw [this]; simp only [h]; field_simp; ring
  have flat : Flat fun σ => f σ - f₁ σ := fun x c => by
    have : ∀ σ : Perm (Fin N), (if σ x = c then f σ - f₁ σ else 0) = (if σ x = c then f σ else 0) - if σ x = c then f₁ σ else 0 := fun σ => by
      split_ifs <;> simp
    simp only [this, avg_sub, share]; exact sub_self _
  have self : (avg fun σ => f₁ σ * f₁ σ) = ∑ x, ∑ c, h x c * m x c := by
    have e : ∀ σ : Perm (Fin N), f₁ σ * f₁ σ = ∑ x, ∑ c, h x c * if σ x = c then f₁ σ else 0 := fun σ => by
      conv_lhs => lhs; simp only [f₁]
      rw [sum_mul]; exact sum_congr rfl fun x _ => by simp
    simp only [e, avg_fintype_sum, avg_mul, share]
  refine ⟨h, fun σ => f σ - f₁ σ, fun σ => by simp [f₁], flat, fun x => by simp only [h, ← mul_sum, row, mul_zero], fun _ _ => rfl, ?_⟩
  have cross := flat.orth h
  have e : ∀ σ, f σ ^ 2 = f₁ σ * f₁ σ + 2 * (f₁ σ * (f σ - f₁ σ)) + (f σ - f₁ σ) ^ 2 := fun σ => by ring
  have key : size f ^ 2 = (∑ x, ∑ c, h x c * m x c) + size (fun σ => f σ - f₁ σ) ^ 2 := by
    rw [size_sq, size_sq]
    simp only [e, avg_add, avg_mul, self]
    rw [show (avg fun σ => f₁ σ * (f σ - f₁ σ)) = 0 from cross]; ring
  rw [key, mul_add]
  congr 1
  simp only [mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun c _ => by simp only [h]; ring

/-- Reading the deck in another order keeps a statistic flat. -/
lemma Flat.turn {f : Perm (Fin N) → ℝ} (hf : Flat f) (σ : Perm (Fin N)) : Flat fun q => f (q * σ) := fun x c => by
  refine Eq.trans ?_ (hf (σ⁻¹ x) c)
  rw [← avg_mul_right σ fun q => if q (σ⁻¹ x) = c then f q else 0]
  simp

/-- No statistic of one card, no share of one card. -/
lemma flat_of_no_card {V : Submodule ℝ (Perm (Fin N) → ℝ)} (hV : Renames V) (none : ∀ S : Finset (Fin N), #S ≤ 1 → V ⊓ cleans S = ⊥)
    {f : Perm (Fin N) → ℝ} (hf : f ∈ V) : Flat f := fun x c => by
  classical
  -- the sum over all orders of the other cards sees `x` only
  let P : Finset (Perm (Fin N)) := univ.filter fun π => π x = x
  let g : Perm (Fin N) → ℝ := ∑ π ∈ P, fun σ => f (σ * π)
  have gV : g ∈ V := V.sum_mem fun π _ => hV f hf π
  have gx : g ∈ locals {x} := fun a ha b hb σ => by
    rw [mem_singleton] at ha hb
    simp only [g, Finset.sum_apply]
    refine sum_bij' (fun π _ => swap a b * π) (fun π _ => swap a b * π) ?_ ?_ (fun π _ => by simp [← mul_assoc]) (fun π _ => by simp [← mul_assoc])
      fun π _ => by rw [mul_assoc]
    all_goals
      intro π hπ
      simp only [P, mem_filter, mem_univ, true_and] at hπ ⊢
      rw [Perm.mul_apply, hπ, swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)]
  have g0 : g = 0 := by
    have := clean_span hV {x} ⟨gV, gx⟩
    rw [show (⨆ T ∈ ({x} : Finset (Fin N)).powerset, V ⊓ cleans T) = ⊥ from
      iSup₂_eq_bot.mpr fun T hT => none T ((card_le_card (mem_powerset.mp hT)).trans (card_singleton x).le)] at this
    exact (Submodule.mem_bot ℝ).mp this
  have each : ∀ π ∈ P, (avg fun σ => if σ x = c then f (σ * π) else 0) = avg fun σ => if σ x = c then f σ else 0 := fun π hπ => by
    rw [← avg_mul_right π fun σ => if σ x = c then f σ else 0]
    simp only [Perm.mul_apply, (mem_filter.mp hπ).2]
  have total : ∑ π ∈ P, (avg fun σ => if σ x = c then f (σ * π) else 0) = 0 := by
    have swap : ∑ π ∈ P, (avg fun σ => if σ x = c then f (σ * π) else 0) = avg fun σ => ∑ π ∈ P, if σ x = c then f (σ * π) else 0 := by
      simp only [avg, ← sum_div]; rw [sum_comm]
    rw [swap]
    have : ∀ σ : Perm (Fin N), (∑ π ∈ P, if σ x = c then f (σ * π) else 0) = 0 := fun σ => by
      have := congrFun g0 σ
      simp only [g, Finset.sum_apply, Pi.zero_apply] at this
      split_ifs
      · exact this
      · simp
    simp only [this, avg, sum_const_zero, zero_div]
  rw [sum_congr rfl each, sum_const, nsmul_eq_mul] at total
  exact (mul_eq_zero.mp total).resolve_left (Nat.cast_ne_zero.mpr (card_ne_zero_of_mem (a := 1) (by simp [P])))

end Shufflemath.HumanTime
