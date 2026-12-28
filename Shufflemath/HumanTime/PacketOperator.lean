module

public import Shufflemath.HumanTime.PacketDimension
public import Shufflemath.HumanTime.ByDegree

@[expose] public section

/-!
# Convolution by the order error in an incoming packet

A centered packet weight orthogonal to sign costs at most its second
moment divided by s−1 in squared operator norm. The other function can
live on a larger deck and need not be centered.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {s N : ℕ} {d : Perm (Fin s) → ℝ}

/-- The entire one-card share fits inside the second moment. -/
theorem cardKernel_sq_le (hs : 2 ≤ s) (h : avg d = 0) :
    ∑ y, ∑ x, cardKernel d y x ^ 2 ≤ size d ^ 2 / (s-1) := by
  have pos : 0 < (s : ℝ)-1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  obtain ⟨_, g, _, _, _, share, eq⟩ := split_one hs h
  simp only [share, mul_pow, ← mul_sum] at eq
  rw [le_div_iff₀ pos, mul_comm]
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc, ← sq]
  unfold cardKernel
  exact (le_add_of_nonneg_right (mul_nonneg pos.le (sq_nonneg (size g)))).trans_eq eq

/-- An arbitrary convolution kernel on a packet, away from the constant and sign. -/
theorem packet_push_sq (hs : 17 ≤ s) (h : avg d = 0) (parity : avg (signed d) = 0)
    (g : Perm (Fin s) → ℝ) :
    ∑ σ, push d g σ ^ 2 ≤ size d ^ 2 / (s-1) * ∑ σ, g σ ^ 2 := by
  have pos : 0 < (s : ℝ)-1 := by
    have : (17 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have many := Nat.sqrt_mul_sqrt_lt_succ (s-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at many
  have room := roomy_linear hs
  rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at room
  refine push_sq_le (by omega) h room many pos (cardKernel_sq_le (by omega) h) ?_ ?_ g
  · have eq : size (signed d) = size d := by
      unfold size
      refine congrArg Real.sqrt (congrArg avg (funext fun q => ?_))
      rcases Int.units_eq_one_or (Perm.sign q) with e | e <;> simp [signed_apply, e]
    have sign := cardKernel_sq_le (by omega) parity
    rw [eq] at sign
    exact sign
  · rw [div_mul_cancel₀ _ pos.ne', size_sq]
    exact sub_le_self _ (mul_nonneg pos.le (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _))

/-- Transport a packet weight through any subsequent full-pile density.
The map `ι` describes the packet's action on the larger pile. -/
theorem packet_operator (ι : Perm (Fin s) →* Perm (Fin N))
    (hs : 17 ≤ s) (h : avg d = 0) (parity : avg (signed d) = 0)
    (q : Perm (Fin N) → ℝ) :
    size (fun z => avg fun y => d y * q ((ι y)⁻¹ * z)) ^ 2 ≤
      size d ^ 2 / (s-1) * size q ^ 2 := by
  have pos : 0 < (s : ℝ)-1 := by
    have : (17 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  let ν := size d ^ 2 / (s-1)
  have ν0 : 0 ≤ ν := div_nonneg (sq_nonneg _) pos.le
  have inner : ∀ f, ∑ y, push d f y ^ 2 ≤ Real.sqrt ν ^ 2 * ∑ y, f y ^ 2 := by
    rw [Real.sq_sqrt ν0]
    exact packet_push_sq hs h parity
  have bound := pow_le_pow_left₀ (size_nonneg _)
    (size_reorder (ι := ι) (Real.sqrt_nonneg ν) inner fun z => q z⁻¹) 2
  rw [mul_pow, Real.sq_sqrt ν0, size_sq, size_sq] at bound
  rw [size_sq, size_sq q, ← avg_equiv (Equiv.inv _) (fun z =>
    (avg fun y => d y * q ((ι y)⁻¹ * z)) ^ 2)]
  simp only [reorder, mul_inv_rev, Equiv.inv_apply] at bound ⊢
  rw [show (avg fun z => q z⁻¹ ^ 2) = avg fun z => q z ^ 2 from
    avg_equiv (Equiv.inv _) fun z => q z ^ 2] at bound
  exact bound

/-- Average over a second packet (or any family of translations).
We need only that each slice in the first packet has zero mean and sign. -/
theorem packet_operator_avg {α : Type*} [Fintype α] [Nonempty α]
    (ι : Perm (Fin s) →* Perm (Fin N)) (τ : α → Perm (Fin N))
    (hs : 17 ≤ s) (w : α → Perm (Fin s) → ℝ)
    (h : ∀ x, avg (w x) = 0) (parity : ∀ x, avg (signed (w x)) = 0)
    (q : Perm (Fin N) → ℝ) :
    size (fun z => avg fun x => avg fun y => w x y * q ((ι y)⁻¹ * (τ x * z))) ^ 2 ≤
      (avg fun x => size (w x) ^ 2) * (size q ^ 2 / (s-1)) := by
  let g (x : α) (z : Perm (Fin N)) := avg fun y => w x y * q ((ι y)⁻¹ * z)
  rw [size_sq]
  refine (avg_le_avg fun z => sq_avg_le (fun x => g x (τ x * z))).trans ?_
  rw [avg_comm, mul_comm, ← avg_mul]
  refine avg_le_avg fun x => ?_
  have shift : (avg fun z => g x (τ x * z) ^ 2) = size (g x) ^ 2 := by
    rw [size_sq]
    exact avg_equiv (Equiv.mulLeft (τ x)) fun z => g x z ^ 2
  rw [shift]
  exact (packet_operator ι hs (h x) (parity x) q).trans_eq (by ring)

end Shufflemath.HumanTime
