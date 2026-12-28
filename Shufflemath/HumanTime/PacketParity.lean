module

public import Shufflemath.HumanTime.PacketWeight

@[expose] public section

/-!
# The alternating projection of a packet

Averaging against permutation sign changes sign after any odd
translation. Two odd translations therefore replace the original
density by a mixed difference, divided by four.
-/

namespace Shufflemath.HumanTime

open Equiv

variable {N t : ℕ} (ι : Perm (Fin t) →* Perm (Fin N))

noncomputable def parity (x : Perm (Fin t)) : ℝ := (Perm.sign x : ℤ)

lemma parity_mul (x y : Perm (Fin t)) : parity (x*y) = parity x * parity y := by
  simp [parity,Perm.sign_mul]

lemma parity_sq (x : Perm (Fin t)) : parity x ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Perm.sign x) with e | e <;> simp [parity,e]

lemma parity_mean (ht : 2 ≤ t) : avg (parity (t := t)) = 0 := by
  have e : parity = signed (fun _ : Perm (Fin t) => (1:ℝ)) := by
    funext x
    simp [parity,signed_apply]
  rw [e,avg_signed_const ht]

lemma parity_shift (q : Perm (Fin N) → ℝ) (a : Perm (Fin t)) (z : Perm (Fin N)) :
    reorder ι parity (fun p => q (p * ι a)) z = parity a * reorder ι parity q z := by
  unfold reorder
  rw [← avg_mul_right a (fun y => parity y * q (z * ι y)),← avg_mul]
  congr 1
  funext y
  simp only [parity_mul,map_mul,mul_assoc z]
  linear_combination -parity y * q (z * (ι y * ι a)) * parity_sq a

lemma parity_contract (q : Perm (Fin N) → ℝ) :
    size (reorder ι parity q) ^ 2 ≤ size q ^ 2 := by
  rw [size_sq,size_sq]
  refine (avg_le_avg fun z => sq_avg_le (fun x => parity x * q (z * ι x))).trans ?_
  simp only [mul_pow,parity_sq,one_mul]
  rw [avg_comm]
  simp only [avg_mul_right _ (fun p => q p ^ 2),avg_same,le_refl]

/-- A pointwise mixed difference bound implies an L² bound for the
entire alternating projection. Neither translation need be random. -/
theorem parity_difference (q : Perm (Fin N) → ℝ) (a b : Perm (Fin t))
    (ha : parity a = -1) (hb : parity b = -1) (k : ℝ)
    (diff : ∀ p,
      k * |q p - q (p * ι a) - q (p * ι b) + q (p * ι a * ι b)| ≤
        q p + q (p * ι a) + q (p * ι b) + q (p * ι a * ι b))
    (hk : 0 ≤ k) :
    k ^ 2 * size (reorder ι parity q) ^ 2 ≤ size q ^ 2 := by
  let A := fun p => q (p * ι a)
  let B := fun p => q (p * ι b)
  let C := fun p => B (p * ι a)
  let D := fun p => q p - A p - B p + C p
  have e (z) : reorder ι parity D z = 4 * reorder ι parity q z := by
    unfold D
    rw [reorder_add,reorder_sub,reorder_sub]
    change reorder ι parity q z - reorder ι parity A z - reorder ι parity B z +
      reorder ι parity C z = _
    unfold C A
    rw [parity_shift ι B a,parity_shift ι q a]
    unfold B
    rw [parity_shift,ha,hb]
    ring
  have sq (p) : k^2 * D p ^ 2 ≤
      4 * (q p ^ 2 + A p ^ 2 + B p ^ 2 + C p ^ 2) := by
    have d : k * |D p| ≤ q p + A p + B p + C p := diff p
    have h := pow_le_pow_left₀ (mul_nonneg hk (abs_nonneg _)) d 2
    rw [mul_pow,sq_abs] at h
    refine h.trans ?_
    nlinarith [sq_nonneg (q p - A p),sq_nonneg (q p - B p),
      sq_nonneg (q p - C p),sq_nonneg (A p - B p),sq_nonneg (A p - C p),sq_nonneg (B p - C p)]
  have h := avg_le_avg sq
  have c : (avg fun p => C p ^ 2) = avg fun p => B p ^ 2 :=
    avg_mul_right _ (fun z => B z ^ 2)
  simp only [avg_mul,avg_add,c] at h
  unfold A B at h
  rw [avg_mul_right _ (fun z => q z ^ 2),avg_mul_right _ (fun z => q z ^ 2)] at h
  have g := mul_le_mul_of_nonneg_left (parity_contract ι D) (sq_nonneg k)
  rw [size_sq,size_sq] at g
  simp only [e,mul_pow,avg_mul] at g
  rw [size_sq,size_sq]
  linarith

end Shufflemath.HumanTime
