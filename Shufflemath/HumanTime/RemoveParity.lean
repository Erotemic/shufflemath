module

public import Shufflemath.HumanTime.PacketParity

@[expose] public section

/-! # Orthogonal removal of a packet sign at the input and output -/

namespace Shufflemath.HumanTime

open Equiv

variable {N t u : ℕ} {ι : Perm (Fin t) →* Perm (Fin N)}
    {κ : Perm (Fin u) →* Perm (Fin N)}

lemma parity_turn (f : Perm (Fin N) → ℝ) (z : Perm (Fin N)) (a : Perm (Fin t)) :
    reorder ι parity f (z * ι a) = parity a * reorder ι parity f z := by
  unfold reorder
  rw [← avg_mul_left a (fun y => parity y * f (z * ι y)),← avg_mul]
  congr 1
  funext y
  simp only [parity_mul,map_mul,mul_assoc z]
  linear_combination -parity y * f (z * (ι a * ι y)) * parity_sq a

/-- The energy lost on removing the sign is exactly the energy in
the sign projection. -/
lemma size_parity (f : Perm (Fin N) → ℝ) :
    size f ^ 2 = size (reorder ι parity f) ^ 2 +
      size (fun z => f z - reorder ι parity f z) ^ 2 := by
  let g := reorder ι parity f
  have shift (a : Perm (Fin t)) :
      (avg fun z => g z * f z) = avg fun z => g z * (parity a * f (z * ι a)) := by
    rw [← avg_mul_right (ι a)]
    congr 1
    funext z
    unfold g
    rw [parity_turn]
    ring
  have eq : (avg fun z => g z * f z) = avg fun z => g z ^ 2 := by
    have h := avg_same (α := Perm (Fin t)) (avg fun z => g z * f z)
    rw [← h]
    conv_lhs =>
      arg 1
      ext a
      rw [shift a]
    rw [avg_comm]
    simp only [avg_mul,sq]
    rfl
  have e (z) : (f z - g z) ^ 2 = f z ^ 2 - 2 * (g z * f z) + g z ^ 2 := by ring
  change size f ^ 2 = size g ^ 2 + size (fun z => f z - g z) ^ 2
  simp only [size_sq,e,avg_add,avg_sub,avg_mul,eq]
  ring

/-- Remove the sign along the inner packet, for each fixed outer order. -/
noncomputable def unsignedRows (w : Perm (Fin u) → Perm (Fin t) → ℝ)
    (x : Perm (Fin u)) (y : Perm (Fin t)) : ℝ :=
  w x y - avg (signed (w x)) * parity y

variable (w : Perm (Fin u) → Perm (Fin t) → ℝ)

lemma unsignedRows_mean (ht : 2 ≤ t) (x) : avg (unsignedRows w x) = avg (w x) := by
  unfold unsignedRows
  simp only [avg_sub,avg_mul,parity_mean ht,mul_zero,sub_zero]

lemma unsignedRows_sign (x) : avg (signed (unsignedRows w x)) = 0 := by
  have e (y) : signed (unsignedRows w x) y = signed (w x) y - avg (signed (w x)) := by
    change parity y * (w x y - _ * parity y) = parity y * w x y - _
    linear_combination -avg (signed (w x)) * parity_sq y
  rw [show signed (unsignedRows w x) = _ from funext e,avg_sub,avg_same,sub_self]

lemma unsignedRows_preserves (h : ∀ y, avg (signed fun x => w x y) = 0) (y) :
    avg (signed fun x => unsignedRows w x y) = 0 := by
  have e : (avg fun x => parity x * avg (signed (w x))) = 0 := by
    have f (x) : parity x * avg (signed (w x)) =
        avg fun z => parity z * signed (fun a => w a z) x := by
      rw [← avg_mul]
      congr 1
      funext z
      change parity x * (parity z * w x z) = parity z * (parity x * w x z)
      ring
    simp only [f]
    rw [avg_comm]
    simp only [avg_mul,h,mul_zero,avg_same]
  have eq (x) : signed (fun a => unsignedRows w a y) x =
      signed (fun a => w a y) x - parity y * (parity x * avg (signed (w x))) := by
    simp only [signed_apply,unsignedRows,parity]
    ring
  rw [show signed (fun a => unsignedRows w a y) = _ from funext eq,avg_sub,
    h,avg_mul,e,mul_zero,sub_zero]

lemma unsignedRows_sq (x) :
    size (unsignedRows w x)^2 = size (w x)^2 - avg (signed (w x))^2 := by
  let c := avg (signed (w x))
  have e (y) : unsignedRows w x y ^ 2 = w x y ^ 2 - (2*c) * signed (w x) y + c^2 := by
    change (w x y - c * parity y)^2 = _ - (2*c) * (parity y * w x y) + c^2
    linear_combination c^2 * parity_sq y
  simp only [size_sq,e,avg_add,avg_sub,avg_mul,avg_same,c]
  ring

/-- Signed averaging commutes with the joint packet operator. -/
lemma packetPair_parity (comm : ∀ y x, ι y * κ x = κ x * ι y)
    (q : Perm (Fin N) → ℝ) :
    reorder ι parity (packetPair ι κ w q) =
      reorder κ (fun x => avg (signed (w x))) (reorder ι parity q) := by
  funext z
  have single (x y) :
      (avg fun a => parity a * (w x y * q (z * ι a * κ x * ι y))) =
        reorder ι parity q (z * κ x) * signed (w x) y := by
    have eq (a) : z * ι a * κ x = z * κ x * ι a := by rw [mul_assoc,comm,← mul_assoc]
    simp only [eq,← mul_assoc (parity _),mul_comm (parity _) (w _ _),mul_assoc (w _ _),
      avg_mul]
    change w x y * reorder ι parity (fun p => q (p * ι y)) (z * κ x) =
      _ * (parity y * w x y)
    rw [parity_shift]
    ring
  change (avg fun a => parity a * avg fun x => avg fun y => w x y * q (z * ι a * κ x * ι y)) = _
  simp only [← avg_mul]
  rw [avg_comm]
  refine congrArg avg (funext fun x => ?_)
  rw [avg_comm]
  simp only [single,avg_mul,mul_comm (avg (signed (w x)))]

lemma packetPair_unsignedRows (comm : ∀ y x, ι y * κ x = κ x * ι y)
    (q : Perm (Fin N) → ℝ) :
    packetPair ι κ (unsignedRows w) q =
      fun z => packetPair ι κ w q z - reorder ι parity (packetPair ι κ w q) z := by
  rw [packetPair_parity w comm]
  funext z
  simp only [packetPair,unsignedRows,sub_mul,avg_sub,mul_assoc,avg_mul,reorder]

/-- Restoring the omitted sign costs only its own squared norm. -/
theorem packetPair_restore (comm : ∀ y x, ι y * κ x = κ x * ι y)
    (q : Perm (Fin N) → ℝ) {W Z : ℝ} (ht : 2 ≤ t)
    (hs : size (reorder ι parity q)^2 ≤ Z)
    (bound : size (packetPair ι κ (unsignedRows w) q)^2 ≤
      (avg fun x => avg (unsignedRows w x))^2 * W +
      ((avg fun x => size (unsignedRows w x)^2) - (avg fun x => avg (unsignedRows w x))^2) * Z) :
    size (packetPair ι κ w q)^2 ≤ (avg fun x => avg (w x))^2 * W +
      ((avg fun x => size (w x)^2) - (avg fun x => avg (w x))^2) * Z := by
  let f := fun x => avg (signed (w x))
  let g := reorder ι parity q
  have cost : size (reorder κ f g)^2 ≤ size f ^ 2 * Z := by
    rw [size_sq]
    refine (avg_le_avg fun z => avg_cs f (fun x => g (z * κ x))).trans ?_
    rw [avg_mul,avg_comm (fun z x => g (z * κ x) ^ 2)]
    simp only [avg_mul_right _ (fun z => g z ^ 2),avg_same,← size_sq]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  simp only [unsignedRows_mean w ht,unsignedRows_sq,avg_sub] at bound
  rw [size_parity (ι := ι),← packetPair_unsignedRows w comm,packetPair_parity w comm]
  refine (add_le_add cost bound).trans_eq ?_
  rw [size_sq f]
  unfold f
  ring

end Shufflemath.HumanTime
