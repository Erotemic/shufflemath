module

public import Shufflemath.HumanTime.PacketBlocks

@[expose] public section

/-! # Apply the four-component estimate directly to a joint weight -/

namespace Shufflemath.HumanTime

open Equiv

variable {N t u : ℕ} {ι : Perm (Fin t) →* Perm (Fin N)} {κ : Perm (Fin u) →* Perm (Fin N)}

lemma avg_signed_const (ht : 2 ≤ t) (c : ℝ) :
    avg (signed fun _ : Perm (Fin t) => c) = 0 := by
  let f := signed fun _ : Perm (Fin t) => c
  let a : Fin t := ⟨0,by omega⟩
  let b : Fin t := ⟨1,by omega⟩
  have ab : a ≠ b := by simp [a,b,Fin.ext_iff]
  have e (x) : f (swap a b * x) = -f x := by
    simp [f,signed_apply,Perm.sign_mul,Perm.sign_swap ab]
  have h := avg_mul_left (swap a b) f
  simp only [e,avg_neg] at h
  change avg f = 0
  linarith

lemma avg_signed_avg {α : Type*} [Fintype α] (w : α → Perm (Fin t) → ℝ) :
    avg (signed fun y => avg fun x => w x y) = avg fun x => avg (signed (w x)) := by
  rw [avg_comm (fun x y => signed (w x) y)]
  congr 1
  funext y
  simp only [signed_apply,avg_mul]

/-- The sign coefficient vanishes on every slice of each packet. -/
def NoPacketSigns (w : Perm (Fin u) → Perm (Fin t) → ℝ) : Prop :=
  (∀ x, avg (signed (w x)) = 0) ∧ (∀ y, avg (signed fun x => w x y) = 0)

/-- Subtract the two marginal means. The inner sign vanishes on the
interaction, and the two marginal weights still have zero sign. -/
theorem packet_weight_le (comm : ∀ y x, ι y * κ x = κ x * ι y)
    (ht : 17 ≤ t) (hu : 17 ≤ u) (w : Perm (Fin u) → Perm (Fin t) → ℝ)
    (sign : NoPacketSigns w) (q : Perm (Fin N) → ℝ) :
    let m := avg fun x => avg (w x)
    size (packetPair ι κ w q) ^ 2 ≤
      m ^ 2 * size (mixPile κ (mixPile ι q)) ^ 2 +
      ((avg fun x => size (w x) ^ 2) - m ^ 2) * packetRate ι κ q := by
  let m := avg fun x => avg (w x)
  let g := fun x => avg (w x) - m
  let f := fun y => (avg fun x => w x y) - m
  let h := fun x y => w x y - (m + g x) - f y
  have hg : avg g = 0 := by simp only [g,avg_sub,avg_same,m,sub_self]
  have hf : avg f = 0 := by
    unfold f
    rw [avg_sub,avg_same,← avg_comm w,sub_self]
  have row (x) : avg (h x) = 0 := by
    simp only [h,avg_sub,avg_same,hf,g]
    ring
  have col (y) : (avg fun x => h x y) = 0 := by
    simp only [h,avg_sub,avg_add,avg_same,hg,f]
    ring
  have sf : avg (signed f) = 0 := by
    unfold f
    change avg (signed ((fun y => avg fun x => w x y) - fun _ => m)) = _
    rw [map_sub,Pi.sub_def,avg_sub,avg_signed_avg w,avg_signed_const (by omega)]
    simp only [sign.1,avg_same,sub_zero]
  have sg : avg (signed g) = 0 := by
    change avg (signed ((fun x => avg fun y => w x y) - fun _ => m)) = _
    rw [map_sub,Pi.sub_def,avg_sub,avg_signed_avg (fun y x => w x y),avg_signed_const (by omega)]
    simp only [sign.2,avg_same,sub_zero]
  have sh (x) : avg (signed (h x)) = 0 := by
    change avg (signed (w x - (fun _ => m + g x) - f)) = _
    rw [map_sub,map_sub,Pi.sub_def,Pi.sub_def,avg_sub,avg_sub,sign.1,sf,
      avg_signed_const (by omega),sub_zero,sub_zero]
  have e : (fun x y => m + g x + (f y + h x y)) = w := by
    funext x y
    unfold h
    ring
  have b := packet_blocks_le comm ht hu m hf hg row col sf sg sh q
  have ex (x) : (fun y => m + g x + (f y + h x y)) = w x := congrFun e x
  rw [e] at b
  simp only [ex] at b
  exact b

end Shufflemath.HumanTime
