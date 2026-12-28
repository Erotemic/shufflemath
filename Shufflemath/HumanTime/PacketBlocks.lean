module

public import Shufflemath.HumanTime.PacketInteraction

@[expose] public section

/-!
# Orthogonal contributions of two incoming packets

There are four parts of an order weight, its mean, its variation on
either packet alone, and what remains after subtracting those three.
Only the final density and its packet averages enter the multipliers.
-/

namespace Shufflemath.HumanTime

open Equiv

variable {N t u : ℕ} {ι : Perm (Fin t) →* Perm (Fin N)} {κ : Perm (Fin u) →* Perm (Fin N)}
  {f : Perm (Fin t) → ℝ} {g : Perm (Fin u) → ℝ}
  {w : Perm (Fin u) → Perm (Fin t) → ℝ}

theorem packetPair_flip (comm : ∀ y x, ι y * κ x = κ x * ι y)
    (w : Perm (Fin u) → Perm (Fin t) → ℝ) (q : Perm (Fin N) → ℝ) :
    packetPair ι κ w q = packetPair κ ι (fun y x => w x y) q := by
  funext z
  unfold packetPair
  rw [avg_comm]
  simp only [mul_assoc, comm]

private lemma pair_zero (comm : ∀ y x, ι y * κ x = κ x * ι y)
    (row : ∀ x, avg (w x) = 0) (q : Perm (Fin N) → ℝ) (z : Perm (Fin N)) :
    mixPile ι (packetPair ι κ w q) z = 0 := by
  have e (z : Perm (Fin N)) :
      packetPair ι κ w q z = avg fun x => reorder ι (w x) q (z * κ x) := rfl
  unfold mixPile
  rw [reorder]
  simp only [one_mul, e]
  rw [avg_comm]
  have single (x : Perm (Fin u)) :
      (avg fun y => reorder ι (w x) q (z * ι y * κ x)) = 0 := by
    simp only [show ∀ y, z * ι y * κ x = z * κ x * ι y from fun y => by rw [mul_assoc, comm, ← mul_assoc]]
    have := even_reorder (ι := ι) (w x) q (z * κ x)
    rw [row, zero_mul] at this
    simpa only [reorder, one_mul] using this
  simp only [single, avg_same]

private lemma mix_add (a b : Perm (Fin N) → ℝ) (z : Perm (Fin N)) :
    mixPile ι (fun p => a p + b p) z = mixPile ι a z + mixPile ι b z :=
  congrFun (reorder_add (fun _ => 1) a b) z

/-- Squared norm of the four output components. -/
theorem packet_blocks_sq (comm : ∀ y x, ι y * κ x = κ x * ι y)
    (mean : ℝ) (hf : avg f = 0) (hg : avg g = 0)
    (row : ∀ x, avg (w x) = 0) (col : ∀ y, (avg fun x => w x y) = 0)
    (q : Perm (Fin N) → ℝ) :
    size (packetPair ι κ (fun x y => mean + g x + (f y + w x y)) q) ^ 2 =
      mean ^ 2 * size (mixPile κ (mixPile ι q)) ^ 2 +
        size (reorder κ g (mixPile ι q)) ^ 2 +
        (size (reorder ι f (mixPile κ q)) ^ 2 + size (packetPair ι κ w q) ^ 2) := by
  let a := fun z => mean * mixPile κ (mixPile ι q) z
  let b := reorder κ g (mixPile ι q)
  let c := reorder ι f (mixPile κ q)
  let d := packetPair ι κ w q
  have eq (z) : packetPair ι κ (fun x y => mean + g x + (f y + w x y)) q z =
      a z + b z + (c z + d z) := by
    have e := congrFun (reorder_comm comm f (fun _ => 1) q) z
    simp only [a, b, c, d, mixPile, e, packetPair, add_mul, reorder, avg_add, avg_mul, one_mul]
  have split₁ : (fun z => a z + b z) = mixPile ι
      (fun z => mean * mixPile κ q z + reorder κ g q z) := by
    funext z
    rw [mix_add]
    have e : mixPile ι (fun p => mean * mixPile κ q p) z = mean * mixPile ι (mixPile κ q) z := by
      simp only [reorder, one_mul, avg_mul]
    rw [e]
    unfold mixPile
    rw [reorder_comm comm, reorder_comm comm]
  have ec : c = mixPile κ (reorder ι f q) := reorder_comm comm _ _ _
  have split₂ : a = mixPile κ (fun z => mean * mixPile ι q z) := by
    funext z
    simp only [a, reorder, one_mul, avg_mul]
  have ea : size a ^ 2 = mean ^ 2 * size (mixPile κ (mixPile ι q)) ^ 2 := by
    simp only [a, size_sq, mul_pow, avg_mul]
  have s₁ := size_split (ι := ι) (g := fun z => c z + d z)
    (fun z => (eq z).trans (congrArg (· + (c z + d z)) (congrFun split₁ z))) fun z => by
      rw [mix_add, show mixPile ι c z = 0 by unfold c; rw [even_reorder, hf, zero_mul]]
      exact zero_add _ |>.trans (pair_zero comm row q z)
  have s₂ := size_split (ι := κ) (h := fun z => a z + b z) (g := b)
    (fun z => congrArg (· + b z) (congrFun split₂ z)) fun z => by
      unfold b
      rw [even_reorder, hg, zero_mul]
  have s₃ := size_split (ι := κ) (h := fun z => c z + d z) (g := d)
    (fun z => congrArg (· + d z) (congrFun ec z)) fun z => by
      unfold d
      rw [packetPair_flip comm]
      exact pair_zero (fun x y => (comm y x).symm) col q z
  rw [← split₁, s₂, s₃, ← split₂, ← ec, ea] at s₁
  exact s₁

private lemma packet_single (ι : Perm (Fin t) →* Perm (Fin N))
    (ht : 17 ≤ t) (hf : avg f = 0) (sign : avg (signed f) = 0)
    (q : Perm (Fin N) → ℝ) :
    size (reorder ι f q) ^ 2 ≤
      size f ^ 2 * ((size q ^ 2 - size (mixPile ι q) ^ 2) / (t-1)) := by
  let r := fun z => q z - mixPile ι q z
  have h : reorder ι f r = reorder ι f q := by
    unfold r
    rw [reorder_sub]
    simp only [reorder_even, hf, zero_mul, sub_zero]
  have e : size q ^ 2 - size (mixPile ι q) ^ 2 = size r ^ 2 :=
    sub_eq_of_eq_add' (size_even q)
  have op := packet_operator ι ht hf sign (fun z => r z⁻¹)
  rw [size_inv] at op
  rw [← h, e, ← size_inv (reorder ι f r)]
  simpa only [reorder, mul_inv_rev, inv_inv, div_mul_eq_mul_div, mul_div_assoc] using op

/-- The energy of a joint packet weight splits into its four contributions. -/
theorem packet_weight_sq (mean : ℝ) (hf : avg f = 0) (hg : avg g = 0)
    (row : ∀ x, avg (w x) = 0) (col : ∀ y, (avg fun x => w x y) = 0) :
    (avg fun x => size (fun y => mean + g x + (f y + w x y)) ^ 2) =
      mean ^ 2 + size g ^ 2 + (size f ^ 2 + avg fun x => size (w x) ^ 2) := by
  have shift {α : Type} [Fintype α] [Nonempty α] (c : ℝ) (a : α → ℝ) (h : avg a = 0) :
      size (fun x => c + a x) ^ 2 = c ^ 2 + size a ^ 2 := by
    have e (x) : (c + a x) ^ 2 = c ^ 2 + a x ^ 2 + (2*c) * a x := by ring
    simp only [size_sq, e, avg_add, avg_same, avg_mul, h, mul_zero, add_zero]
  have center (x) : (avg fun y => f y + w x y) = 0 := by rw [avg_add, hf, row, zero_add]
  have cross : (avg fun x => avg fun y => f y * w x y) = 0 := by
    rw [avg_comm]
    simp only [avg_mul, col, mul_zero, avg_same]
  have first (x) : size (fun y => f y + w x y) ^ 2 =
      size f ^ 2 + size (w x) ^ 2 + 2 * (avg fun y => f y * w x y) := by
    have e (y) : (f y + w x y) ^ 2 = f y ^ 2 + w x y ^ 2 + 2 * (f y * w x y) := by ring
    simp only [size_sq, e, avg_add, avg_mul]
  simp only [shift _ _ (center _), first, avg_add, avg_mul, avg_same, cross, mul_zero, add_zero]
  rw [← size_sq (fun x => mean + g x), shift _ _ hg]

/-- Maximum squared multiplier on the three nonconstant parts.
Choose the larger packet as the inner variable. -/
noncomputable def packetRate (ι : Perm (Fin t) →* Perm (Fin N))
    (κ : Perm (Fin u) →* Perm (Fin N)) (q : Perm (Fin N) → ℝ) : ℝ :=
  let a := size (mixPile ι q) ^ 2
  let b := size (mixPile κ q) ^ 2
  let c := size (mixPile κ (mixPile ι q)) ^ 2
  max ((a-c)/(u-1)) (max ((b-c)/(t-1)) ((size q ^ 2 - a - b + c)/(t-1)))

/-- Recombine both packets after removing their sign terms. The mean
is charged separately and the remaining energy pays the largest of
the three centered multipliers. -/
theorem packet_blocks_le (comm : ∀ y x, ι y * κ x = κ x * ι y)
    (ht : 17 ≤ t) (hu : 17 ≤ u)
    (mean : ℝ) (hf : avg f = 0) (hg : avg g = 0)
    (row : ∀ x, avg (w x) = 0) (col : ∀ y, (avg fun x => w x y) = 0)
    (sf : avg (signed f) = 0) (sg : avg (signed g) = 0)
    (sw : ∀ x, avg (signed (w x)) = 0) (q : Perm (Fin N) → ℝ) :
    size (packetPair ι κ (fun x y => mean + g x + (f y + w x y)) q) ^ 2 ≤
      mean ^ 2 * size (mixPile κ (mixPile ι q)) ^ 2 +
      ((avg fun x => size (fun y => mean + g x + (f y + w x y)) ^ 2) - mean ^ 2) *
        packetRate ι κ q := by
  have first := packet_single ι ht hf sf (mixPile κ q)
  rw [show mixPile ι (mixPile κ q) = mixPile κ (mixPile ι q) from reorder_comm comm _ _ _] at first
  have second := packet_single κ hu hg sg (mixPile ι q)
  have both := packetPair_sq comm ht row col sw q
  rw [packet_blocks_sq comm mean hf hg row col, packet_weight_sq mean hf hg row col,
    add_assoc (mean ^ 2), add_sub_cancel_left, add_mul, add_mul, add_assoc]
  apply add_le_add le_rfl
  apply add_le_add
  · exact second.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
  apply add_le_add
  · exact first.trans (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _))
  exact both.trans (mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans (le_max_right _ _)) (avg_sq_nonneg fun x => size (w x)))

end Shufflemath.HumanTime
