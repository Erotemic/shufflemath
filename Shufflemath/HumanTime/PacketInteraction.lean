module

public import Shufflemath.HumanTime.PacketOperator
public import Shufflemath.HumanTime.ThreePhases

@[expose] public section

/-!
# The part involving both packets

Take the larger packet as the inner index. For an order error that
averages to zero in each index, subtract both single-packet averages
of the final density. Orthogonality gives an exact expression for the
energy remaining before applying the one-packet convolution bound.
-/

namespace Shufflemath.HumanTime

open Equiv

variable {N t u : ℕ}
variable (ι : Perm (Fin t) →* Perm (Fin N)) (κ : Perm (Fin u) →* Perm (Fin N))

/-- The part lost by averaging either packet. -/
noncomputable def packetInteraction (q : Perm (Fin N) → ℝ) : Perm (Fin N) → ℝ :=
  let r := fun z => q z - mixPile κ q z
  fun z => r z - mixPile ι r z

variable {ι κ}

theorem packetInteraction_sq (comm : ∀ y x, ι y * κ x = κ x * ι y)
    (q : Perm (Fin N) → ℝ) :
    size (packetInteraction ι κ q) ^ 2 =
      size q ^ 2 - size (mixPile ι q) ^ 2 - size (mixPile κ q) ^ 2 +
        size (mixPile κ (mixPile ι q)) ^ 2 := by
  let r := fun z => q z - mixPile κ q z
  have eq : mixPile ι r = fun z => mixPile ι q z - mixPile κ (mixPile ι q) z := by
    unfold r mixPile
    rw [reorder_sub, reorder_comm comm]
  have e := size_even (ι := ι) r
  nth_rw 1 [eq] at e
  change size r ^ 2 = _ + size (packetInteraction ι κ q) ^ 2 at e
  have k : size q ^ 2 = size (mixPile κ q) ^ 2 + size r ^ 2 := size_even q
  linarith [size_even (ι := κ) (mixPile ι q)]

/-- A joint packet error acting on a full-pile density in inverse coordinates. -/
noncomputable def packetPair (ι : Perm (Fin t) →* Perm (Fin N))
    (κ : Perm (Fin u) →* Perm (Fin N)) (w : Perm (Fin u) → Perm (Fin t) → ℝ)
    (q : Perm (Fin N) → ℝ) (z : Perm (Fin N)) : ℝ :=
  avg fun x => avg fun y => w x y * q (z * κ x * ι y)

variable {w : Perm (Fin u) → Perm (Fin t) → ℝ}

/-- Separate centering removes both packet averages. -/
theorem packetPair_center (comm : ∀ y x, ι y * κ x = κ x * ι y)
    (row : ∀ x, avg (w x) = 0) (col : ∀ y, (avg fun x => w x y) = 0)
    (q : Perm (Fin N) → ℝ) :
    packetPair ι κ w (packetInteraction ι κ q) = packetPair ι κ w q := by
  have right (f : Perm (Fin N) → ℝ) (z : Perm (Fin N)) :
      packetPair ι κ w (mixPile ι f) z = 0 := by
    simp only [packetPair, even_turn, mul_comm (w _ _), avg_mul, row, mul_zero, avg_same]
  have left (z : Perm (Fin N)) : packetPair ι κ w (mixPile κ q) z = 0 := by
    unfold packetPair
    rw [avg_comm]
    have turn (x y) : mixPile κ q (z * κ x * ι y) = mixPile κ q (z * ι y) := by
      rw [mul_assoc, ← comm, ← mul_assoc, even_turn]
    simp only [turn, mul_comm (w _ _), avg_mul, col, mul_zero, avg_same]
  have sub (f g : Perm (Fin N) → ℝ) (z : Perm (Fin N)) :
      packetPair ι κ w (fun a => f a - g a) z = packetPair ι κ w f z - packetPair ι κ w g z := by
    simp only [packetPair, mul_sub, avg_sub]
  funext z
  simp only [packetInteraction, sub, left, right, sub_zero]

/-- A squared norm bound for the part involving both packets, using
the dimension of the inner packet. Only its sign projection is needed. -/
theorem packetPair_sq (comm : ∀ y x, ι y * κ x = κ x * ι y)
    (ht : 17 ≤ t) (row : ∀ x, avg (w x) = 0) (col : ∀ y, (avg fun x => w x y) = 0)
    (parity : ∀ x, avg (signed (w x)) = 0) (q : Perm (Fin N) → ℝ) :
    size (packetPair ι κ w q) ^ 2 ≤
      (avg fun x => size (w x) ^ 2) *
        ((size q ^ 2 - size (mixPile ι q) ^ 2 - size (mixPile κ q) ^ 2 +
           size (mixPile κ (mixPile ι q)) ^ 2) / (t-1)) := by
  rw [← packetPair_center comm row col q, ← packetInteraction_sq comm q]
  let r := packetInteraction ι κ q
  have op := packet_operator_avg ι (fun x => (κ x)⁻¹) ht w row parity (fun z => r z⁻¹)
  rw [size_inv] at op
  rw [← size_inv (packetPair ι κ w r)]
  simpa only [packetPair, mul_inv_rev, inv_inv] using op

end Shufflemath.HumanTime
