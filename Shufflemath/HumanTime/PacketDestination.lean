module

public import Shufflemath.HumanTime.RemoveParity
public import Shufflemath.HumanTime.ParityFifty

@[expose] public section

/-! # A final destination with an arbitrary incoming weight -/

namespace Shufflemath.HumanTime

open Equiv

variable {N t u : ℕ} {ι : Perm (Fin t) →* Perm (Fin N)}
    {κ : Perm (Fin u) →* Perm (Fin N)} {q : Perm (Fin N) → ℝ} {W Z : ℝ}

/-- Squared norm estimate for one joint packet weight. -/
def PacketEstimate (ι : Perm (Fin t) →* Perm (Fin N)) (κ : Perm (Fin u) →* Perm (Fin N))
    (q : Perm (Fin N) → ℝ) (W Z : ℝ) (w : Perm (Fin u) → Perm (Fin t) → ℝ) : Prop :=
  let m := avg fun x => avg (w x)
  size (packetPair ι κ w q)^2 ≤ m^2 * W + ((avg fun x => size (w x)^2) - m^2) * Z

theorem PacketEstimate.flip (comm : ∀ y x, ι y * κ x = κ x * ι y)
    {w : Perm (Fin u) → Perm (Fin t) → ℝ} (h : PacketEstimate ι κ q W Z w) :
    PacketEstimate κ ι q W Z (fun y x => w x y) := by
  unfold PacketEstimate at *
  simp only [size_sq] at *
  rw [packetPair_flip comm,avg_comm w,avg_comm (fun x y => w x y ^ 2)] at h
  exact h

/-- Lift any estimate for weights without signs to all weights. -/
theorem packetPair_all (comm : ∀ y x, ι y * κ x = κ x * ι y)
    (ht : 2 ≤ t) (hu : 2 ≤ u)
    (first : size (reorder ι parity q)^2 ≤ Z) (second : size (reorder κ parity q)^2 ≤ Z)
    (bound : ∀ w, NoPacketSigns w → PacketEstimate ι κ q W Z w)
    (w : Perm (Fin u) → Perm (Fin t) → ℝ) :
    PacketEstimate ι κ q W Z w := by
  let v := fun y x => unsignedRows w x y
  let rev := fun x y => (comm y x).symm
  have h : NoPacketSigns (fun x y => unsignedRows v y x) := by
    exact ⟨unsignedRows_preserves v (unsignedRows_sign w),unsignedRows_sign v⟩
  have b := (bound _ h).flip comm
  have e : PacketEstimate κ ι q W Z v := packetPair_restore v rev q hu second b
  exact packetPair_restore w comm q ht first (e.flip rev)

namespace InputPacket

/-- The four rational moments and the curvature test together
provide a bound independent of the incoming weight. -/
theorem Factors.all {s t r K : ℕ} {W Z : ℚ}
    (cert : Factors s t r W Z) (curv : Curvature s r K) (pos : 0 < K)
    (cost : 1 + batchChiSq s r ≤ K^2 * Z)
    (ht : 17 ≤ t) (hu : 17 ≤ s-t) (hs : ∑ i, caps s t i = s)
    (w : Perm (Fin (s-t)) → Perm (Fin t) → ℝ) :
    PacketEstimate (pile hs 0) (pile hs 1) (positions s r) W Z w := by
  have h : size (positions s r)^2 ≤ (K : ℝ)^2 * Z := by
    rw [positions_sq (by omega)]
    have := (Rat.cast_le (K := ℝ)).mpr cost
    push_cast at this
    exact this
  have k : 0 < (K : ℝ)^2 := by positivity
  exact packetPair_all (ι := pile hs 0) (κ := pile hs 1) (embed_comm hs (by omega))
    (by change 2 ≤ t; omega) (by change 2 ≤ s-t; omega)
    (le_of_mul_le_mul_left ((curv.first (by omega) (by omega) hs).trans h) k)
    (le_of_mul_le_mul_left ((curv.last (by omega) (by omega) hs).trans h) k)
    (cert.apply ht hu hs) w

/-- Seven GSR passes bound every joint weight, including weights
that distinguish odd from even orders in either packet. -/
theorem destination_seven {s : ℕ} (h : s = 49 ∨ s = 50)
    (hs : ∑ i, caps s 25 i = s) (w : Perm (Fin (s-25)) → Perm (Fin 25) → ℝ) :
    PacketEstimate (pile hs 0) (pile hs 1) (positions s 7) (104/100) (16/1000) w := by
  have c : 1 + batchChiSq s 7 ≤ (15:ℚ)^2 * (16/1000) := by
    rcases h with rfl | rfl
    · linarith only [chi.2]
    · linarith only [chi.1]
  have e := (factors_seven h).all (curvature_seven h) (by decide) (by simpa using c)
    (by decide) (by omega) hs w
  push_cast at e
  exact e

end InputPacket

end Shufflemath.HumanTime
