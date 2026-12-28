module

public import Shufflemath.HumanTime.DrawOrder
public import Shufflemath.HumanTime.InputJoin
public import Shufflemath.HumanTime.PacketWeight

@[expose] public section

/-! # From four finite sums to the two multipliers for a final pile -/

namespace Shufflemath.HumanTime.InputPacket

open Equiv FiniteDeck

variable {s t r : ℕ} {W Z : ℚ}

/-- Use the first packet for the joint term. It pays to put the larger
packet first. All entries are rational even before rounding. -/
structure Factors (s t r : ℕ) (W Z : ℚ) : Prop where
  constant : joinBound s t r ≤ W
  second : moment s (s-t) r - 1 ≤ Z * (((s-t : ℕ) : ℚ) - 1)
  first : moment s t r - 1 ≤ Z * (t-1)
  joint : 1 + batchChiSq s r - moment s (s-t) r - moment s t r + W ≤ Z * (t-1)

/-- The density in position coordinates. -/
noncomputable def positions (s r : ℕ) (p : Perm (Fin s)) : ℝ := dens s r p⁻¹

lemma positions_sq (hs : 0 < s) (r : ℕ) :
    size (positions s r) ^ 2 = 1 + (batchChiSq s r : ℝ) := by
  change size (fun p => dens s r p⁻¹) ^ 2 = _
  rw [size_inv,size_sq,batchChiSq,← dens_sq hs,avg_center_sq (dens_one s r)]
  ring

theorem Factors.bounds (cert : Factors s t r W Z) (ht : 2 ≤ t) (hu : 2 ≤ s-t)
    (hs : ∑ i, caps s t i = s) :
    size (mixPile (pile hs 1) (mixPile (pile hs 0) (positions s r))) ^ 2 ≤ (W : ℝ) ∧
      packetRate (pile hs 0) (pile hs 1) (positions s r) ≤ (Z : ℝ) := by
  have e : t < s := by omega
  obtain ⟨lo,hi⟩ := mix_both (by omega : 0 < t) e hs r
  have h := hi.trans (Rat.cast_le.mpr cert.constant)
  refine ⟨h,?_⟩
  have a : (0:ℝ) < t-1 := sub_pos.mpr (by exact_mod_cast (show 1 < t by omega))
  have b : (0:ℝ) < ((s-t : ℕ) : ℝ)-1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < s-t by omega))
  have one := (Rat.cast_le (K := ℝ)).mpr cert.first
  have two := (Rat.cast_le (K := ℝ)).mpr cert.second
  have both := (Rat.cast_le (K := ℝ)).mpr cert.joint
  push_cast at one two both
  unfold packetRate
  dsimp only
  rw [positions_sq (by omega)]
  unfold positions
  rw [mix_first e.le hs r,mix_last e.le hs r]
  change max ((_ - _) / (((s-t : ℕ) : ℝ)-1))
    (max ((_ - _) / ((t : ℝ)-1)) (_ / ((t : ℝ)-1))) ≤ _
  rw [max_le_iff,max_le_iff,div_le_iff₀ b,div_le_iff₀ a,div_le_iff₀ a]
  exact ⟨(sub_le_sub_left lo _).trans two,(sub_le_sub_left lo _).trans one,
    (add_le_add_right h _).trans both⟩

/-- A one-destination estimate. The only condition on the joint
weight is the vanishing sign on each packet, with the other held fixed. -/
theorem Factors.apply (cert : Factors s t r W Z) (ht : 17 ≤ t) (hu : 17 ≤ s-t)
    (hs : ∑ i, caps s t i = s) (w : Perm (Fin (s-t)) → Perm (Fin t) → ℝ)
    (sign : NoPacketSigns w) :
    let m := avg fun x => avg (w x)
    size (packetPair (pile hs 0) (pile hs 1) w (positions s r)) ^ 2 ≤
      m ^ 2 * (W : ℝ) + ((avg fun x => size (w x) ^ 2) - m ^ 2) * (Z : ℝ) := by
  obtain ⟨c,z⟩ := cert.bounds (by omega) (by omega) hs
  have comm : ∀ y x, pile hs 0 y * pile hs 1 x = pile hs 1 x * pile hs 0 y :=
    embed_comm hs (by omega)
  refine (packet_weight_le comm ht hu w sign (positions s r)).trans
    (add_le_add (mul_le_mul_of_nonneg_left c (sq_nonneg _))
      (mul_le_mul_of_nonneg_left z (sub_nonneg.mpr ?_)))
  exact (sq_avg_le _).trans (avg_le_avg fun x => by rw [size_sq]; exact sq_avg_le (w x))

end Shufflemath.HumanTime.InputPacket
