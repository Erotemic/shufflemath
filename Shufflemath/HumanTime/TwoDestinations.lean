module

public import Shufflemath.HumanTime.MomentTensor
public import Shufflemath.HumanTime.PacketDestination

@[expose] public section

/-! # Transport a joint error through the two final destinations -/

namespace Shufflemath.HumanTime.InputPacket

open Equiv Finset FiniteDeck

variable {s t : ℕ}

/-- The lower packet first, so that the upper packet is the inner
variable in the convolution bound. -/
abbrev Orders (s t : ℕ) := Perm (Fin (s-t)) × Perm (Fin t)

/-- Two disjoint packet permutations acting on one pile. -/
noncomputable def act (hs : ∑ i, caps s t i = s) (y : Orders s t) : Perm (Fin s) :=
  pile hs 1 y.1 * pile hs 0 y.2

/-- A fixed pair of packet orders followed by r riffles. The output
z is a position map, so the forward riffle has order (z * act y)⁻¹. -/
noncomputable def finish (hs : ∑ i, caps s t i = s) (r : ℕ)
    (y : Orders s t) (z : Perm (Fin s)) := positions s r (z * act hs y)

theorem finish_bound (hs : ∑ i, caps s t i = s) {r : ℕ} {W Z : ℝ}
    (h : ∀ w, PacketEstimate (pile hs 0) (pile hs 1) (positions s r) W Z w) :
    MomentBound (finish hs r) W Z := by
  intro f
  let w := fun (x : Perm (Fin (s-t))) (y : Perm (Fin t)) => f (x,y)
  have out : transport (finish hs r) f = packetPair (pile hs 0) (pile hs 1) w (positions s r) := by
    funext z
    rw [transport,avg_prod_type]
    simp only [finish,act,← mul_assoc]
    rfl
  have e : size f ^ 2 = avg fun x => size (w x)^2 := by
    simp only [size_sq]
    exact avg_prod_type _
  rw [out,e,avg_prod_type f]
  have algebra (a b : ℝ) : a * W + (b - a) * Z = Z * b + (W-Z) * a := by ring
  exact (h w).trans_eq (algebra _ _)

/-- The final two piles see one weight on four packets. The weight
need not factor, have zero mean, or obey any parity constraint. -/
theorem two_destinations {a b : ℕ} (ha : a = 49 ∨ a = 50) (hb : b = 49 ∨ b = 50)
    (sa : ∑ i, caps a 25 i = a) (sb : ∑ i, caps b 25 i = b) :
    MomentBound (tensorKernel (finish sa 7) (finish sb 7)) (10816/10000) (1664/100000) := by
  have h := (finish_bound sa (destination_seven ha sa)).tensor
    (finish_bound sb (destination_seven hb sb)) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end Shufflemath.HumanTime.InputPacket
