module

public import Shufflemath.HumanTime.MomentTransport
public import Shufflemath.HumanTime.OutputPacket
public import Shufflemath.HumanTime.TwoDestinations

@[expose] public section

/-! # Second moments for observations of independent source piles -/

namespace Shufflemath.HumanTime

open Equiv FiniteDeck

section

variable {G H X Y Z : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y]

theorem marginal_one (a : X → G) {f : G → ℝ} (hf : avg f = 1) :
    avg (marginal a f) = 1 := by
  unfold marginal
  rw [avg_comm]
  have e (x : X) : (avg fun p => f (p * a x)) = 1 := (avg_equiv (Equiv.mulRight (a x)) f).trans hf
  simp only [e,avg_same]

/-- After reindexing an independent pair of uniform actions, each
marginal is still a product. This also works for different source laws. -/
theorem product_marginal_sq (a : X → G) (b : Y → H) (e : Z ≃ X × Y)
    (route : Z → G × H) (he : ∀ z, route z = (a (e z).1, b (e z).2))
    {f : G → ℝ} {g : H → ℝ} (hf : avg f = 1) (hg : avg g = 1) :
    size (marginal route (fun p => f p.1 * g p.2 - 1)) ^ 2 =
      size (marginal a f) ^ 2 * size (marginal b g) ^ 2 - 1 := by
  let _ : Nonempty Z := Nonempty.map e.symm inferInstance
  have split (p : G × H) :
      marginal route (fun q => f q.1 * g q.2 - 1) p =
        marginal a f p.1 * marginal b g p.2 - 1 := by
    simp only [marginal,avg_sub,avg_same,he,Prod.fst_mul,Prod.snd_mul]
    congr 1
    exact (avg_equiv e (fun z => f (p.1 * a z.1) * g (p.2 * b z.2))).trans
      (avg_product (fun x => f (p.1 * a x)) (fun y => g (p.2 * b y)))
  simp only [size_sq,split]
  rw [product_density_sq (marginal_one a hf) (marginal_one b hg),
    avg_center_sq (marginal_one a hf),avg_center_sq (marginal_one b hg)]
  ring

end

namespace OutputPacket

open PacketMoment InputPacket Finset

variable {s t W : ℕ} (hs : ∑ i, caps s t i = s)

/-- A single surviving prefix, a single surviving suffix and just the
two packet sets, all expressed as right actions on the forward order. -/
structure Observations (r : ℕ) (whole front back sets : ℝ) : Prop where
  full : 1 + (avg fun p => (dens s r p - 1)^2) ≤ whole
  prefixBound : size (marginal (pile hs 1) (dens s r)) ^ 2 ≤ front
  suffixBound : size (marginal (pile hs 0) (dens s r)) ^ 2 ≤ back
  both : size (marginal (InputPacket.act hs) (dens s r)) ^ 2 ≤ sets

private lemma product_le {a b x y : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (ax : a ≤ x) (by' : b ≤ y) : a * b - 1 ≤ x * y - 1 :=
  sub_le_sub_right (mul_le_mul ax by' b0 (a0.trans ax)) _

variable {a b u r v : ℕ} {sa : ∑ i, caps a t i = a} {sb : ∑ i, caps b u i = b}
    {A B C D E F G H W Z : ℝ}

/-- A joint input with possibly different numbers of passes. -/
noncomputable def difference (a b r v : ℕ) (p : Perm (Fin a) × Perm (Fin b)) :=
  dens a r p.1 * dens b v p.2 - 1

/-- The first destination gets the two ordered prefixes, the second
gets the two suffixes. The coordinate equivalences allow any ordering
of the two independent actions for each destination. -/
theorem Observations.residual_le (left : Observations sa r A B C D)
    (right : Observations sb v E F G H) {c : ℕ}
    (first : MomentBound (finish sa c) W Z) (last : MomentBound (finish sb c) W Z)
    (hz : 0 ≤ Z) (hw : Z ≤ W)
    (i : Orders a t ≃ Perm (Fin t) × Perm (Fin u))
    (j : Orders b u ≃ Perm (Fin (a-t)) × Perm (Fin (b-u)))
    (route : Orders a t × Orders b u → Perm (Fin a) × Perm (Fin b))
    (e : Perm (Orders a t × Orders b u))
    (all : ∀ z, route z = (InputPacket.act sa (e z).1,InputPacket.act sb (e z).2))
    (split : ∀ x y, route (x,y) =
      (pile sa 1 (j y).1 * pile sa 0 (i x).1, pile sb 1 (j y).2 * pile sb 0 (i x).2))
    (ht : t ≤ a) (hu : u ≤ b) :
    size (residual route (tensorKernel (finish sa c) (finish sb c)) (difference a b r v))^2 ≤
      Z * (Z * (A*E-1) + (W-Z) * (B*F-1)) + (W-Z) * (Z * (C*G-1) + (W-Z) * (D*H-1)) := by
  let p := fun x => (pile sa 0 (i x).1,pile sb 0 (i x).2)
  let q := fun y => (pile sa 1 (j y).1,pile sb 1 (j y).2)
  have ab (x y) : route (x,y) = p x * q y := by
    rw [split]
    exact Prod.ext (embed_comm sa ht _ _).symm (embed_comm sb hu _ _).symm
  have ba (y x) : route (x,y) = q y * p x := split x y
  have h := first.residual_marginals last hz hw route p q ab ba (difference a b r v)
  have d := dens_one a r
  have f := dens_one b v
  have raw : size (difference a b r v)^2 ≤ A*E-1 := by
    rw [size_sq]
    unfold difference
    rw [product_density_sq d f]
    exact product_le (add_nonneg zero_le_one (by rw [← size_sq]; exact sq_nonneg _))
      (add_nonneg zero_le_one (by rw [← size_sq]; exact sq_nonneg _)) left.full right.full
  have z := sub_nonneg.mpr hw
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left raw hz) (mul_le_mul_of_nonneg_left ?_ z)) hz)
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left ?_ hz) (mul_le_mul_of_nonneg_left ?_ z)) z))
  · exact (product_marginal_sq (pile sa 1) (pile sb 1) j q (fun _ => rfl) d f).trans_le
      (product_le (sq_nonneg _) (sq_nonneg _) left.prefixBound right.prefixBound)
  · exact (product_marginal_sq (pile sa 0) (pile sb 0) i p (fun _ => rfl) d f).trans_le
      (product_le (sq_nonneg _) (sq_nonneg _) left.suffixBound right.suffixBound)
  · exact (product_marginal_sq (InputPacket.act sa) (InputPacket.act sb) e route all d f).trans_le
      (product_le (sq_nonneg _) (sq_nonneg _) left.both right.both)

end OutputPacket
end Shufflemath.HumanTime
