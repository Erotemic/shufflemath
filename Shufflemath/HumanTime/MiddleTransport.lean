module

public import Shufflemath.HumanTime.MomentTransport
public import Shufflemath.HumanTime.MomentBudget

@[expose] public section

/-! # The packet-set and full moments in the middle comparison -/

namespace Shufflemath.HumanTime.InputPacket

open Equiv Finset FiniteDeck

variable {a b t u r : ℕ}

lemma act_avg (ht : t ≤ a) (sa : ∑ i, caps a t i = a)
    (f : Perm (Fin a) → ℝ) (p : Perm (Fin a)) :
    (avg fun y => f (p * act sa y)) = folded (slices a t) f p := by
  have e := PacketMoment.folded_eq t f p⁻¹
  rw [inv_inv,← ideal_mean sa ht] at e
  rw [e,avg_prod_type,avg_comm]
  have comm : ∀ y x, pile sa 0 y * pile sa 1 x = pile sa 1 x * pile sa 0 y :=
    embed_comm sa ht
  simp only [act,mixPile,reorder,one_mul,mul_assoc,comm]
  rfl

lemma folded_mean (ht : t ≤ a) (r : ℕ) :
    avg (folded (slices a t) (dens a r)) = 1 := by
  let sa := twoPilePartition_sum a t ht
  simp only [show folded (slices a t) (dens a r) =
    (fun p => avg fun y => dens a r (p * act sa y)) from
      funext fun p => (act_avg ht sa _ p).symm]
  rw [avg_comm]
  simp only [avg_mul_right _ (dens a r),dens_one,avg_same]

abbrev Pair (a b : ℕ) := Perm (Fin a) × Perm (Fin b)

/-- Joint weight of independent forward riffles, relative to two uniform orders. -/
noncomputable def joint (a b r : ℕ) (p : Pair a b) : ℝ := dens a r p.1 * dens b r p.2

lemma joint_mean (a b r : ℕ) : avg (joint a b r) = 1 := by
  exact (avg_product (dens a r) (dens b r)).trans (by rw [dens_one,dens_one,one_mul])

lemma joint_energy (ha : 0 < a) (hb : 0 < b) (r : ℕ) :
    size (fun p => joint a b r p - 1) ^ 2 =
      (1 + (batchChiSq a r : ℝ)) * (1 + (batchChiSq b r : ℝ)) - 1 := by
  rw [size_sq]
  exact (product_density_sq (dens_one a r) (dens_one b r)).trans (by rw [dens_sq ha,dens_sq hb]; rfl)

variable (sa : ∑ i, caps a t i = a) (sb : ∑ i, caps b u i = b)

/-- Index the four internal orders by their destination, then permute
the coordinates to express their action on the two source piles. -/
noncomputable def routing (e : Perm (Orders a t × Orders b u)) (y : Orders a t × Orders b u) :
    Pair a b := (act sa (e y).1,act sb (e y).2)

lemma marginal_joint (ht : t ≤ a) (hu : u ≤ b)
    (e : Perm (Orders a t × Orders b u)) (r : ℕ) (p : Pair a b) :
    marginal (routing sa sb e) (fun p => joint a b r p - 1) p =
      folded (slices a t) (dens a r) p.1 * folded (slices b u) (dens b r) p.2 - 1 := by
  rw [marginal,avg_sub,avg_same,← act_avg ht sa,← act_avg hu sb]
  congr 1
  exact (avg_equiv e (fun y => dens a r (p.1 * act sa y.1) * dens b r (p.2 * act sb y.2))).trans
    (avg_product (fun x => dens a r (p.1 * act sa x)) (fun y => dens b r (p.2 * act sb y)))

lemma marginal_energy (ha : 0 < a) (hb : 0 < b) (ht : t ≤ a) (hu : u ≤ b)
    (e : Perm (Orders a t × Orders b u)) (r : ℕ) :
    size (marginal (routing sa sb e) (fun p => joint a b r p - 1))^2 =
      (PacketMoment.moment a t r : ℝ) * (PacketMoment.moment b u r : ℝ) - 1 := by
  rw [size_sq]
  simp only [marginal_joint sa sb ht hu e]
  rw [product_density_sq (folded_mean ht r) (folded_mean hu r),
    avg_center_sq (folded_mean ht r),avg_center_sq (folded_mean hu r),
    PacketMoment.folded_moment ha ht,PacketMoment.folded_moment hb hu]
  ring

lemma finish_one (c : ℕ) (y : Orders a t) : avg (finish sa c y) = 1 := by
  have h := avg_mul_right (act sa y) (positions a c)
  exact h.trans ((avg_equiv (Equiv.inv _) (dens a c)).trans (dens_one a c))

lemma finish_joint (c : ℕ) (y : Orders a t × Orders b u) :
    avg (tensorKernel (finish sa c) (finish sb c) y) = 1 :=
  (avg_product (finish sa c y.1) (finish sb c y.2)).trans (by rw [finish_one,finish_one,one_mul])

/-- Error from substituting uniform middle piles, observed after the
two final batches. The test g retains all auxiliary information. -/
theorem middle_transport (ha : 0 < a) (hb : 0 < b) (ht : t ≤ a) (hu : u ≤ b)
    (e : Perm (Orders a t × Orders b u)) {W Z M : ℚ} {c : ℕ}
    (bounds : MomentBound (tensorKernel (finish sa c) (finish sb c)) W Z)
    (hm : 0 ≤ M) (cost : budget a b t u r W Z ≤ (2*M)^2)
    (U : Pair a b → ℝ) (g : Pair a b × Pair a b → ℝ) (hg : Within 1 g)
    (link : ∀ p y, (avg fun z => tensorKernel (finish sa c) (finish sb c) y z * g (p,z)) =
      U (p * routing sa sb e y)) :
    |(avg fun p => joint a b r p * U p) - avg U| ≤ (M : ℝ) := by
  have h := bounds.substitute (routing sa sb e) (fun p => joint a b r p - 1) U
    (by rw [avg_sub,joint_mean,avg_same,sub_self]) g hg (finish_joint sa sb c) link
    (M := (M : ℝ)) (by exact_mod_cast hm) (by
      rw [joint_energy ha hb,marginal_energy sa sb ha hb ht hu]
      have q := (Rat.cast_le (K := ℝ)).mpr cost
      unfold budget at q
      push_cast at q
      exact q)
  simpa only [sub_mul,one_mul,avg_sub] using h

end Shufflemath.HumanTime.InputPacket
