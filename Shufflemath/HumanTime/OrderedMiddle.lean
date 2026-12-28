module

public import Shufflemath.HumanTime.DestinationMoments
public import Shufflemath.HumanTime.OrderedFifty
public import Shufflemath.HumanTime.ExchangePackets

@[expose] public section

/-! # The middle error with seven passes on one pile and six on the other -/

namespace Shufflemath.HumanTime.OutputPacket

open Equiv Finset FiniteDeck PacketMoment InputPacket

variable {s t W r : ℕ} (hs : ∑ i, caps s t i = s)

theorem observations_of_counts (hp : 0 < s) (ht : t ≤ s) (hw : s.factorial^2 < W)
    {A B C D : ℚ} (full : 1 + batchChiSq s r ≤ A)
    (front : computeOrdered W s t r ≤ B) (back : computeOrdered W s (s-t) r ≤ C)
    (sets : PacketMoment.moment s t r ≤ D) :
    Observations hs r A B C D := by
  constructor
  · rw [dens_sq hp]
    exact_mod_cast full
  · rw [size_sq]
    unfold marginal
    rw [prefix_sq hs hp ht hw,Rat.cast_le]
    exact front
  · rw [size_sq]
    unfold marginal
    rw [suffix_sq hs hp ht hw,Rat.cast_le]
    exact back
  · rw [size_sq]
    simp only [marginal,act_avg ht hs,folded_moment hp ht,Rat.cast_le]
    exact sets

set_option maxRecDepth 8000 in
lemma full_six (h : s = 49 ∨ s = 50) : 1 + batchChiSq s 6 ≤ 11031/1000 := by
  rcases h with rfl | rfl <;>
    simp only [batchChiSq,meanSq,allOrders,labelFiberNum,Nat.choose_eq_descFactorial_div_factorial] <;>
    decide +kernel

theorem source_seven (h : s = 49 ∨ s = 50) (ha : ∑ i, caps s 25 i = s) :
    Observations ha 7 (1888/1000) (139/100) (139/100) (1021/1000) := by
  rcases h with rfl | rfl
  · have b := observations_of_counts ha (by decide) (by decide) (W := 2^432) (by decide +kernel)
      (show 1 + batchChiSq 49 7 ≤ 1888/1000 by linarith only [chi.2])
      ordered_forty_nine.2 ordered_short.2 middle_forty_nine.1
    push_cast at b
    exact b
  · have b := observations_of_counts ha (by decide) (by decide) (W := 2^432) (by decide +kernel)
      (show 1 + batchChiSq 50 7 ≤ 1888/1000 by linarith only [chi.1])
      ordered_fifty.2 ordered_fifty.2 middle_fifty.1
    push_cast at b
    exact b

theorem source_six (h : s = 49 ∨ s = 50) (hb : ∑ i, caps s 25 i = s) :
    Observations hb 6 (11031/1000) (3546/1000) (3546/1000) (1095/1000) := by
  have full := full_six h
  rcases h with rfl | rfl
  · have b := observations_of_counts hb (by decide) (by decide) (W := 2^432) (by decide +kernel)
      full ordered_forty_nine.1 ordered_short.1 sets_forty_nine.1
    push_cast at b
    exact b
  · have b := observations_of_counts hb (by decide) (by decide) (W := 2^432) (by decide +kernel)
      full ordered_fifty.1 ordered_fifty.1 sets_fifty.1
    push_cast at b
    exact b

theorem ordered_budget {r v : ℕ} (passes : (r,v) = (7,6) ∨ (r,v) = (6,7))
    (h : s = 49 ∨ s = 50) (ha : ∑ i, caps 50 25 i = 50)
    (hb : ∑ i, caps s 25 i = s) :
    size (residual (routing ha hb (transposePackets (by decide : 25 ≤ 50) s))
      (tensorKernel (finish ha 7) (finish hb 7)) (difference 50 s r v))^2 ≤
        (2 * (254/1000))^2 := by
  let e := transposePackets (by decide : 25 ≤ 50) s
  have both {A B C D E F G H : ℝ} {a b : ℕ}
      (left : Observations ha a A B C D) (right : Observations hb b E F G H) :=
    left.residual_le right
      (finish_bound ha (destination_seven (.inr rfl) ha))
      (finish_bound hb (destination_seven h hb)) (by norm_num) (by norm_num)
      (Equiv.prodComm _ _) (Equiv.prodComm _ _) (routing ha hb e) e
      (fun _ => rfl) (fun _ _ => rfl) (by decide) (by omega)
  rcases passes with e | e <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  · exact (both (source_seven (.inr rfl) ha) (source_six h hb)).trans (by norm_num)
  · exact (both (source_six (.inr rfl) ha) (source_seven h hb)).trans (by norm_num)

variable {N m u : ℕ} (hN : ∑ i, caps N m i = N)

lemma phase_gap (r v : ℕ) (σ : Deck N) (g : Deck N → ℝ) :
    ex (phaseKernel hN (r,v) σ) g - ex (pileIdealProtocol N 2 (caps N m) hN σ) g =
      avg fun p => difference m (N-m) r v p * g (σ * together hN p) := by
  simp only [difference,sub_mul,one_mul,avg_sub]
  rw [ideal_joint,phase_reorder,avg_prod_type (fun p =>
    dens m r p.1 * dens (N-m) v p.2 * g (σ * together hN p))]
  simp only [together,reorder,← avg_mul,mul_assoc]
  rfl

/-- Use a residual bound after the exchange for any middle pass counts. -/
theorem after_exchange (hm : m ≤ N)
    (sa : ∑ i, caps m t i = m) (sb : ∑ i, caps (N-m) u i = N-m)
    (T : Perm (Fin N)) (e : Perm (Orders m t × Orders (N-m) u))
    (cross : ∀ y, together hN (routing sa sb e y) * T =
      T * together hN (InputPacket.act sa y.1,InputPacket.act sb y.2))
    {r v c : ℕ} {M : ℝ} (hm0 : 0 ≤ M)
    (budget : size (residual (routing sa sb e) (tensorKernel (finish sa c) (finish sb c))
      (difference m (N-m) r v))^2 ≤ (2*M)^2)
    {g : Deck N → ℝ} (hg : Within 1 g) (σ : Deck N) :
    let G := fun τ => ex (phaseKernel hN (c,c) (τ * T)) g
    |ex (phaseKernel hN (r,v) σ) G -
      ex (pileIdealProtocol N 2 (caps N m) hN σ) G| ≤ M := by
  dsimp only
  rw [phase_gap]
  refine substitute_of_sq _ _ _ ?_
    (fun p => g (σ * together hN p.1 * T * together hN p.2⁻¹)) (hg.comp _)
    (finish_joint sa sb c) ?_ hm0 budget
  · unfold difference
    rw [avg_sub,avg_product (dens m r) (dens (N-m) v),avg_same,dens_one,dens_one,one_mul,sub_self]
  · intro p y
    rw [finish_test hN sa sb hm c (σ * together hN p * T) g y,together_mul hN hm]
    simp only [mul_assoc,cross]

end Shufflemath.HumanTime.OutputPacket
