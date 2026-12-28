module

public import Shufflemath.HumanTime.PacketSwapsParity

@[expose] public section

/-!
# Sign projection from second differences of the word counts

The four likelihoods associated to the two swaps either cancel or
produce a second difference at three consecutive descent counts.
-/

namespace Shufflemath.HumanTime.InputPacket

open Equiv FiniteDeck

variable {s t r K : ℕ}

/-- Check the second differences relative to the sum of the four
weights. An integer inequality for each possible bottom index. -/
abbrev Curvature (s r K : ℕ) : Prop :=
  ∀ d : Fin (s-2),
    let w := fun i => (labelFiberNum s (2^r) i : ℤ)
    (K : ℤ) * |w d - 2*w (d.val+1) + w (d.val+2)| ≤
      w d + 2*w (d.val+1) + w (d.val+2)

lemma UnitSquare.difference {i j k l : ℕ} (sq : UnitSquare i j k l)
    (hi : i < s) (hj : j < s) (hk : k < s) (hl : l < s)
    (w : ℕ → ℝ) (pos : ∀ x, 0 ≤ w x)
    (bound : ∀ d, d+2 < s → (K : ℝ) * |w d - 2*w (d+1) + w (d+2)| ≤
      w d + 2*w (d+1) + w (d+2)) :
    (K : ℝ) * |w i - w j - w k + w l| ≤ w i + w j + w k + w l := by
  obtain ⟨a,b,c,d,e⟩ := sq
  have cases : (j = i ∧ l = k) ∨ (k = i ∧ l = j) ∨
      (j = i+1 ∧ k = i+1 ∧ l = i+2) ∨ (j = l+1 ∧ k = l+1 ∧ i = l+2) ∨
      (i = j+1 ∧ l = j+1 ∧ k = j+2) ∨ (i = k+1 ∧ l = k+1 ∧ j = k+2) := by omega
  rcases cases with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rw [h₁,h₂,show w i - w i - w k + w k = 0 by ring,abs_zero,mul_zero]
    linarith [pos i,pos k]
  · rw [h₁,h₂,show w i - w j - w i + w j = 0 by ring,abs_zero,mul_zero]
    linarith [pos i,pos j]
  · convert bound i hl using 2 <;> ring_nf
  · rw [show w (l+2) - w (l+1) - w (l+1) + w l = w l - 2*w (l+1) + w (l+2) by ring]
    exact (bound l hi).trans_eq (by ring)
  · rw [show w (j+1) - w j - w (j+2) + w (j+1) = -(w j - 2*w (j+1) + w (j+2)) by ring,abs_neg]
    exact (bound j hk).trans_eq (by ring)
  · rw [show w (k+1) - w (k+2) - w k + w (k+1) = -(w k - 2*w (k+1) + w (k+2)) by ring,abs_neg]
    exact (bound k hj).trans_eq (by ring)

lemma Curvature.difference (h : Curvature s r K) (hs : 0 < s)
    (p a b : Perm (Fin s)) (sq : UnitSquare (descentCount s p) (descentCount s (p*a))
      (descentCount s (p*b)) (descentCount s (p*a*b))) :
    let q := positions s r
    (K : ℝ) * |q p - q (p*a) - q (p*b) + q (p*a*b)| ≤
      q p + q (p*a) + q (p*b) + q (p*a*b) := by
  let c := (s.factorial : ℝ) / ((2:ℝ)^r)^s
  let w := fun i => (labelFiberNum s (2^r) i : ℝ)
  have d (i) (hi : i+2 < s) : (K : ℝ) * |w i - 2*w (i+1) + w (i+2)| ≤
      w i + 2*w (i+1) + w (i+2) := by
    have e := h ⟨i,by omega⟩
    dsimp only at e
    unfold w
    exact_mod_cast e
  have diff := sq.difference (descentCount_lt _ hs _) (descentCount_lt _ hs _)
    (descentCount_lt _ hs _) (descentCount_lt _ hs _) w (fun i => by unfold w; positivity) d
  have c0 : 0 ≤ c := by unfold c; positivity
  have e (x) : positions s r x = c * w (descentCount s x) := PacketMoment.likelihood r x
  simp only [e,← mul_sub,← mul_add,abs_mul,abs_of_nonneg c0]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left diff c0

theorem Curvature.first (h : Curvature s r K) (ht : 6 ≤ t) (hu : t ≤ s)
    (hs : ∑ i, caps s t i = s) :
    (K : ℝ)^2 * size (reorder (pile hs 0) parity (positions s r))^2 ≤ size (positions s r)^2 := by
  obtain ⟨a,b,ha,hb,sq⟩ := two_swaps ht hu hs
  exact parity_difference (pile hs 0) _ a b ha hb K
    (fun p => h.difference (by omega) p _ _ (sq p)) (by positivity)

theorem Curvature.last (h : Curvature s r K) (ht : t ≤ s) (hu : 6 ≤ s-t)
    (hs : ∑ i, caps s t i = s) :
    (K : ℝ)^2 * size (reorder (pile hs 1) parity (positions s r))^2 ≤ size (positions s r)^2 := by
  obtain ⟨u,e,hu6,le⟩ : ∃ u, t = s-u ∧ 6 ≤ u ∧ u ≤ s :=
    ⟨s-t,(Nat.sub_sub_self ht).symm,hu,Nat.sub_le ..⟩
  subst t
  let hs' := twoPilePartition_sum s u le
  have rev : size (reorder (pile hs' 0) parity (positions s r))^2 =
      size (reorder (pile hs 1) parity (positions s r))^2 :=
    reversal le hs' hs r (fun x => (x : ℤ))
  rw [← rev]
  exact h.first hu6 le hs'

end Shufflemath.HumanTime.InputPacket
