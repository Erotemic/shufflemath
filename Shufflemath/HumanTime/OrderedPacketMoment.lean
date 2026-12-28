module

public import Shufflemath.HumanTime.PacketMoment

@[expose] public section

/-!
# Ordered draws as a packet observation

Give every position above the cut its own label and all remaining
positions a common label. The resulting fibers retain the full prefix.
-/

namespace Shufflemath.HumanTime.PacketMoment

open Equiv FiniteDeck Finset

variable {s t : ℕ}

def prefixLabels (s t : ℕ) (i : Fin s) : Option (Fin s) :=
  if i.val < t then some i else none

/-- Matching these labels is exactly equality of the observed ordered draws.
The two permutations here take names to positions. -/
theorem match_prefix (p q : Perm (Fin s)) :
    (p,q) ∈ matching (prefixLabels s t) ↔
      ∀ i : Fin s, i.val < t → p⁻¹ i = q⁻¹ i := by
  rw [matching,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · intro h i hi
    have e := h (p⁻¹ i)
    simp only [Perm.inv_def,apply_symm_apply,prefixLabels,ite_eq_left hi] at e
    split at e
    · exact q.injective ((Option.some.inj e).trans (q.apply_symm_apply i).symm)
    · contradiction
  · intro h x
    by_cases hp : (p x).val < t
    · have e := h (p x) hp
      simp only [Perm.inv_def,symm_apply_apply] at e
      rw [show q x = p x by exact (congrArg q e).trans (q.apply_symm_apply _)]
    · have hq : ¬(q x).val < t := by
        intro lt
        have e := h (q x) lt
        simp only [Perm.inv_def,symm_apply_apply] at e
        exact hp (by rwa [show p x = q x from (congrArg p e.symm).trans (p.apply_symm_apply _)])
      simp [prefixLabels,hp,hq]

lemma prefix_fiber (s t : ℕ) :
    #(keeps (prefixLabels s t)) = (s-t).factorial := by
  rw [card_keeps,Fintype.prod_option]
  have empty : room (prefixLabels s t) none = s-t :=
    room_places t (b := s) le_rfl fun x => by simp [prefixLabels]
  rw [empty,prod_eq_one, mul_one]
  intro i _
  have bound : room (prefixLabels s t) (some i) ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp [prefixLabels] at ha hb
    exact ha.2.trans hb.2.symm
  interval_cases room (prefixLabels s t) (some i) <;> decide

/-- Second moment of the ordered-prefix likelihood. Each term counts
two GSR label words with the same observed output prefix. -/
theorem ordered_moment (ht : t ≤ s) (r : ℕ) :
    let d := labelFiberNum s (2^r)
    (avg fun p => mean (prefixLabels s t) (fun q => dens s r q⁻¹) p ^ 2) =
      ((s.choose t : ℝ) * t.factorial *
        ∑ pq ∈ matching (prefixLabels s t),
          (d (descentCount s pq.1) : ℝ) * d (descentCount s pq.2)) /
        (((2 : ℝ)^r)^s)^2 := by
  intro d
  rw [mean_square,prefix_fiber]
  let c := (s.factorial : ℝ) / ((2:ℝ)^r)^s
  have e (p q : Perm (Fin s)) :
      dens s r p⁻¹ * dens s r q⁻¹ = c^2 * ((d (descentCount s p) : ℝ) * d (descentCount s q)) := by
    rw [likelihood,likelihood]
    unfold c d
    ring
  simp only [e,← mul_sum]
  have h : (s.choose t : ℝ) * t.factorial * (s-t).factorial = s.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ht
  unfold c
  field_simp
  rw [← h]
  ring

end Shufflemath.HumanTime.PacketMoment
