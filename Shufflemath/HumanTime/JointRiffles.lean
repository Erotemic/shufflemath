module

public import Shufflemath.HumanTime.ThreePhases

@[expose] public section

/-!
# The exact price in TV of replacing two independent batches by uniform shuffles
-/

namespace Shufflemath.HumanTime

open Finset Equiv FiniteDeck

def jointDiff (s t a b i j : ℕ) : ℕ :=
  ((s.factorial * labelFiberNum s a i * (t.factorial * labelFiberNum t b j) : ℕ) -
   (a^s * b^t : ℕ) : ℤ).natAbs

def jointTV (s t r u : ℕ) : ℚ :=
  let a := 2^r
  let b := 2^u
  (∑ i ∈ range s, (eulerRow s).getD i 0 *
    ∑ j ∈ range t, (eulerRow t).getD j 0 * jointDiff s t a b i j : ℕ) /
  (2 * s.factorial * t.factorial * (a^s*b^t) : ℕ)

variable {s t : ℕ}

private lemma joint_point (r u : ℕ) (p : Perm (Fin s)) (q : Perm (Fin t)) :
    |dens s r p⁻¹ * dens t u q⁻¹ - 1| =
      (jointDiff s t (2^r) (2^u) (descentCount s p) (descentCount t q) : ℝ) /
        ((2^r : ℝ)^s * (2^u : ℝ)^t) := by
  rw [dens,dens,riffles_mass,riffles_mass,jointDiff,Nat.cast_natAbs]
  simp only [show (p⁻¹).symm = p from inv_inv p,show (q⁻¹).symm = q from inv_inv q,labelFiberNum]
  push_cast
  rw [← abs_of_pos (show (0 : ℝ) < (2^r)^s * (2^u)^t by positivity), ← abs_div]
  congr 1
  rw [abs_of_pos (by positivity)]
  field_simp

theorem jointTV_eq (hs : 0 < s) (ht : 0 < t) (r u : ℕ) :
    (avg fun p => avg fun q => |dens s r p * dens t u q - 1|) =
      2 * (jointTV s t r u : ℝ) := by
  rw [← avg_equiv (Equiv.inv (Perm (Fin s)))]
  conv_lhs =>
    arg 1; ext p
    rw [← avg_equiv (Equiv.inv (Perm (Fin t)))]
  simp only [Equiv.inv_apply,joint_point,avg,Fintype.card_perm,Fintype.card_fin]
  let D := jointDiff s t (2^r) (2^u)
  have total : (∑ p : Perm (Fin s), ∑ q : Perm (Fin t),
      (D (descentCount s p) (descentCount t q) : ℝ)) =
      ∑ i ∈ range s, ((eulerRow s).getD i 0 : ℝ) *
        ∑ j ∈ range t, ((eulerRow t).getD j 0 : ℝ) * D i j := by
    rw [sum_descents hs (fun i => ∑ q : Perm (Fin t), (D i (descentCount t q) : ℝ))]
    exact sum_congr rfl fun i _ => congrArg (_ * ·) (sum_descents ht fun j => (D i j : ℝ))
  simp only [← sum_div]
  rw [total,jointTV]
  dsimp only [D]
  push_cast
  ring

private lemma two_weights {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {x : α → ℝ} {y : β → ℝ} (hx : avg x = 1) (hy : avg y = 1)
    (f : α → β → ℝ) (lo : ℝ) (hf : ∀ a b, lo ≤ f a b ∧ f a b ≤ lo+1) :
    |(avg fun a => x a * avg (fun b => y b * f a b)) - avg (fun a => avg (f a))| ≤
      (avg fun a => avg fun b => |x a*y b-1|) / 2 := by
  have diff : (avg fun a => x a * avg (fun b => y b * f a b)) - avg (fun a => avg (f a)) =
      avg fun a => avg fun b => (x a*y b-1) * (f a b - (lo+1/2)) := by
    have e (a b) : (x a*y b-1) * (f a b - (lo+1/2)) =
        x a * (y b * f a b) - f a b - (lo+1/2) * (x a*y b-1) := by ring
    simp only [e,avg_sub,avg_mul,avg_same,hy,mul_one,hx]
    ring
  rw [div_eq_inv_mul,← avg_mul,diff]
  refine (abs_avg_le _).trans (avg_le_avg fun a => ?_)
  rw [← avg_mul]
  refine (abs_avg_le _).trans (avg_le_avg fun b => ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(hf a b).1],
    by linarith [(hf a b).2]⟩) (abs_nonneg _)

theorem joint_phase_near {N m : ℕ} (hm : m < N) (hm0 : 0 < m) (hs : ∑ i, caps N m i = N)
    (b : ℕ × ℕ) {g : Deck N → ℝ} (hg : Within 1 g) (σ : Deck N) :
    |ex (phaseKernel hs b σ) g - ex (pileIdealProtocol N 2 (caps N m) hs σ) g| ≤
      (jointTV m (N-m) b.1 b.2 : ℝ) := by
  obtain ⟨lo,h⟩ := hg
  rw [phase_reorder,ideal_evenly]
  have e := two_weights (dens_one m b.1) (dens_one (N-m) b.2)
    (fun p q => g (σ * pile hs 0 p * pile hs 1 q)) lo (fun _ _ => h _)
  rw [jointTV_eq hm0 (by omega),mul_div_cancel_left₀ _ (by norm_num)] at e
  simpa only [reorder,mixPile,one_mul] using! e

end Shufflemath.HumanTime
