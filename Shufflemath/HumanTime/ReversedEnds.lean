module

public import Shufflemath.HumanTime.SlicesAhead

@[expose] public section

/-!
# Reversing the names before a cut

Only the odd part of the nonlinear error can correlate with the signed
difference of the two endpoint indicators. The remaining cross term is
bounded by an Eulerian absolute first moment.
-/

namespace Shufflemath.HumanTime

open Finset Equiv FiniteDeck

variable {s t : ℕ}

lemma kept_rev (p : Perm (Fin s)) : kept (p * Fin.revPerm) = -kept p := by
  unfold kept
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin (s-1) => sg p ⟨i, by omega⟩ ⟨i+1, by omega⟩),
    ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h (x y : Fin s) : sg (p * Fin.revPerm) x y = sg p x.rev y.rev := rfl
  rw [h,← sg_swap _ (by simp [Fin.ext_iff])]
  congr 1 <;> ext <;> simp [Fin.val_rev] <;> omega

lemma descents_rev (hs : 0 < s) (p : Perm (Fin s)) :
    descentCount s (p * Fin.revPerm) = s - 1 - descentCount s p := by
  have h := kept_rev p
  rw [kept_eq hs,kept_eq hs] at h
  have e : descentCount s (p * Fin.revPerm) + descentCount s p + 1 = s := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    linarith
  omega

def oddDiff (s a d : ℕ) : ℤ := secondOrder s a d - secondOrder s a (s-1-d)

/-- Mean absolute difference between the remainder and its reversal. -/
def oddBound (s a : ℕ) : ℚ :=
  (∑ d ∈ range s, (eulerRow s).getD d 0 * (oddDiff s a d).natAbs : ℕ) /
    (2 * a^s * s.factorial : ℕ)

lemma odd_eq (hs : 0 < s) (r : ℕ) :
    (avg fun p => |rest s r p - rest s r (p * Fin.revPerm)|) = (oddBound s (2^r) : ℝ) := by
  have e (p : Perm (Fin s)) : |rest s r p - rest s r (p * Fin.revPerm)| =
      ((oddDiff s (2^r) (descentCount s p)).natAbs : ℝ) / (2 * (2^r : ℝ)^s) := by
    rw [rest,rest,descents_rev hs,← sub_div,abs_div,abs_of_pos (show (0 : ℝ) < 2 * (2^r)^s by positivity),
      Nat.cast_natAbs,oddDiff]
    push_cast
    rfl
  simp only [e,avg,← sum_div,Fintype.card_perm,Fintype.card_fin]
  rw [sum_descents hs (fun d => ((oddDiff s (2^r) d).natAbs : ℝ)),oddBound]
  push_cast
  ring


/-- Only the part of g that changes under reversal can contribute. -/
lemma avg_odd_le {α : Type*} [Fintype α] [Nonempty α] (e : Perm α) (f g : α → ℝ)
    (rev : ∀ x, f (e x) = -f x) (unit : ∀ x, |f x| ≤ 1) :
    2 * (avg fun x => f x * g x) ≤ avg fun x => |g x - g (e x)| := by
  have h := avg_equiv e (fun x => f x * g x)
  simp only [rev,neg_mul,avg_neg] at h
  have k := avg_le_avg fun x => show f x * g x - f x * g (e x) ≤ |g x - g (e x)| by
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (unit x)
  rw [avg_sub] at k
  linarith

def aheadBound (s t r : ℕ) : ℚ :=
  let β := (s : ℚ) / (2 * 2^r)
  1 + β^2 * (2*t*(s-t)/(s*(s-1))) + meanSq s (2^r) (secondOrder s (2^r)) +
    β * oddBound s (2^r)

theorem ahead_sq_rev (h2 : 2 ≤ s) (ht : t ≤ s) (r : ℕ) :
    (avg fun p => folded (slices s t) (dens s r) p ^ 2) ≤ (aheadBound s t r : ℝ) := by
  let := Fintype.ofFinite (slices s t)
  have hs : 0 < s := by omega
  let f (p : Perm (Fin s)) := early t (p ⟨0,hs⟩) - early t (p ⟨s-1,by omega⟩)
  let β := s / (2 * (2:ℝ)^r)
  have rev (p : Perm (Fin s)) : f (p * Fin.revPerm) = -f p := by
    have first : Fin.revPerm (⟨0,hs⟩ : Fin s) = ⟨s-1,by omega⟩ := by ext; simp [Fin.val_rev]
    have last : Fin.revPerm (⟨s-1,by omega⟩ : Fin s) = ⟨0,hs⟩ := by
      rw [← first]; exact Fin.rev_rev _
    simp [f,Perm.mul_apply,first,last]
  have one (p : Perm (Fin s)) : |f p| ≤ 1 := by
    unfold f early
    split_ifs <;> norm_num
  have cross := avg_odd_le (Equiv.mulRight Fin.revPerm) f (rest s r) rev one
  simp only [Equiv.coe_mulRight,odd_eq hs] at cross
  have fixed (x : slices s t) (q : Perm (Fin s)) :
      f ((x : Perm (Fin s))⁻¹ * q) = f q := by
    have keep (y : Fin s) : early t ((x : Perm (Fin s))⁻¹ y) = early t y := by
      have iff : (((x : Perm (Fin s))⁻¹ y : ℕ) < t ↔ (y : ℕ) < t) :=
        (inv_mem x.2 : (x : Perm (Fin s))⁻¹ ∈ slices s t) y
      simp only [early,iff]
    simp only [f,Perm.mul_apply,keep]
  let F (q : Perm (Fin s)) := β * f q + rest s r q
  let D := folded (slices s t) (dens s r)
  have split (q : Perm (Fin s)) : D q⁻¹ - 1 =
      avg fun x : slices s t => F ((x : Perm (Fin s))⁻¹ * q) := by
    have e : D q⁻¹ - 1 = avg fun x : slices s t => dens s r (q⁻¹ * (x : Perm (Fin s))) - 1 := by
      rw [avg_sub, avg_same]; rfl
    rw [e]
    simp only [F,fixed,dens_sub hs,mul_inv_rev,inv_inv,avg_add,avg_mul,ahead_eq hs,avg_same]
    rfl
  have jensen : (avg fun p => (D p - 1)^2) ≤ avg fun p => (F p)^2 := by
    rw [← avg_equiv (Equiv.inv (Perm (Fin s)))]
    simp only [Equiv.inv_apply,split]
    refine (avg_le_avg fun q => sq_avg_le _).trans ?_
    rw [avg_comm]
    simp only [avg_mul_left _ (fun p => F p ^ 2),avg_same,le_refl]
  have mean : avg D = 1 := by
    unfold D folded
    rw [avg_comm]
    simp only [avg_mul_right _ (dens s r),dens_one,avg_same]
  have e (p) : (D p - 1)^2 = D p^2 - 2 * D p + 1 := by ring
  have g (p) : F p^2 = β^2 * f p^2 + rest s r p^2 + β * (2 * (f p * rest s r p)) := by
    unfold F; ring
  simp only [e,g,avg_sub,avg_add,avg_mul,avg_same,mean] at jensen
  have v : (avg fun p => f p ^ 2) = 2*t*(s-t)/(s*(s-1)) := ends_sq h2 ht
  have z := avg_descents hs (2^r) (secondOrder s (2^r))
  push_cast at z
  have error : (avg fun p => rest s r p ^ 2) = (meanSq s (2^r) (secondOrder s (2^r)) : ℝ) := z
  rw [error,v] at jensen
  have h := mul_le_mul_of_nonneg_left cross (show 0 ≤ β by unfold β; positivity)
  change (avg fun p => D p ^ 2) ≤ _
  unfold aheadBound
  push_cast
  unfold β at *
  linarith

end Shufflemath.HumanTime
