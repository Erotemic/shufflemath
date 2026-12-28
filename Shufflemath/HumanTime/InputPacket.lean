module

public import Shufflemath.HumanTime.InputRanks
public import Shufflemath.HumanTime.PacketMoment

@[expose] public section

/-!
# Randomizing one input packet

A position map sends input names to output slots. Right multiplication
on the last s-t names fixes the positions of the first t. Each observation
then has (s-t)! equally weighted completions under the uniform law.
-/

namespace Shufflemath.HumanTime.InputPacket

open Equiv Finset FiniteDeck InputRanks

variable {s t : ℕ}

/-- Sum of squared GSR word counts over observations of t named cards. -/
def squares (s t r : ℕ) : ℕ :=
  walk (s-t) (fun a d => complete (labelFiberNum s (2^r)) (s-t) a d ^ 2) t 0 0

/-- One plus chi-square for the order after randomizing the last s-t
input names and giving the entire pile r forward riffles. -/
def moment (s t r : ℕ) : ℚ :=
  ((s.factorial * squares s t r : ℕ) : ℚ) / ((s-t).factorial * (((2:ℚ)^r)^s)^2)

lemma tail_sum {R : Type*} [AddCommMonoid R] (ht : t ≤ s) (hs : ∑ i, caps s t i = s)
    (p : Perm (Fin s)) (w : Perm (Fin s) → R) :
    ∑ x, w (p * pile hs 1 x) = ∑ q, if Agree t p q then w q else 0 := by
  have fixed (x) (i : Fin s) (hi : i.val < t) : pile hs 1 x i = i :=
    embed_right_left hs x ⟨i,hi⟩ ht
  rw [← sum_filter]
  refine sum_bij (fun x _ => p * pile hs 1 x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x _
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => by rw [Perm.mul_apply,fixed x i hi]⟩
  · intro x _ y _ h
    have e := mul_left_cancel h
    ext j : 1
    change Fin (s-t) at j
    have a := congrArg (fun z : Perm (Fin s) => z ⟨t + j, by omega⟩) e
    change embedOneDeck s 2 (caps s t) hs 1 x _ = embedOneDeck s 2 (caps s t) hs 1 y _ at a
    rw [embed_right hs _ _ ht,embed_right hs _ _ ht] at a
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val a))
  · intro q hq
    let z := p⁻¹ * q
    have small (i : Fin s) (hi : i.val < t) : z i = i := by
      rw [show z = p⁻¹ * q from rfl,Perm.mul_apply,← (mem_filter.mp hq).2 i hi]
      simp
    obtain ⟨x,hx⟩ := exists_right hs ht z fun i hi => by
      by_contra! h
      have := z.injective (small (z i) h)
      omega
    have e : pile hs 1 x = z := by
      ext i : 1
      rcases lt_or_ge i.val t with hi | hi
      · rw [fixed x i hi,small i hi]
      · exact hx i hi
    exact ⟨x,mem_univ _,by rw [e]; exact mul_inv_cancel_left _ _⟩

lemma sum_squares (ht : t ≤ s) (r : ℕ) :
    (∑ p : Perm (Fin s),
      (∑ q, if Agree t p q then labelFiberNum s (2^r) (descentCount s q) else 0)^2) =
      (s-t).factorial * squares s t r := by
  have h := sum_observation (labelFiberNum s (2^r)) (· ^ 2) (s-t) t 0 0
  rw [Nat.sub_add_cancel ht] at h
  simpa only [score_zero,squares] using h

/-- The exact second moment in the inverse coordinates of the final
riffle operator, including the two empty-packet endpoints. -/
theorem mix_last (ht : t ≤ s) (hs : ∑ i, caps s t i = s) (r : ℕ) :
    size (mixPile (pile hs 1) (fun p => dens s r p⁻¹)) ^ 2 = (moment s t r : ℝ) := by
  let c := (s.factorial : ℝ) / ((2:ℝ)^r)^s / (s-t).factorial
  let mass := fun p => ∑ q, if Agree t p q then labelFiberNum s (2^r) (descentCount s q) else 0
  have e (p : Perm (Fin s)) :
      mixPile (pile hs 1) (fun y => dens s r y⁻¹) p = c * (mass p : ℝ) := by
    unfold mass
    rw [← tail_sum ht hs p (fun q => labelFiberNum s (2^r) (descentCount s q))]
    simp only [mixPile,reorder,avg,one_mul,PacketMoment.likelihood,← mul_sum,
      Fintype.card_perm,Fintype.card_fin,Nat.cast_sum,c]
    exact (div_mul_eq_mul_div _ _ _).symm
  have h : ∑ p, (mass p : ℝ)^2 = ((s-t).factorial : ℝ) * squares s t r := by
    exact_mod_cast sum_squares ht r
  rw [size_sq,avg,Fintype.card_perm,Fintype.card_fin]
  simp only [e,mul_pow,← mul_sum,h]
  unfold c moment
  push_cast
  have a : (0:ℝ) < s.factorial := by positivity
  have b : (0:ℝ) < (s-t).factorial := by positivity
  field_simp

/-- Reverse both the input and the output. The two swaps between
descents and ascents cancel. -/
lemma likelihood_rev (p : Perm (Fin s)) (r : ℕ) :
    dens s r (Fin.revPerm.permCongr p)⁻¹ = dens s r p⁻¹ := by
  change dens s r (Fin.revPerm * (p * Fin.revPerm))⁻¹ = _
  simp only [PacketMoment.likelihood,← descentCount_eq_perm,
    Perm.descentCount_revPerm_mul,Perm.ascentCount_mul_revPerm]

/-- Reversing the whole deck identifies its first packet with the last
packet of the reversed cut. -/
lemma pile_rev (ht : t ≤ s) (hs : ∑ i, caps s t i = s)
    (hs' : ∑ i, caps s (s-t) i = s) (x : Perm (Fin t)) :
    Fin.revPerm.permCongr (pile hs 0 x) =
      pile hs' 1 ((Fin.revPerm.trans (finCongr (Nat.sub_sub_self ht).symm)).permCongr x) := by
  let e := Fin.revPerm.trans (finCongr (Nat.sub_sub_self ht).symm)
  ext i : 1
  change ((embedOneDeck s 2 (caps s t) hs 0 x i.rev).rev) =
    embedOneDeck s 2 (caps s (s-t)) hs' 1 (e.permCongr x) i
  by_cases hi : i.val < s-t
  · have h : (i.rev : ℕ) = s - (i.val+1) := rfl
    let j : Fin (s-t) := ⟨(i.rev : ℕ)-t, by omega⟩
    have a : i.rev = (⟨t + j, by omega⟩ : Fin s) := Fin.ext (by dsimp [j]; omega)
    rw [a,embed_left_right hs _ _ ht,← a,Fin.rev_rev]
    exact (embed_right_left hs' _ ⟨i,hi⟩ (Nat.sub_le ..)).symm
  · have h : i.rev.val < t := by rw [Fin.val_rev]; omega
    let j : Fin t := ⟨i.rev,h⟩
    have pos (k : Fin t) : (Fin.castLE ht k).rev =
        (⟨s-t + e k, by have := (e k).isLt; omega⟩ : Fin s) := by
      ext
      change s - (k.val+1) = s-t + (t - (k.val+1))
      omega
    have a : i = (Fin.castLE ht j).rev := (Fin.rev_rev i).symm
    rw [a,Fin.rev_rev,embed_left hs _ _ ht,pos,pos,embed_right hs' _ _ (Nat.sub_le ..)]
    simp

/-- Reverse both lists to transport either the ordinary or the signed
packet average to the opposite end. -/
theorem reversal (ht : t ≤ s) (hs : ∑ i, caps s t i = s)
    (hs' : ∑ i, caps s (s-t) i = s) (r : ℕ) (w : ℤˣ → ℝ) :
    size (reorder (pile hs 0) (fun x => w (Perm.sign x)) (fun p => dens s r p⁻¹)) ^ 2 =
      size (reorder (pile hs' 1) (fun x => w (Perm.sign x)) (fun p => dens s r p⁻¹)) ^ 2 := by
  let e := Fin.revPerm.trans (finCongr (Nat.sub_sub_self ht).symm)
  rw [size_sq,size_sq,
    ← avg_equiv (Fin.revPerm.permCongr : Perm (Fin s) ≃ _) (fun p =>
      reorder (pile hs' 1) (fun x => w (Perm.sign x)) (fun y => dens s r y⁻¹) p ^ 2)]
  congr 1
  funext p
  unfold reorder
  refine congrArg (· ^ 2) (Eq.trans ?_ (avg_equiv e.permCongr (fun x => w (Perm.sign x) * dens s r
    (Fin.revPerm.permCongr p * pile hs' 1 x)⁻¹)))
  have eq (x : Perm (Fin t)) : Fin.revPerm.permCongr p * pile hs' 1 (e.permCongr x) =
      Fin.revPerm.permCongr (p * pile hs 0 x) := by
    unfold e
    rw [← pile_rev ht hs hs']
    exact (map_mul Fin.revPerm.permCongrHom p (pile hs 0 x)).symm
  congr 1
  funext x
  rw [eq,likelihood_rev,Perm.sign_permCongr]

/-- The same calculation applies when the first t input names are mixed. -/
theorem mix_first (ht : t ≤ s) (hs : ∑ i, caps s t i = s) (r : ℕ) :
    size (mixPile (pile hs 0) (fun p => dens s r p⁻¹)) ^ 2 = (moment s (s-t) r : ℝ) := by
  let hs' := twoPilePartition_sum s (s-t) (Nat.sub_le ..)
  exact (reversal ht hs hs' r (fun _ => 1)).trans (mix_last (Nat.sub_le s t) hs' r)

end Shufflemath.HumanTime.InputPacket
