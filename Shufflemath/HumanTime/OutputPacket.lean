module

public import Shufflemath.HumanTime.InputPacket
public import Shufflemath.HumanTime.OrderedPacketTable

@[expose] public section

/-!
# The density of a single ordered output packet

Averaging the forward order over right translations of the hidden
packet retains the exact order of the other packet. Reversing names
and positions lets the same count handle either destination.
-/

namespace Shufflemath.HumanTime.OutputPacket

open Equiv Finset FiniteDeck PacketMoment InputPacket

variable {s t W : ℕ} (hs : ∑ i, caps s t i = s)

lemma mean_prefix (ht : t ≤ s) (f : Perm (Fin s) → ℝ) (p : Perm (Fin s)) :
    (avg fun x => f (p * pile hs 1 x)) =
      mean (prefixLabels s t) (fun y => f y⁻¹) p⁻¹ := by
  have h : keeps (prefixLabels s t) = univ.filter (InputRanks.Agree t 1) := by
    ext q
    rw [mem_filter,and_iff_right (mem_univ _)]
    have e := match_prefix (t := t) (1 : Perm (Fin s)) q⁻¹
    rw [inv_one,inv_inv] at e
    change q ∈ keeps (prefixLabels s t) ↔ InputRanks.Agree t 1 q
    have inv : q ∈ keeps (prefixLabels s t) ↔ q⁻¹ ∈ keeps (prefixLabels s t) :=
      ⟨keeps_inv,fun h => by simpa using keeps_inv h⟩
    rw [inv]
    exact (show q⁻¹ ∈ keeps (prefixLabels s t) ↔ (1,q⁻¹) ∈ matching (prefixLabels s t) by
      simp only [keeps,matching,mem_filter,mem_univ,true_and,Perm.one_apply]).trans e
  rw [avg,mean_apply,prefix_fiber,Fintype.card_perm,Fintype.card_fin,← sum_keeps_inv,h,sum_filter]
  have e := tail_sum ht hs 1 (fun q => f (p*q))
  simpa only [show caps s t 1 = s-t from rfl,one_mul,mul_inv_rev,inv_inv] using congrArg (· / ((s-t).factorial : ℝ)) e

theorem prefix_sq (hp : 0 < s) (ht : t ≤ s) (hw : s.factorial^2 < W) (r : ℕ) :
    (avg fun p => (avg fun x => dens s r (p * pile hs 1 x)) ^ 2) =
      (computeOrdered W s t r : ℝ) := by
  rw [← computeOrdered_eq hp ht hw,← avg_equiv (Equiv.inv _) (fun p =>
    mean (prefixLabels s t) (fun q => dens s r q⁻¹) p ^ 2)]
  simp only [mean_prefix hs ht,Equiv.inv_apply]

theorem suffix_sq (hp : 0 < s) (ht : t ≤ s) (hw : s.factorial^2 < W) (r : ℕ) :
    (avg fun p => (avg fun x => dens s r (p * pile hs 0 x)) ^ 2) =
      (computeOrdered W s (s-t) r : ℝ) := by
  let hs' := twoPilePartition_sum s (s-t) (Nat.sub_le ..)
  let e := Fin.revPerm.trans (finCongr (Nat.sub_sub_self ht).symm)
  rw [← prefix_sq hs' hp (Nat.sub_le ..) hw,
    ← avg_equiv (Fin.revPerm.permCongr : Perm (Fin s) ≃ _) (fun p =>
      (avg fun x => dens s r (p * pile hs' 1 x)) ^ 2)]
  congr 1
  funext p
  refine congrArg (· ^ 2) (Eq.trans ?_ (avg_equiv e.permCongr (fun x =>
    dens s r (Fin.revPerm.permCongr p * pile hs' 1 x))))
  congr 1
  funext x
  have eq : Fin.revPerm.permCongr p * pile hs' 1 (e.permCongr x) =
      Fin.revPerm.permCongr (p * pile hs 0 x) := by
    unfold e
    rw [← pile_rev ht hs hs']
    exact (map_mul Fin.revPerm.permCongrHom p (pile hs 0 x)).symm
  rw [eq]
  have h := likelihood_rev (p * pile hs 0 x)⁻¹ r
  rw [show Fin.revPerm.permCongr (p * pile hs 0 x)⁻¹ =
      (Fin.revPerm.permCongr (p * pile hs 0 x))⁻¹ from
      map_inv Fin.revPerm.permCongrHom _,inv_inv,inv_inv] at h
  exact h.symm

end Shufflemath.HumanTime.OutputPacket
