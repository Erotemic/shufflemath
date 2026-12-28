module

public import Shufflemath.HumanTime.PacketParity
public import Shufflemath.HumanTime.InputRates

@[expose] public section

/-!
# Two separated adjacent swaps

Swap slots 0 and 1 and slots 3 and 4 of the first packet. The first
swap affects only comparisons 0 and 1. The second affects only 2,
3 and 4. Each changes their sum by at most one.
-/

namespace Shufflemath.HumanTime.InputPacket

open Equiv FiniteDeck Finset

variable {s t : ℕ}

private def edge (x y : ℕ) : ℕ := if y < x then 1 else 0

private def front (a b c : ℕ) := edge a b + edge b c
private def back (c d e f : ℕ) := edge c d + edge d e + edge e f

private lemma front_le (a b c : ℕ) : front a b c ≤ front b a c + 1 := by
  unfold front edge
  split_ifs <;> omega

private lemma back_le (c d e f : ℕ) : back c d e f ≤ back c e d f + 1 := by
  unfold back edge
  split_ifs <;> omega

private def restCount (p : Perm (Fin s)) :=
  ∑ i ∈ range (s-1-5), descentMask s p (5+i)

private lemma six (h : 6 ≤ s) (p : Perm (Fin s)) :
    descentCount s p =
      front (p ⟨0,by omega⟩) (p ⟨1,by omega⟩) (p ⟨2,by omega⟩) +
      back (p ⟨2,by omega⟩) (p ⟨3,by omega⟩) (p ⟨4,by omega⟩) (p ⟨5,by omega⟩) +
      restCount p := by
  rw [descentCount,show s-1 = 5+(s-1-5) by omega,sum_range_add]
  congr 1
  simp only [sum_range_succ,sum_range_zero,zero_add,descentMask,
    show 0+1 < s by omega,show 1+1 < s by omega,show 2+1 < s by omega,
    show 3+1 < s by omega,show 4+1 < s by omega,dite_true,front,back,edge,
    gt_iff_lt,add_assoc]

/-- The four descent counts form an additive rectangle with unit
steps, allowing zero steps and either direction of change. -/
structure UnitSquare (i j k l : ℕ) : Prop where
  balance : i+l = j+k
  ab : i ≤ j+1
  ba : j ≤ i+1
  ac : i ≤ k+1
  ca : k ≤ i+1

private lemma localSquare (a b c d e f r : ℕ) :
    UnitSquare (front a b c + back c d e f + r) (front b a c + back c d e f + r)
      (front a b c + back c e d f + r) (front b a c + back c e d f + r) := by
  have := front_le a b c
  have := front_le b a c
  have := back_le c d e f
  have := back_le c e d f
  constructor <;> omega

theorem two_swaps (ht : 6 ≤ t) (hu : t ≤ s) (hs : ∑ i, caps s t i = s) :
    ∃ a b : Perm (Fin t), parity a = -1 ∧ parity b = -1 ∧ ∀ p : Perm (Fin s),
      UnitSquare (descentCount s p) (descentCount s (p * pile hs 0 a))
        (descentCount s (p * pile hs 0 b)) (descentCount s (p * pile hs 0 a * pile hs 0 b)) := by
  let a := swap (⟨0,by omega⟩ : Fin t) ⟨1,by omega⟩
  let b := swap (⟨3,by omega⟩ : Fin t) ⟨4,by omega⟩
  refine ⟨a,b,by simp [parity,a,Perm.sign_swap (by simp [Fin.ext_iff] :
    (⟨0,by omega⟩ : Fin t) ≠ ⟨1,by omega⟩)],by simp [parity,b,Perm.sign_swap (by
      simp [Fin.ext_iff] : (⟨3,by omega⟩ : Fin t) ≠ ⟨4,by omega⟩)],fun p => ?_⟩
  have fixed (x : Perm (Fin t)) (hx : ∀ i : Fin t, 5 ≤ i.val → x i = i)
      (i : Fin s) (hi : 5 ≤ i.val) : pile hs 0 x i = i := by
    by_cases h : i.val < t
    · let j : Fin t := ⟨i,h⟩
      exact (embed_left hs x j hu).trans (congrArg (Fin.castLE hu) (hx j hi))
    · let j : Fin (s-t) := ⟨i.val-t,by omega⟩
      rw [show i = (⟨t+j,by omega⟩ : Fin s) by ext; dsimp [j]; omega]
      exact embed_left_right hs x j hu
  have same (x : Perm (Fin t)) (hx : ∀ i : Fin t, 5 ≤ i.val → x i = i) (z : Perm (Fin s)) :
      restCount (z * pile hs 0 x) = restCount z := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [descentMask,show 5+i+1 < s by omega,dite_true,Perm.mul_apply,
      fixed x hx ⟨5+i,by omega⟩ (by simp),fixed x hx ⟨5+i+1,by omega⟩ (by simp; omega)]
  have sa := same a fun i hi => swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
    (by simp [Fin.ext_iff]; omega)
  have sb := same b fun i hi => swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
    (by simp [Fin.ext_iff]; omega)
  have atSlot (x : Perm (Fin t)) (i : ℕ) (hi : i < t) :
      pile hs 0 x ⟨i,by omega⟩ = ⟨(x ⟨i,hi⟩).val,by have := (x ⟨i,hi⟩).isLt; omega⟩ :=
    embed_left hs x ⟨i,hi⟩ hu
  have h := ht.trans hu
  simp only [six h,sb,sa,Perm.mul_apply]
  simp (config := { decide := true }) only [a,b,atSlot _ 0 (by omega),atSlot _ 1 (by omega),atSlot _ 2 (by omega),
    atSlot _ 3 (by omega),atSlot _ 4 (by omega),atSlot _ 5 (by omega),
    swap_apply_def,Fin.ext_iff,ite_true,ite_false]
  exact localSquare ..

end Shufflemath.HumanTime.InputPacket
