module

public import Shufflemath.HumanTime.FinalExchange

@[expose] public section

/-! # A two-pile exchange interchanges the two middle packets -/

namespace Shufflemath.HumanTime.InputPacket

open Equiv Finset FiniteDeck

variable {N m k : ℕ}

private def lower (hm : m ≤ N) (j : Fin (N-m)) : Fin N := ⟨m+j,by omega⟩

private lemma cases_two (hm : m ≤ N) {P : Fin N → Prop}
    (left : ∀ i, P (Fin.castLE hm i)) (right : ∀ j, P (lower hm j)) (x : Fin N) : P x := by
  by_cases h : x.val < m
  · exact left ⟨x,h⟩
  · let i : Fin (N-m) := ⟨x.val-m,by omega⟩
    rw [show x = lower hm i by ext; dsimp [lower,i]; omega]
    exact right i

private lemma together_left (hs : ∑ i, caps N m i = N) (p : Pair m (N-m))
    (hm : m ≤ N) (i) : together hs p (Fin.castLE hm i) = Fin.castLE hm (p.1 i) := by
  unfold together
  rw [Perm.mul_apply,show pile hs 1 p.2 (Fin.castLE hm i) = _ from embed_right_left hs _ _ hm]
  exact embed_left hs _ _ hm

private lemma together_right (hs : ∑ i, caps N m i = N) (p : Pair m (N-m))
    (hm : m ≤ N) (i) : together hs p (lower hm i) = lower hm (p.2 i) := by
  unfold together
  rw [Perm.mul_apply,show pile hs 1 p.2 (lower hm i) = lower hm (p.2 i) from embed_right hs _ _ hm]
  exact embed_left_right hs _ _ hm

private lemma act_left (hs : ∑ i, caps N m i = N) (p : Orders N m)
    (hm : m ≤ N) (i) : act hs p (Fin.castLE hm i) = Fin.castLE hm (p.2 i) := by
  unfold act
  rw [Perm.mul_apply,show pile hs 0 p.2 (Fin.castLE hm i) = _ from embed_left hs _ _ hm]
  exact embed_right_left hs _ _ hm

private lemma act_right (hs : ∑ i, caps N m i = N) (p : Orders N m)
    (hm : m ≤ N) (i) : act hs p (lower hm i) = lower hm (p.1 i) := by
  unfold act
  rw [Perm.mul_apply,show pile hs 0 p.2 (lower hm i) = lower hm i from embed_left_right hs _ _ hm]
  exact embed_right hs _ _ hm

/-- Swap the packet coordinates that move, keeping the top packet
of pile A and the bottom packet of pile B fixed. -/
def transposePackets (hm : k ≤ m) (u : ℕ) : Perm (Orders m (m-k) × Orders u k) :=
  let e := (finCongr (Nat.sub_sub_self hm)).permCongr
  let f := fun p : Orders m (m-k) × Orders u k =>
    ((e.symm p.2.2,p.1.2),(p.2.1,e p.1.1))
  Function.Involutive.toPerm f (by intro x; simp [f])

theorem cross_exchange (hm : m ≤ N) (ha : k ≤ m) (hb : k ≤ N-m)
    (hs : ∑ i, caps N m i = N) (sa : ∑ i, caps m (m-k) i = m)
    (sb : ∑ i, caps (N-m) k i = N-m) (y : Orders m (m-k) × Orders (N-m) k) :
    let T := twoPileSwap N m k hm ha hb
    together hs (routing sa sb (transposePackets ha (N-m)) y) * T =
      T * together hs (act sa y.1,act sb y.2) := by
  let e := finCongr (Nat.sub_sub_self ha)
  let ht := Nat.sub_le m k
  let T := twoPileSwap N m k hm ha hb
  have A (i) : T (Fin.castLE hm (Fin.castLE ht i)) = Fin.castLE hm (Fin.castLE ht i) :=
    tpSwapCore_of_else N m k hm ha hb (by simp only [Fin.val_castLE]; omega)
  have B (i) : T (Fin.castLE hm (lower ht i)) = lower hm (Fin.castLE hb (e i)) := by
    change tpSwapCore N m k hm ha hb _ = _
    rw [tpSwapCore_of_blockA N m k hm ha hb (by dsimp [lower]; omega)]
    ext
    change m-k+i.val+k = m+i.val
    omega
  have C (i) : T (lower hm (Fin.castLE hb i)) = Fin.castLE hm (lower ht (e.symm i)) := by
    change tpSwapCore N m k hm ha hb _ = _
    rw [tpSwapCore_of_blockB N m k hm ha hb (by dsimp [lower]; omega)]
    ext
    change m+i.val-k = m-k+i.val
    omega
  have D (i) : T (lower hm (lower hb i)) = lower hm (lower hb i) :=
    tpSwapCore_of_else N m k hm ha hb (by dsimp [lower]; omega)
  ext x : 1
  simp only [Perm.mul_apply,routing]
  induction x using cases_two hm with
  | left i =>
    induction i using cases_two ht with
    | left j => rw [A,together_left,together_left,act_left,act_left,A]; rfl
    | right j => rw [B,together_right,together_left,act_left,act_right,B]; simp [transposePackets,e]
  | right i =>
    induction i using cases_two hb with
    | left j => rw [C,together_left,together_right,act_right,act_left,C]; simp [transposePackets,e]
    | right j => rw [D,together_right,together_right,act_right,act_right,D]; rfl

end Shufflemath.HumanTime.InputPacket
