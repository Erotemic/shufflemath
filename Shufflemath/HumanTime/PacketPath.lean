module

public import Shufflemath.HumanTime.FourCuts

@[expose] public section

/-!
# Packets across a family of outcomes

A packet has the same size in every outcome, but its cards may vary. A split
can send any subset of the right size to either child. A join pools two
packets in one hand. The paths are reversible, even when the stochastic law
of the physical operation is not.
-/

namespace Shufflemath.HumanTime.Packets

open Multiset

abbrev Bag (Ω : Type*) := Ω → Multiset ℕ
abbrev Layout (Ω : Type*) := Multiset (Bag Ω)

variable {Ω : Type*} [Inhabited Ω] {m : ℕ} {x y z : Bag Ω} {P Q R : Layout Ω} {s t u v : ℕ}

def size (x : Bag Ω) : ℕ := card (x default)
@[simp] lemma size_add (x y : Bag Ω) : size (x + y) = size x + size y := by simp [size]
@[simp] lemma size_zero : size (0 : Bag Ω) = 0 := rfl

/-- A nonempty packet of known size which fits in a hand. -/
structure Small (m : ℕ) (x : Bag Ω) : Prop where
  pos : 0 < size x
  le : size x ≤ m
  fixed : ∀ w, card (x w) = size x

def FitsHand (m : ℕ) (P : Layout Ω) : Prop := ∀ x ∈ P, Small m x

structure Divide (m : ℕ) (x y : Bag Ω) : Prop where
  left : Small m x
  right : Small m y
  room : size (x + y) ≤ m

lemma Divide.parent (d : Divide m x y) : Small m (x+y) :=
  ⟨by rw [size_add]; exact Nat.add_pos_left d.left.pos _, d.room, fun w => by
    simp [d.left.fixed, d.right.fixed]⟩

@[simp] lemma fits_cons : FitsHand m (x ::ₘ P) ↔ Small m x ∧ FitsHand m P := by
  simp [FitsHand]

lemma size_sum_le (h : FitsHand m P) : size P.sum ≤ card P * m := by
  induction P using Multiset.induction_on with
  | empty => simp
  | @cons a p ih =>
    obtain ⟨ha,hp⟩ := fits_cons.mp h
    rw [sum_cons, size_add, card_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add (ih hp) ha.le

lemma exists_large (h : FitsHand m P) {k : ℕ} (hk : card P * k < size P.sum) :
    ∃ x ∈ P, k < size x := by
  by_contra! hn
  exact hk.not_ge (size_sum_le (m := k) fun x hx => {h x hx with le := hn x hx})

/-- A path counts splits and joins separately. Unchanged packets form a multiset,
so their physical order and the names of the slots never enter the argument. -/
inductive Path (m : ℕ) : Layout Ω → Layout Ω → ℕ → ℕ → Prop where
  | nil (P : Layout Ω) : Path m P P 0 0
  | split {a b : Bag Ω} {P Q : Layout Ω} {s t : ℕ} (d : Divide m a b) (next : Path m (a ::ₘ b ::ₘ P) Q s t) :
      Path m ((a+b) ::ₘ P) Q (s+1) t
  | join {a b : Bag Ω} {P Q : Layout Ω} {s t : ℕ} (d : Divide m a b) (next : Path m ((a+b) ::ₘ P) Q s t) :
      Path m (a ::ₘ b ::ₘ P) Q s (t+1)

namespace Path

lemma total (h : Path m P Q s t) : P.sum = Q.sum := by
  induction h with
  | nil => rfl
  | split _ _ ih | join _ _ ih => simpa [add_assoc] using ih

lemma length (h : Path m P Q s t) : card P + s = card Q + t := by
  induction h <;> simp only [card_cons] at * <;> omega

lemma fits (h : Path m P Q s t) (hp : FitsHand m P) : FitsHand m Q := by
  induction h with
  | nil => exact hp
  | split d _ ih => apply ih; simp only [fits_cons] at *; exact ⟨d.left,d.right,hp.2⟩
  | join d _ ih => apply ih; simp only [fits_cons] at *; exact ⟨d.parent,hp.2.2⟩

lemma trans (h : Path m P Q s t) (g : Path m Q R u v) : Path m P R (s+u) (t+v) := by
  induction h with
  | nil => simpa
  | split d _ ih => rw [Nat.succ_add]; exact .split d (ih g)
  | join d _ ih => rw [Nat.succ_add]; exact .join d (ih g)

lemma reverse (h : Path m P Q s t) : Path m Q P t s := by
  induction h with
  | nil => exact .nil _
  | split d _ ih => exact ih.trans (.join d (.nil _))
  | join d _ ih => exact ih.trans (.split d (.nil _))

lemma frame (h : Path m P Q s t) (R : Layout Ω) : Path m (P+R) (Q+R) s t := by
  induction h with
  | nil => exact .nil _
  | split d _ ih => simp only [cons_add] at *; exact .split d ih
  | join d _ ih => simp only [cons_add] at *; exact .join d ih

lemma joins (h : Path m P Q 0 t) {f : Bag Ω → Prop} (hp : ∀ x ∈ P, f x)
    (add : ∀ a b, f a → f b → f (a+b)) : ∀ x ∈ Q, f x := by
  generalize hs : 0 = s at h
  induction h with
  | nil => exact hp
  | split => omega
  | join d h ih =>
    simp only [Multiset.forall_mem_cons] at hp
    exact ih (by simp only [Multiset.forall_mem_cons]; exact ⟨add _ _ hp.1 hp.2.1, hp.2.2⟩) hs

lemma first (h : Path m P Q (s+1) t) :
    ∃ a b R u v, Divide m a b ∧ Path m P ((a+b) ::ₘ R) 0 u ∧
      Path m (a ::ₘ b ::ₘ R) Q s v ∧ u+v = t := by
  generalize hs : s+1 = k at h
  induction h with
  | nil => omega
  | split d g =>
    cases Nat.succ.inj hs
    exact ⟨_,_,_,0,_,d,.nil _,g,zero_add _⟩
  | join d g ih =>
    obtain ⟨a,b,R,u,v,e,l,r,eq⟩ := ih hs
    exact ⟨a,b,R,u+1,v,e,.join d l,r,by omega⟩

end Path

end Shufflemath.HumanTime.Packets
