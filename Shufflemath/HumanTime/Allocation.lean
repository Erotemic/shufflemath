module

public import Shufflemath.HumanTime.OrderBound
public import Shufflemath.HumanTime.PacketCover
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-!
# Counting allocations of observed positions

Trace the marks backwards. Joins preserve known allocations. A split
branches on the set of marks sent left. At the original packets we can
count ordered samples without replacement separately in each packet.
-/

namespace Shufflemath.HumanTime.Packets

open Finset
open scoped Classical

variable {Ω : Type*} {m k n s t d : ℕ} {x y : Bag Ω} {P Q : Layout Ω}
  {F : Finset Ω} {f : Ω → Fin k → ℕ}

def marks (f : Ω → Fin k → ℕ) (x : Bag Ω) (w : Ω) : Finset (Fin k) :=
  univ.filter fun i => f w i ∈ x w

@[simp] lemma mem_marks {i : Fin k} {w : Ω} : i ∈ marks f x w ↔ f w i ∈ x w := by
  simp [marks]

def Labelled (f : Ω → Fin k → ℕ) (F : Finset Ω) (P : Layout Ω) :=
  ∀ x ∈ P, ∀ w ∈ F, ∀ v ∈ F, marks f x w = marks f x v

lemma Labelled.sub {G : Finset Ω} (h : Labelled f F P) (le : G ⊆ F) : Labelled f G P :=
  fun a ha w hw v hv => h a ha w (le hw) v (le hv)

def branches (m k : ℕ) := min (2^k) (m.choose (m/2))

private lemma marks_add (f : Ω → Fin k → ℕ) (x y : Bag Ω) (w : Ω) :
    marks f (x+y) w = marks f x w ∪ marks f y w := by
  ext; simp

private lemma marks_right (h : Simple (x+y)) (f : Ω → Fin k → ℕ) (w : Ω) :
    marks f y w = marks f (x+y) w \ marks f x w := by
  have dis := Multiset.disjoint_of_nodup_add (show (x w + y w).Nodup from h w)
  ext i
  simp only [mem_sdiff, mem_marks, Pi.add_apply, Multiset.mem_add]
  exact ⟨fun hy => ⟨.inr hy, Multiset.disjoint_left.mp dis.symm hy⟩,
    fun h => h.1.resolve_left h.2⟩

/-- Count restrictions of an injective draw to specified places. -/
lemma key_count (A : Finset (Fin k)) (C : Multiset ℕ) (inj : ∀ w, Function.Injective (f w))
    (inside : ∀ w ∈ F, ∀ i ∈ A, f w i ∈ C) :
    (F.image fun w (i : A) => f w i).card ≤ C.card.descFactorial A.card := by
  let K := F.image fun w (i : A) => f w i
  have valid (a : K) : Function.Injective a.val ∧ ∀ i, a.val i ∈ C.toFinset := by
    obtain ⟨a,ha⟩ := a
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    exact ⟨(inj w).comp Subtype.val_injective, fun i => Multiset.mem_toFinset.mpr (inside w hw i i.2)⟩
  let e : ↥K → (↥A ↪ ↥C.toFinset) := fun a =>
    ⟨fun i => ⟨a.val i,(valid a).2 i⟩, fun _ _ h => (valid a).1 (congrArg Subtype.val h)⟩
  have he : Function.Injective e := fun _ _ h =>
    Subtype.ext (funext fun i => congrArg (fun g : ↥A ↪ ↥C.toFinset => (g i).val) h)
  have b := Fintype.card_le_of_injective e he
  rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at b
  exact b.trans (Nat.descFactorial_le _ (Multiset.toFinset_card_le _))

variable [Inhabited Ω]

lemma marks_le (inj : ∀ w, Function.Injective (f w)) (h : Small m x) (w : Ω) :
    (marks f x w).card ≤ size x := by
  rw [← h.fixed w]
  refine le_trans (card_le_card_of_injOn (f w) ?_ (inj w).injOn) (Multiset.toFinset_card_le (x w))
  exact fun _ hi => Multiset.mem_toFinset.mpr (mem_marks.mp hi)

private lemma split_count (div : Divide m x y) (inj : ∀ w, Function.Injective (f w))
    (h : ∀ w ∈ F, ∀ v ∈ F, marks f (x+y) w = marks f (x+y) v) :
    (F.image (marks f x)).card ≤ branches m k := by
  apply le_min
  · simpa using card_le_univ (F.image (marks f x))
  obtain hF | ⟨v,hv⟩ := F.eq_empty_or_nonempty
  · simp [hF]
  let S := marks f (x+y) v
  let U := S.disjSum (range (m-S.card))
  have hu : U.card = m := by
    rw [card_disjSum, card_range, Nat.add_sub_of_le ((marks_le inj div.parent v).trans div.room)]
  let pad := fun A : Finset (Fin k) => A.disjSum (range (size x - A.card))
  have hi : Function.Injective pad := by
    intro A B e
    ext i
    simpa [pad] using (show Sum.inl i ∈ pad A ↔ Sum.inl i ∈ pad B by rw [e])
  refine le_trans (b := (U.powersetCard (size x)).card) (card_le_card_of_injOn pad ?_ hi.injOn)
    (by rw [card_powersetCard,hu]; exact Nat.choose_le_middle _ _)
  intro A ha
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
  have eq : S = marks f x w ∪ marks f y w := (h v hv w hw).trans (marks_add _ _ _ _)
  have le : S.card ≤ (marks f x w).card + size y := by
    rw [eq]; exact (card_union_le _ _).trans (Nat.add_le_add_left (marks_le inj div.right w) _)
  have room := div.room
  rw [size_add] at room
  apply mem_powersetCard.mpr
  refine ⟨?_, by simp only [pad,card_disjSum,card_range,Nat.add_sub_of_le (marks_le inj div.left w)]⟩
  rintro (i|i)
  · simp [U,pad,eq]; tauto
  · simp [U,pad]; omega


omit [Inhabited Ω] in
private lemma fiber_count {β : Type*} [DecidableEq β] (key : Ω → β) {a b c : ℕ}
    (keys : (F.image key).card ≤ a)
    (each : ∀ j, (F.filter fun w => key w = j).card * b ≤ c) :
    F.card * b ≤ a * c := by
  rw [card_eq_sum_card_fiberwise (f := key) (t := F.image key) (by
    exact fun w hw => mem_image_of_mem _ hw), sum_mul]
  exact (sum_le_sum (fun j _ => each j)).trans (by simpa using Nat.mul_le_mul_right c keys)

private lemma terminal_count (hm : 0 < m) (inj : ∀ w, Function.Injective (f w))
    (small : FitsHand m P) (fixed : ∀ x ∈ P, Constant x) (labels : Labelled f F P)
    (A : Finset (Fin k)) (inside : ∀ w ∈ F, ∀ i ∈ A, f w i ∈ P.sum w)
    (dist : ∀ w ∈ F, ∀ v ∈ F, (∀ i ∈ A, f w i = f v i) → w = v) :
    F.card * d ^ size P.sum ≤ d ^ A.card * packed m d (size P.sum) := by
  induction P using Multiset.induction_on generalizing F A with
  | empty =>
    obtain hF | ⟨w,hw⟩ := F.eq_empty_or_nonempty
    · simp [hF]
    have e : A = ∅ := eq_empty_of_forall_notMem fun i hi => by simpa using inside w hw i hi
    have one : F.card ≤ 1 := card_le_one.mpr fun a ha b hb => dist a ha b hb (by simp [e])
    simpa [e,packed,stock] using one
  | @cons x R ih =>
    obtain hF | ⟨v,hv⟩ := F.eq_empty_or_nonempty
    · simp [hF]
    obtain ⟨sx,sr⟩ := fits_cons.mp small
    obtain ⟨cx,cr⟩ := Multiset.forall_mem_cons.mp fixed
    obtain ⟨lx,lr⟩ := Multiset.forall_mem_cons.mp labels
    let M := A ∩ marks f x v
    let key := fun w (i : M) => f w i
    have mem (w) (hw : w ∈ F) (i) : i ∈ M ↔ i ∈ A ∧ f w i ∈ x w := by
      simp only [M, mem_inter, lx v hv w hw, mem_marks]
    have keys : (F.image key).card ≤ (size x).descFactorial M.card := by
      apply key_count M (x default) inj
      intro w hw i hi
      rw [← cx w]
      exact ((mem w hw i).mp hi).2
    have each (j) : (F.filter fun w => key w = j).card * d ^ size R.sum ≤
        d ^ (A \ M).card * packed m d (size R.sum) := by
      apply ih sr cr (Labelled.sub lr (filter_subset _ _)) (A \ M)
      · intro w hw i hi
        have h := (mem_filter.mp hw).1
        obtain ⟨ia,im⟩ := mem_sdiff.mp hi
        have a := inside w h i ia
        rw [Multiset.sum_cons,Pi.add_apply,Multiset.mem_add] at a
        exact a.resolve_left fun u => im ((mem w h i).mpr ⟨ia,u⟩)
      · intro w hw z hz e
        obtain ⟨hw,ew⟩ := mem_filter.mp hw
        obtain ⟨hz,ez⟩ := mem_filter.mp hz
        apply dist w hw z hz
        intro i hi
        by_cases u : i ∈ M
        · exact congrFun (ew.trans ez.symm) ⟨i,u⟩
        · exact e i (mem_sdiff.mpr ⟨hi,u⟩)
    have he : (A \ M).card + M.card = A.card := card_sdiff_add_card_eq_card inter_subset_left
    rw [Multiset.sum_cons, size_add, Nat.add_comm (size x), pow_add, ← mul_assoc]
    refine (Nat.mul_le_mul_right _ (fiber_count (F := F) (b := d ^ size R.sum) key keys each)).trans ?_
    calc
      _ = ((size x).descFactorial M.card * d ^ size x) *
          (d ^ (A \ M).card * packed m d (size R.sum)) := by ac_rfl
      _ ≤ (d ^ M.card * stock d (size x)) * (d ^ (A \ M).card * packed m d (size R.sum)) :=
        Nat.mul_le_mul_right _ (stock_sample _ _ _)
      _ = (d ^ (A \ M).card * d ^ M.card) * (stock d (size x) * packed m d (size R.sum)) := by ac_rfl
      _ ≤ _ := by
        rw [← pow_add, he, Nat.add_comm _ (size x)]
        exact Nat.mul_le_mul_left _ (stock_packed hm sx.le _ _)


/-- Each reverse split pays one branching factor. Only the final allocation
pays for the sample orders. -/
theorem Path.allocation (path : Path m P Q s t) (hm : 0 < m) (hd : 0 < d)
    (small : FitsHand m Q) (fixed : ∀ x ∈ Q, Constant x) (simple : Simple Q.sum)
    (len : size Q.sum ≤ n) (inj : ∀ w, Function.Injective (f w))
    (inside : ∀ w i, f w i ∈ Q.sum w) (labels : Labelled f F P) (dist : Set.InjOn f F) :
    F.card ≤ branches m k ^ s * orders n m k d := by
  induction path generalizing F with
  | nil P =>
    rw [pow_zero,one_mul]
    apply le_orders hm hd len
    simpa using terminal_count (d := d) hm inj small fixed labels univ
      (fun w _ i _ => inside w i) (fun _ ha _ hb e => dist ha hb (funext fun i => e i (mem_univ i)))
  | @join x y P Q s t div next ih =>
    simp only [Labelled, Multiset.forall_mem_cons] at labels
    apply ih small fixed simple len inside _ dist
    rw [Labelled,Multiset.forall_mem_cons]
    exact ⟨fun w hw v hv => by rw [marks_add,marks_add,labels.1 w hw v hv,labels.2.1 w hw v hv],
      labels.2.2⟩
  | @split x y P Q s t div next ih =>
    have simpXY : Simple (x+y) := by
      rw [← next.total, Multiset.sum_cons, Multiset.sum_cons, ← add_assoc] at simple
      exact simple_of_le (show x+y ≤ x+y+P.sum from le_self_add) simple
    obtain ⟨lab,rest⟩ := Multiset.forall_mem_cons.mp labels
    rw [pow_succ', mul_assoc, ← Nat.mul_one F.card]
    apply fiber_count _ (split_count div inj lab)
    intro j
    rw [mul_one]
    apply ih small fixed simple len inside _ (dist.mono (filter_subset _ _))
    rw [Labelled, Multiset.forall_mem_cons, Multiset.forall_mem_cons]
    refine ⟨?_,?_, Labelled.sub rest (filter_subset _ _)⟩
    · intro w hw v hv
      exact (mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm
    · intro w hw v hv
      obtain ⟨hw,ew⟩ := mem_filter.mp hw
      obtain ⟨hv,ev⟩ := mem_filter.mp hv
      rw [marks_right simpXY, marks_right simpXY, lab w hw v hv, ew, ev]

end Shufflemath.HumanTime.Packets
