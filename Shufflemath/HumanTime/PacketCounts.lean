module

public import Shufflemath.HumanTime.PacketPath

@[expose] public section

namespace Shufflemath.HumanTime.Packets

open Multiset

set_option linter.unusedSectionVars false

variable {Ω : Type*} [Inhabited Ω] {m : ℕ} {x y z : Bag Ω} {P Q R : Layout Ω} {s t u v : ℕ}

/-! The oscillation of the count of a marked packet is subadditive under
joins. Only a split through a mixed packet can increase it. -/

def Simple (x : Bag Ω) := ∀ w, (x w).Nodup

def hits (x y : Bag Ω) (w : Ω) := card ((y w).filter (· ∈ x w))

lemma hits_add (x y z : Bag Ω) (w : Ω) :
    hits x (y+z) w = hits x y w + hits x z w := by simp [hits]

lemma hits_mono (x : Bag Ω) (le : y ≤ z) (w : Ω) : hits x y w ≤ hits x z w :=
  card_le_card (filter_le_filter _ (le w))

lemma hits_le (x y : Bag Ω) (w : Ω) : hits x y w ≤ card (y w) := card_le_card (filter_le _ _)

lemma hits_full (le : y ≤ x) (w : Ω) : hits x y w = card (y w) := by
  exact congrArg card (filter_eq_self.mpr fun _ h => mem_of_le (le w) h)

lemma hits_empty (h : Simple (x+y)) (w : Ω) : hits x y w = 0 := by
  have d := disjoint_of_nodup_add (show Nodup (x w + y w) from h w)
  exact (congrArg card (filter_eq_nil.mpr (fun _ h => disjoint_left.mp d.symm h))).trans card_zero

lemma hits_symm (hx : Simple x) (hy : Simple y) (w : Ω) : hits x y w = hits y x w := by
  unfold hits
  congr 1
  apply Multiset.ext.mpr
  intro a
  by_cases ax : a ∈ x w <;> by_cases ay : a ∈ y w <;>
    simp [ax,ay, count_eq_one_of_mem (hx w), count_eq_one_of_mem (hy w)]

lemma simple_of_le (le : x ≤ y) (h : Simple y) : Simple x :=
  fun w => nodup_of_le (le w) (h w)

lemma left_le : x ≤ x+y := fun _ => Multiset.le_add_right _ _
lemma right_le : y ≤ x+y := fun _ => Multiset.le_add_left _ _

lemma below {a : Bag Ω} (ha : a ∈ P) : a ≤ P.sum := by
  obtain ⟨R,rfl⟩ := exists_cons_of_mem ha
  rw [sum_cons]
  exact left_le

lemma size_mono (le : x ≤ y) : size x ≤ size y := card_le_card (le default)

lemma sum_below {f : Layout Ω} (h : ∀ y ∈ f, y ≤ x) (simple : Simple f.sum) : f.sum ≤ x := by
  intro w
  apply le_iff_count.mpr
  intro a
  by_cases e : a ∈ f.sum w
  · have has : ∃ y ∈ f, a ∈ y w := by
      clear simple h
      induction f using Multiset.induction_on with
      | empty => simp at e
      | cons y p ih =>
        simp at e
        rcases e with g|g
        · exact ⟨y,by simp,g⟩
        obtain ⟨b,hb,ab⟩ := ih g
        exact ⟨b,by simp [hb],ab⟩
    obtain ⟨y,hy,ay⟩ := has
    rw [count_eq_one_of_mem (simple w) e]
    exact count_pos.mpr (mem_of_le (h y hy w) ay)
  · simp [e]

def Stable (x y : Bag Ω) : Prop := ∀ w w', hits x y w = hits x y w'

lemma Stable.add {a b : Bag Ω} (ha : Stable x a) (hb : Stable x b) : Stable x (a+b) :=
  fun w w' => by rw [hits_add,hits_add,ha w w',hb w w']

lemma Stable.sum (h : ∀ y ∈ P, Stable x y) : Stable x P.sum := by
  induction P using Multiset.induction_on with
  | empty => intro w w'; simp [hits]
  | cons y p ih =>
    rw [sum_cons]
    rw [forall_mem_cons] at h
    exact h.1.add (ih h.2)

lemma stable_left (sm : Small m y) (le : y ≤ x) : Stable x y :=
  fun w w' => by rw [hits_full le,hits_full le,sm.fixed,sm.fixed]

/-- One direction of change, summed over all packets. -/
def rise (x : Bag Ω) (w w' : Ω) (y : Bag Ω) := hits x y w - hits x y w'

lemma Path.rise_le (path : Path m P Q 0 t) (x : Bag Ω) (w w' : Ω) :
    (Q.map (rise x w w')).sum ≤ (P.map (rise x w w')).sum := by
  generalize hs : 0 = s at path
  induction path with
  | nil => exact le_rfl
  | split => omega
  | join d g ih =>
    apply le_trans (ih hs)
    simp only [Multiset.map_cons,sum_cons,rise,hits_add]
    omega

/-- A packet cannot bypass every split if all its cards must have a
chance to reach more than one output packet. -/
lemma Path.preserves (path : Path m P Q 0 t) (mem : x ∈ P) : ∃ y ∈ Q, x ≤ y := by
  generalize hs : 0 = s at path
  induction path generalizing x with
  | nil => exact ⟨_,mem,le_rfl⟩
  | split => omega
  | join d g ih =>
    rcases mem_cons.mp mem with rfl|e
    · obtain ⟨y,hy,le⟩ := ih (mem_cons_self _ _) hs
      exact ⟨y,hy,left_le.trans le⟩
    rcases mem_cons.mp e with rfl|e
    · obtain ⟨y,hy,le⟩ := ih (mem_cons_self _ _) hs
      exact ⟨y,hy,right_le.trans le⟩
    exact ih (mem_cons_of_mem e) hs

lemma Path.group (path : Path m P Q 0 t) (mem : y ∈ Q) (sy : Simple y)
    (all : ∀ a ∈ P, a ≤ y → a ≤ x) : y ≤ x := by
  have sub := path.joins (f := fun z => z ≤ y → ∀ w, z w ⊆ x w)
    (fun a ha le w => subset_of_le (all a ha le w)) (by
      intro a b l r le w c hc
      rcases mem_add.mp hc with ac|bc
      · exact l (left_le.trans le) w ac
      · exact r (right_le.trans le) w bc) y mem le_rfl
  intro w
  apply le_iff_count.mpr
  intro c
  by_cases hc : c ∈ y w
  · rw [count_eq_one_of_mem (sy w) hc]
    exact count_pos.mpr (sub w hc)
  · simp [hc]

lemma zero_rise (h : ∀ y ∈ P, Stable x y) (w w' : Ω) :
    (P.map (rise x w w')).sum = 0 := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a p ih =>
    rw [forall_mem_cons] at h
    simp [ih h.2,rise,h.1 w w']

/-- The two children together add at most one to the upward changes when
the split packet holds at most one marked card. -/
lemma one_split {a b : Bag Ω} (h : Path m (a ::ₘ b ::ₘ P) Q 0 t)
    (rest : ∀ y ∈ P, Stable x y)
    (either : a+b ≤ x ∨ ∀ w, hits x (a+b) w ≤ 1) (d : Divide m a b)
    (mem : y ∈ Q) (w w' : Ω) : hits x y w ≤ hits x y w' + 1 := by
  rcases either with le | one
  · have st := h.joins (f := Stable x)
      (by simp only [forall_mem_cons]; exact ⟨stable_left d.left (left_le.trans le),
        stable_left d.right (right_le.trans le),rest⟩)
      (fun _ _ => Stable.add) y mem
    exact (st w w').trans_le (Nat.le_succ _)
  have up := h.rise_le x w w'
  have le : rise x w w' y ≤ (Q.map (rise x w w')).sum := Multiset.le_sum_of_mem (mem_map_of_mem _ mem)
  have bound := one w
  rw [hits_add] at bound
  rw [map_cons,sum_cons,map_cons,sum_cons,zero_rise rest] at up
  unfold rise at up le
  omega

/-- With two splits, mark the first split packet. All the other cards must
enter the second split, unless they started together in one packet.
In either case a hand at most one card larger than half the deck leaves
at most one unit of variation in the count at any destination. -/
theorem two_splits {a b : Bag Ω} (d : Divide m a b) (hp : FitsHand m P)
    (g : Path m (a ::ₘ b ::ₘ P) Q 1 t)
    (clean : Simple ((a+b) + P.sum)) (big : 2*m ≤ size ((a+b) + P.sum) + 1)
    (outside : ∀ z ∈ P, P.sum ≤ z ∨ ∀ y ∈ Q, ¬ z ≤ y) :
    size P.sum ≤ m ∧ ∀ y ∈ Q, ∀ w w', hits (a+b) y w ≤ hits (a+b) y w' + 1 := by
  obtain ⟨c,e,R,u,v,f,before,after,-⟩ := g.first
  have eq : (a+b) + P.sum = (c+e) + R.sum := by simpa [add_assoc] using before.total
  have stable : ∀ z ∈ (a ::ₘ b ::ₘ P), Stable (a+b) z := by
    rw [forall_mem_cons,forall_mem_cons]
    refine ⟨stable_left d.left left_le,stable_left d.right right_le,fun z hz w w' => ?_⟩
    have dis := simple_of_le (add_le_add le_rfl (below hz)) clean
    rw [hits_empty dis,hits_empty dis]
  have rest : ∀ z ∈ R, Stable (a+b) z :=
    fun z hz => before.joins stable (fun _ _ => Stable.add) z (mem_cons_of_mem hz)
  by_cases full : ∃ z ∈ P, P.sum ≤ z ∧ z ≤ R.sum
  · obtain ⟨z,hz,le,l⟩ := full
    have sub : c+e ≤ a+b := le_of_add_le_add_right
      (show (c+e)+P.sum ≤ (a+b)+P.sum by rw [eq]; exact add_le_add le_rfl (le.trans l))
    exact ⟨(size_mono le).trans (hp z hz).le,fun _ mem => one_split after rest (.inl sub) f mem⟩
  have all : ∀ y ∈ R, y ≤ (a+b) := by
    intro y hy
    obtain ⟨q,hq,l⟩ := after.preserves (mem_cons_of_mem (mem_cons_of_mem hy))
    apply before.group (mem_cons_of_mem hy) (simple_of_le ((below hy).trans right_le) (eq ▸ clean))
    intro z hz lz
    rcases mem_cons.mp hz with rfl|hz
    · exact left_le
    rcases mem_cons.mp hz with rfl|hz
    · exact right_le
    rcases outside z hz with whole|avoid
    · exact False.elim (full ⟨z,hz,whole,lz.trans (below hy)⟩)
    exact False.elim (avoid q hq (lz.trans l))
  have sub := sum_below all (simple_of_le right_le (eq ▸ clean))
  have len := congrArg size eq
  rw [size_add (a+b),size_add (c+e)] at len
  have total := size_mono sub
  have room := f.room
  rw [size_add (a+b)] at big
  have low := d.room
  refine ⟨by omega,fun y mem => one_split after rest (.inr ?_) f mem⟩
  intro w
  have count := congrArg (fun z => hits (a+b) z default) eq
  have same := (before.joins stable (fun _ _ => Stable.add) (c+e) (mem_cons_self _ _)) w default
  change hits (a+b) ((a+b)+P.sum) default = hits (a+b) ((c+e)+R.sum) default at count
  rw [hits_add,hits_full le_rfl,hits_empty clean,hits_add,hits_full sub] at count
  change size (a+b) + 0 = hits (a+b) (c+e) default + size R.sum at count
  omega

end Shufflemath.HumanTime.Packets
