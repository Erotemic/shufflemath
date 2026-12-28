module

public import Shufflemath.HumanTime.PacketMoment
public import Mathlib.Data.List.SplitBy
public import TauCeti.Combinatorics.Enumerative.ListStatistics

@[expose] public section

/-!
# Descents of orders with prescribed packet labels

Read positions in order of card name. A change in the packet label forces
the comparison at that step. Within a run of equal labels we may rank
the positions afresh. The construction works for any monotone labelling.
-/

namespace Shufflemath.HumanTime.PacketMoment

open Equiv FiniteDeck Finset TauCeti

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {u : α → β}

def same (u : α → β) (x y : α) : Bool := decide (u x = u y)

def falls (w : List α) : ℕ := #(descentSet w.get)

lemma falls_append (a : List α) (b : α) (l : List α) :
    falls (a ++ b :: l) = falls a + falls (b :: l) + if b < a.getLastD b then 1 else 0 :=
  List.card_descentSet_get_append_cons _ _ _

omit [LinearOrder α] in
private lemma constant_run (w : List α) (hc : w.IsChain fun x y => same u x y) :
    falls (w.map u) = 0 := by
  unfold falls
  induction w with
  | nil => simp [descentSet_eq_empty_of_le_one]
  | cons a w ih =>
    rw [List.map_cons,List.card_descentSet_get_cons,ih hc.tail]
    cases w with
    | nil => simp
    | cons b w =>
      have h : u a = u b := by simpa [same] using (List.isChain_cons_cons.mp hc).1
      simp [h]

/-- The number of descents internal to a run, after ranking it separately. -/
def ranked (w : List α) : ℕ := descentCount w.length (Tuple.standardize w.get)

lemma ranked_eq (w : List α) : ranked w = falls w := by
  unfold falls
  rw [ranked,← descentCount_eq_perm,← Perm.card_descentSet,descentSet_standardize]

lemma flatten_descents (hu : Monotone u) (l : List (List α))
    (hc : ∀ w ∈ l, w.IsChain fun x y => same u x y)
    (hb : l.IsChain fun a b => ∃ ha hb, same u (a.getLast ha) (b.head hb) = false) :
    falls l.flatten =
      falls (l.flatten.map u) + (l.map ranked).sum := by
  induction l with
  | nil => simp [falls,descentSet_eq_empty_of_le_one]
  | cons a l ih =>
    have ca := constant_run a (hc a List.mem_cons_self)
    have tail := ih (fun w h => hc w (List.mem_cons_of_mem _ h)) hb.tail
    cases l with
    | nil => simp [ca,ranked_eq]
    | cons b l =>
      obtain ⟨ha,hb,k⟩ := (List.isChain_cons_cons.mp hb).1
      obtain ⟨b,w,rfl⟩ := List.exists_cons_of_ne_nil hb
      have ne : u (a.getLastD b) ≠ u b := by
        simpa [same,List.getLast?_eq_some_getLast ha] using of_decide_eq_false k
      have lt : u b < u (a.getLastD b) ↔ b < a.getLastD b :=
        ⟨fun h => hu.reflect_lt h,fun h => lt_of_le_of_ne (hu h.le) ne.symm⟩
      simp only [List.flatten_cons,List.cons_append] at tail
      simp only [List.flatten_cons,List.cons_append,List.map_append,List.map_cons,
        List.sum_cons,falls_append,ca,List.getLastD_map,lt,ranked_eq a]
      simp only [List.map_append,List.map_cons,List.sum_cons] at tail
      omega

def internal (u : α → β) (w : List α) : ℕ :=
  ((w.splitBy (same u)).map ranked).sum

theorem split_descents (hu : Monotone u) (w : List α) :
    #(descentSet w.get) = #(descentSet (w.map u).get) + internal u w := by
  have h := flatten_descents hu (w.splitBy (same u))
    (fun _ h => List.isChain_of_mem_splitBy h) (List.isChain_getLast_head_splitBy _ _)
  rw [List.flatten_splitBy] at h
  exact h


variable {s : ℕ} {label : Fin s → β}

theorem order_descents (h : Monotone label) (p : Perm (Fin s)) :
    descentCount s p = #(descentSet (label ∘ p)) + internal label (List.ofFn p) := by
  have H := split_descents h (List.ofFn p)
  rwa [List.map_ofFn,List.descentSet_get_ofFn,List.descentSet_get_ofFn,
    Perm.card_descentSet,descentCount_eq_perm] at H

variable {R : Type*} [CommSemiring R] [Fintype β]

/-- Sum over arrangements that realize a given word of packet labels.
Only comparisons inside the runs contribute to the exponent. -/
def runs (label w : Fin s → β) (x : R) : R :=
  ∑ p ∈ univ.filter (fun p : Perm (Fin s) => ∀ i, label (p i) = w i),
    x ^ internal label (List.ofFn p)

theorem by_word (h : Monotone label) (x y : R) :
    (∑ pq ∈ matching label, x ^ descentCount s pq.1 * y ^ descentCount s pq.2) =
      ∑ w : Fin s → β, (x*y) ^ #(descentSet w) * runs label w x * runs label w y := by
  rw [matching,sum_filter,Fintype.sum_prod_type]
  simp only [← sum_filter,order_descents h,pow_add,← mul_assoc]
  rw [← sum_fiberwise_of_maps_to (g := fun p : Perm (Fin s) => label ∘ p)
    (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun w _ => ?_
  unfold runs
  rw [mul_pow, mul_sum _ _ (x ^ #(descentSet w) * y ^ #(descentSet w)),sum_mul]
  simp only [funext_iff,Function.comp_apply]
  refine sum_congr rfl fun p hp => ?_
  have ep : label ∘ p = w := funext (mem_filter.mp hp).2
  simp only [← (mem_filter.mp hp).2, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have eq : label ∘ q = label ∘ p := funext (mem_filter.mp hq).2
  rw [eq,ep]
  ring


/-- A bivariate generating function for the exact counts in the packet
moment. Downward changes of label contribute a factor of x*y to both orders. -/
theorem counts_by_word (hs : 0 < s) (t : ℕ) (x y : R) :
    (∑ i ∈ range s, ∑ j ∈ range s, (counts s t i j : R) * (x^i * y^j)) =
      ∑ w : Fin s → Fin 2, (x*y) ^ #(descentSet w) *
        runs (half s t) w x * runs (half s t) w y := by
  have mono : Monotone (half s t) := by
    intro a b h
    unfold half
    split_ifs <;> omega
  exact (by_descents hs t fun i j => x^i * y^j).symm.trans (by_word mono x y)

end Shufflemath.HumanTime.PacketMoment
