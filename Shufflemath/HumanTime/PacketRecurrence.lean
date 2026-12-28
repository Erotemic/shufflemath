module

public import Shufflemath.HumanTime.RunCounts

@[expose] public section

/-!
# A recurrence over two packet sizes

A nonempty binary word has a unique first label and positive first
run length. The tail is empty or starts with the other label. Sum over
run lengths, accounting for both permutations with the same word.
-/

namespace Shufflemath.HumanTime.PacketMoment

open Equiv Finset FiniteDeck

variable {n k : ℕ} {a : Fin 2} {w : List (Fin 2)} {R : Type*} [CommSemiring R]

def other (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

lemma other_iff {b : Fin 2} : b = other a ↔ a ≠ b := by
  unfold other
  split_ifs <;> omega

def words (n : ℕ) := univ.image (List.ofFn (α := Fin 2) (n := n))

lemma mem_words : w ∈ words n ↔ w.length = n := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    simp
  · intro e
    subst n
    exact mem_image.mpr ⟨w.get,mem_univ _,List.ofFn_get _⟩

/-- The empty word is allowed for either initial label at length zero. -/
def starts (a : Fin 2) (n : ℕ) : Finset (List (Fin 2)) :=
  (words n).filter fun l => ∀ b ∈ l.head?, b = a

lemma mem_starts : w ∈ starts a n ↔ w.length = n ∧ ∀ b ∈ w.head?, b = a := by
  rw [starts,mem_filter,mem_words]

def initial (a : Fin 2) (w : List (Fin 2)) := (w.takeWhile (· == a)).length

lemma initial_eq (k : ℕ) (h : ∀ b ∈ w.head?, a ≠ b) :
    initial a (List.replicate k a ++ w) = k := by
  have good : ∀ b ∈ List.replicate k a, (b == a) = true :=
    fun _ h => by simp [List.eq_of_mem_replicate h]
  rw [initial,List.takeWhile_append_of_pos good]
  cases w with
  | nil => simp
  | cons b w =>
    have ne : b ≠ a := (h b (by simp)).symm
    simp [ne]

lemma started (hn : 0 < n) (h : w ∈ starts a n) :
    ∃ v, 0 < initial a w ∧ initial a w ≤ n ∧
      v ∈ starts (other a) (n - initial a w) ∧ w = List.replicate (initial a w) a ++ v := by
  obtain ⟨len,head⟩ := mem_starts.mp h
  cases w with
  | nil => simp at len; omega
  | cons b l =>
    obtain rfl : b = a := head b (by simp)
    obtain ⟨k,v,pos,e,ne,_⟩ := exists_run b l
    rw [e] at len ⊢
    rw [List.length_append,List.length_replicate] at len
    rw [initial_eq k ne]
    exact ⟨v,pos,by omega,mem_starts.mpr
      ⟨by omega,fun y hy => other_iff.mpr (ne y hy)⟩,rfl⟩

lemma sum_starts (hn : 0 < n) (a : Fin 2) (f : List (Fin 2) → R) :
    ∑ w ∈ starts a n, f w =
      ∑ k ∈ Icc 1 n, ∑ v ∈ starts (other a) (n-k), f (List.replicate k a ++ v) := by
  rw [← sum_fiberwise_of_maps_to (g := initial a) (t := Icc 1 n)
    (fun w hw => by
      obtain ⟨_,l,r,_⟩ := started hn hw
      exact mem_Icc.mpr ⟨l,r⟩)]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨left,right⟩ := mem_Icc.mp hk
  symm
  refine sum_bij (fun v _ => List.replicate k a ++ v) ?_
    (fun _ _ _ _ h => List.append_right_inj _ |>.mp h) ?_ (fun _ _ => rfl)
  · intro v hv
    obtain ⟨len,h⟩ := mem_starts.mp hv
    refine mem_filter.mpr ⟨mem_starts.mpr ⟨?_,?_⟩,initial_eq k
      (fun b hb => other_iff.mp (h b hb))⟩
    · rw [List.length_append,List.length_replicate,len]
      omega
    · cases k with
      | zero => omega
      | succ k => simp [List.replicate_succ]
  · intro w hw
    obtain ⟨h,rfl⟩ := mem_filter.mp hw
    obtain ⟨v,_,_,hv,e⟩ := started hn h
    exact ⟨v,hv,e.symm⟩


private lemma falls_const (a : Fin 2) (k : ℕ) : falls (List.replicate k a) = 0 := by
  unfold falls
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro i hi
  simp at hi

def boundary (a : Fin 2) (n : ℕ) : ℕ := if n ≠ 0 ∧ a = 1 then 1 else 0

lemma falls_run (hk : 0 < k) (h : w ∈ starts (other a) n) :
    falls (List.replicate k a ++ w) = boundary a n + falls w := by
  obtain ⟨rfl,head⟩ := mem_starts.mp h
  cases w with
  | nil => simp [boundary,falls_const,show falls ([] : List (Fin 2)) = 0 by
      exact falls_const 0 0]
  | cons b w =>
    have e : b = other a := head b (by simp)
    have lt : b < a ↔ a = 1 := by rw [e,other]; split_ifs <;> omega
    have last : (List.replicate k a).getLastD b = a := by
      have hn : List.replicate k a ≠ [] := by simp [hk.ne']
      rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast hn,Option.getD_some]
      exact List.eq_of_mem_replicate (List.getLast_mem hn)
    rw [falls_append,falls_const,last]
    simp [lt,boundary,add_comm]

def term (x y : R) (c : Fin 2 → ℕ) (w : List (Fin 2)) : R :=
  (x*y)^falls w * runEval x c w * runEval y c w

def batch (x y : R) (c : Fin 2 → ℕ) (a : Fin 2) (n : ℕ) : R :=
  ∑ w ∈ starts a n, term x y c w

def factor (x y : R) (c : Fin 2 → ℕ) (a : Fin 2) (k n : ℕ) : R :=
  ((c a).choose k : R)^2 * eulerEval k x * eulerEval k y * (x*y)^(boundary a n)

theorem batch_zero (x y : R) (c : Fin 2 → ℕ) (a : Fin 2) : batch x y c a 0 = 1 := by
  have e : starts a 0 = {[]} := by ext w; simp [mem_starts]; grind
  rw [batch,e,sum_singleton]
  simp [term,falls,TauCeti.descentSet_eq_empty_of_le_one,runEval,runWith]

theorem batch_step (x y : R) (c : Fin 2 → ℕ) (a : Fin 2) (hn : 0 < n) :
    batch x y c a n = ∑ k ∈ Icc 1 n, factor x y c a k (n-k) *
      batch x y (Function.update c a (c a - k)) (other a) (n-k) := by
  rw [batch,sum_starts hn]
  refine sum_congr rfl fun k hk => ?_
  have pos : 0 < k := (mem_Icc.mp hk).1
  rw [batch,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have ne : ∀ b ∈ w.head?, a ≠ b :=
    fun b hb => other_iff.mp ((mem_starts.mp hw).2 b hb)
  rw [term,falls_run pos hw,pow_add,runEval_step _ pos ne,runEval_step _ pos ne]
  unfold factor term
  ring

lemma sum_words (hs : 0 < n) (f : List (Fin 2) → R) :
    (∑ w : Fin n → Fin 2, f (List.ofFn w)) =
      (∑ w ∈ starts 0 n, f w) + ∑ w ∈ starts 1 n, f w := by
  have split : words n = starts 0 n ∪ starts 1 n := by
    ext w
    cases w with
    | nil => simp [mem_words,mem_starts]
    | cons a l =>
      fin_cases a <;> simp [mem_words,mem_starts]
  have dis : Disjoint (starts 0 n) (starts 1 n) := by
    refine disjoint_left.mpr fun w hw h => ?_
    cases w with
    | nil => simp [mem_starts,hs.ne] at hw
    | cons a l =>
      have z := (mem_starts.mp hw).2 a (by simp)
      have o := (mem_starts.mp h).2 a (by simp)
      omega
  rw [← sum_union dis,← split,words,sum_image List.ofFn_injective.injOn]

theorem total_batch (hs : 0 < n) (t : ℕ) (ht : t ≤ n) (x y : R) :
    (∑ i ∈ range n, ∑ j ∈ range n, (counts n t i j : R) * (x^i * y^j)) =
      let c := fun i : Fin 2 => if i = 0 then t else n - t
      batch x y c 0 n + batch x y c 1 n := by
  let c := fun i : Fin 2 => if i = 0 then t else n - t
  have stock_eq : stock (half n t) univ = c := funext (room_half ht)
  rw [counts_by_word hs]
  simp only [runs_eq,stock_eq]
  simpa only [batch,term,falls,List.descentSet_get_ofFn] using sum_words hs (term x y c)

end Shufflemath.HumanTime.PacketMoment
